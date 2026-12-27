import Bridge.Bytes
import Zstd.AMD64.Dec
import Zstd.ARM64.Dec
import Zstd.Dec.Test
import decgo.lemmas
import TCB.Call.Dec
/-! The contract that go2lean trusts for the functions `sequenceDecs_decode_…` is what the assembly does, on both processors: `gives` holds for what a decoder leaves in
memory. Not proved: `At`, that `decode` sets the fields of the context as it should, and that Go's objects are apart. -/
open Go2Lean Bridge Zstd Zstd.Asm Zstd.Seq
open VG (Mem Addr Region InRegions)
namespace decgo

section
variable {m m' : Mem} {w : Source} {s : sequenceDecs} {n : Nat} {z : Dec.Fills}
theorem value_eq (h : Reads w m s) : (src w s n).value m = (inp s).value := congrArg BitVec.toNat h.value
theorem cursor_eq (h : Reads w m s) : (src w s n).cursor m = (inp s).cursor := congrArg BitVec.toNat h.cursor
theorem used_eq (h : Reads w m s) : (src w s n).bitsRead m = (inp s).used := congrArg BitVec.toNat h.bitsRead
theorem stream_eq (h : Reads w m s) : (src w s n).stream m = Huff.stream (inp s).inn := by rw [← h.inn, stream_bn]; rfl
theorem table_eq (h : Reads w m s) (p : Part) (i : Nat) (hi : i < 512) : (src w s n).table m p i = (inp s).table p i := congrArg (Dec.cell p) (h.tab p i hi)
theorem log_lt (g : good s) (p : Part) : 2 ^ (inp s).log p ≤ 512 := Nat.pow_le_pow_right (by decide) (g.1.size p).2
theorem has_eq (e : Starts m w s n) (h : Reads w m s) (g : good s) {p c} (a : (src w s n).has m p c) : (inp s).has p c := by
  rcases a with rfl | ⟨i, hi, rfl⟩
  · exact .inl (congrArg (Dec.cell p) (e.states p))
  · exact .inr ⟨i, hi, table_eq h p i (Nat.lt_of_lt_of_le hi (log_lt g p))⟩
theorem prev_eq (h : Reads w m s) : num m w.s 144 = (inp s).prev.r1 ∧ num m w.s 152 = (inp s).prev.r2 ∧ num m w.s 160 = (inp s).prev.r3 :=
  ⟨congrArg BitVec.toNat h.prev.1, congrArg BitVec.toNat h.prev.2.1, congrArg BitVec.toNat h.prev.2.2⟩
theorem start_eq (e : Starts m w s n) (h : Reads w m s) (l : Nat) : (src w s n).start m l = (inp s).start l := by
  unfold Dec.Src.start Dec.In.start
  rw [cursor_eq h, used_eq h]
  have hs : (fun p : Part => Dec.cell p (num m (src w s n).ctx (72 + 8 * p.n))) = fun p => Dec.cell p ((inp s).state p) := funext fun p => congrArg (Dec.cell p) (e.states p)
  obtain ⟨h1, h2, h3⟩ := prev_eq h
  rw [hs, show num m (src w s n).s 144 = _ from h1, show num m (src w s n).s 152 = _ from h2, show num m (src w s n).s 160 = _ from h3]
theorem decoded_eq (e : Starts m w s n) (h : Reads w m s) (g : good s) (l : Nat) : (src w s n).decoded m l = (inp s).decoded n l := by
  unfold Dec.Src.decoded Dec.In.decoded
  rw [used_eq h, start_eq e h, stream_eq h]
  congr 1
  exact Dec.all_congr g.1 (fun p i hi => table_eq h p i (Nat.lt_of_lt_of_le hi (log_lt g p))) _ g.1.start
theorem good_eq (e : Starts m w s n) (h : Reads w m s) (g : good s) (hz : z = .one → few s) : (src w s n).Good z m := by
  obtain ⟨⟨a, a'⟩, ⟨b, b'⟩, c, c'⟩ := g.1.prev
  obtain ⟨h1, h2, h3⟩ := prev_eq h
  refine ⟨e.iteration, e.inn, e.tabs, ?_, log_lt g, fun p c hc => (g.1.cells p c (has_eq e h g hc)).1, fun hz' => ?_, fun d hd => ?_⟩
  · rw [value_eq h, cursor_eq h, used_eq h, stream_eq h]
    have := g.1.reader; simp only [List.length_map, Array.length_toList] at this; exact this
  · obtain ⟨most, x, y⟩ := hz hz'
    exact ⟨most, fun p c hc => x p c (has_eq e h g hc), y⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · rw [show num m (src w s n).s 144 = _ from h1]; exact ⟨a, a'⟩
    · rw [show num m (src w s n).s 152 = _ from h2]; exact ⟨b, b'⟩
    · rw [show num m (src w s n).s 160 = _ from h3]; exact ⟨c, c'⟩

theorem reads_behind (h : Reads w m s) {rd wr : List Region} (pl : Places rd wr) (keep : ∀ r ∈ rd, ∀ a, r.Contains a 1 → m' a = m a)
    (hi : ⟨w.inn, (s.br.getD default).«in».data.size⟩ ∈ rd) (ht : ∀ p, ⟨w.dt p, 4096⟩ ∈ rd) : Reads w m' (behind w m' s) := by
  refine ⟨?_, rfl, rfl, rfl, fun p i hi => ?_, ⟨rfl, rfl, rfl⟩, rfl⟩
  · refine Eq.trans ?_ h.inn
    have := pl.low _ (List.mem_append_left _ hi)
    refine bn_same fun i hj => keep _ hi _ ?_
    have hj : i < (s.br.getD default).«in».data.size := hj
    simp only [Region.Contains] at this ⊢; bv_omega
  · refine Eq.trans ?_ (h.tab p i hi)
    have := pl.low _ (List.mem_append_left _ (ht p))
    have := read_same (m := m) (m' := m') (a := w.dt p + BitVec.ofNat 64 (8 * i)) (w := 8) fun j hj => keep _ (ht p) _ (by simp only [Region.Contains] at this ⊢; bv_omega)
    simpa only [num, Mem.readW, BitVec.setWidth_eq] using this
/-- The reader and the repeated offsets of that decoder are those behind the sequences. -/
theorem left_eq (h : Reads w m s) {x : State} (l : (src w s n).Left m m' x) :
    (inp (behind w m' s)).value = Huff.stream (inp s).inn / 2 ^ (8 * (inp (behind w m' s)).cursor) % 2 ^ 64 ∧ (inp (behind w m' s)).prev = x.r := by
  obtain ⟨p1, p2, p3⟩ := l.prev
  exact ⟨l.value.trans (by rw [stream_eq h]; rfl), congr (congr (congrArg Prev.mk p1) p2) p3⟩
/-- The size of the sequences that are decoded, which `seqSize` grows by from 0. -/
theorem size_eq (h : Reads w m s) (h0 : s.seqSize = 0) {k : Nat} (hk : k < 2 ^ 63) (e : num m' w.s 256 = (num m w.s 256 + k) % 2 ^ 64) : (behind w m' s).seqSize.toInt = k := by
  rw [show num m w.s 256 = _ from congrArg BitVec.toNat h.seqSize, h0] at e
  exact int_num (e.trans (by show (0 + k) % 2 ^ 64 = k; omega)) hk
end

variable {v : Huff.V} {P : Addr} {m m' : Mem} {w : Where} {s : sequenceDecs} {q : Slice seqVals} {z : Dec.Fills}
theorem pre_of (e : At v P m w s q) (h : Holds w m s q) (g : good s) (hz : z = .one → few s) (hl : (s.literals.data.size : Int) < 1099511627776) : Dec.Pre (given w s q) v z P m :=
  ⟨e.args, good_eq e.toStarts h.toReads g hz, e.seqs, by rw [show num m (given w s q).ctx 128 = _ from e.litRemain]; omega, e.places⟩

theorem seqsOf_size {a : Addr} : (seqsOf m a q).data.size = q.data.size := by simp [seqsOf]
/-- What a decoder leaves in memory is what the contract says. -/
theorem gives_of (e : At v P m w s q) (h : Holds w m s q) (g : good s) (h0 : s.seqSize = 0) (hn : (q.data.size : Int) < 1099511627776) (hl : (s.literals.data.size : Int) < 1099511627776)
    (p : Dec.Post (given w s q) v P m m') : (Holds w m' (behind w.toSource m' s) (seqsOf m' w.seqs q) ∧ Others w q v P m m') ∧
      gives s (behind w.toSource m' s) (seqsOf m' w.seqs q) (int m' (P + 24)) (int m' (w.ctx + 96)) (int m' (w.ctx + 128)) := by
  have dr : (given w s q).result m = (inp s).decoded q.data.size s.literals.data.size := by
    unfold Dec.Given.result; rw [show num m (given w s q).ctx 128 = s.literals.data.size from e.litRemain]; exact decoded_eq e.toStarts h.toReads g _
  have keep := keep_of e.places p.same (by
    have low := e.places.low
    simp only [Dec.Given.wr, given, src, List.cons_append, List.nil_append, List.forall_mem_cons, List.forall_mem_append] at low ⊢
    obtain ⟨-, l1, l2, l3, -⟩ := low
    refine ⟨⟨_, .head _, fun a => ?_⟩, ⟨_, .head _, fun a => ?_⟩, ⟨_, .tail _ (.head _), fun a => ?_⟩, ⟨_, .tail _ (.tail _ (.head _)), fun a => ?_⟩, ⟨_, .tail _ (.tail _ (.head _)), fun a => ?_⟩,
      ⟨_, .tail _ (.tail _ (.tail _ (.head _))), fun a => id⟩, fun r hr => ⟨r, by simp [hr], fun a => id⟩, ⟨⟨P + 24, 8⟩, by simp, fun a => id⟩, fun r hr => absurd hr List.not_mem_nil⟩
    all_goals simp only [Region.Contains]; bv_omega)
  have qs := seqsOf_size (m := m') (q := q) (a := w.seqs)
  refine ⟨⟨⟨reads_behind h.toReads e.places keep (by simp [Dec.Given.rd, given, src]) (fun p => by cases p <;> simp [Dec.Given.rd, given, src]), fun i hi => ?_⟩, p.same⟩, ?_, rfl⟩
  · have hi : i < q.data.size := by omega
    have e : (seqsOf m' w.seqs q).data[i]! = { ll := int m' (w.seqs + BitVec.ofNat 64 (24 * i)), ml := int m' (w.seqs + BitVec.ofNat 64 (24 * i + 8)), mo := int m' (w.seqs + BitVec.ofNat 64 (24 * i + 16)) } := by simp [seqsOf, hi]
    rw [e]; rfl
  · rw [qs]
    have r := p.result; rw [dr] at r
    show Dec.In.Gives (inp s) _ _ _
    unfold Dec.In.Gives
    revert r
    cases c : (inp s).decoded q.data.size s.literals.data.size with
    | some a =>
      obtain ⟨l, x⟩ := a
      rintro ⟨r0, d⟩
      have sz := g.1.size_le c
      have ⟨dv, dp⟩ := left_eq h.toReads d.left
      refine ⟨int_num r0 (by decide), ?_, ⟨d.left.bit.1, d.left.bit.2⟩, dv, dp, int_num d.lits (by omega), size_eq h.toReads h0 (by omega) d.size⟩
      refine Eq.trans ?_ d.seqs.symm
      have ql : (seqsOf m' w.seqs q).data.toList = (List.range q.data.size).map fun i => ({ ll := int m' (w.seqs + BitVec.ofNat 64 (24 * i)), ml := int m' (w.seqs + BitVec.ofNat 64 (24 * i + 8)), mo := int m' (w.seqs + BitVec.ofNat 64 (24 * i + 16)) } : seqVals) := by simp [seqsOf]
      dsimp only; rw [ql, List.map_map]
      exact List.map_congr_left fun i hi => rfl
    | none =>
      rintro (⟨r, i⟩ | ⟨r, c0, u⟩)
      · have i : num m' w.ctx 96 < q.data.size := i
        have e1 := int_num (m := m') (a := P) (k := 24) rfl (by omega); have e2 := int_num (m := m') (a := w.ctx) (k := 96) rfl (by omega)
        left
        refine ⟨?_, ?_, ?_⟩
        · show (int m' (P + BitVec.ofNat 64 24)).toInt = 1 ∨ (int m' (P + BitVec.ofNat 64 24)).toInt = 4 ∨ (int m' (P + BitVec.ofNat 64 24)).toInt = 6
          rw [e1]; omega
        · show 0 ≤ (int m' (w.ctx + BitVec.ofNat 64 96)).toInt; omega
        · show (int m' (w.ctx + BitVec.ofNat 64 96)).toInt < _; omega
      · exact .inr ⟨int_num r (by decide), c0, u⟩

/-- amd64, with BMI2 and without; and the functions that fill the reader once or twice for a sequence. -/
theorem decode_amd64 (bmi2 : Bool) (z : Dec.Fills) {v : VG.X86_64.State} (e : At (AMD64.kind bmi2) P v.mem w s q) (h : Holds w v.mem s q) (g : good s) (h0 : s.seqSize = 0)
    (hz : z = .one → few s) (hn : (q.data.size : Int) < 1099511627776) (hl : (s.literals.data.size : Int) < 1099511627776)
    (rd : v.rd = (given w s q).rd P) (wr : v.wr = (given w s q).wr (AMD64.kind bmi2) P) (sp : (v.gpr .rsp).toNat + 56 = P.toNat) :
    VRun AMD64.vexec VG.X86_64.eval (AMD64.dec bmi2 z) (fun u => ((Holds w u.mem (behind w.toSource u.mem s) (seqsOf u.mem w.seqs q) ∧ Others w q (AMD64.kind bmi2) P v.mem u.mem) ∧
      gives s (behind w.toSource u.mem s) (seqsOf u.mem w.seqs q) (int u.mem (P + 24)) (int u.mem (w.ctx + 96)) (int u.mem (w.ctx + 128))) ∧ u.gpr .rsp = v.gpr .rsp) (AMD64.dec bmi2 z .entry) v :=
  (AMD64.decode_vg bmi2 z (pre_of e h g hz hl) rd wr sp).mono fun _ r => ⟨gives_of e h g h0 hn hl r.1, r.2⟩
/-- arm64 -/
theorem decode_arm64 (z : Dec.Fills) {v : VG.AArch64.State} (e : At .arm64 P v.mem w s q) (h : Holds w v.mem s q) (g : good s) (h0 : s.seqSize = 0)
    (hz : z = .one → few s) (hn : (q.data.size : Int) < 1099511627776) (hl : (s.literals.data.size : Int) < 1099511627776)
    (rd : v.rd = (given w s q).rd P) (wr : v.wr = (given w s q).wr .arm64 P) (sp : v.sp.toNat + 72 = P.toNat) :
    VRun ARM64.vexec VG.AArch64.eval (ARM64.dec z) (fun u => ((Holds w u.mem (behind w.toSource u.mem s) (seqsOf u.mem w.seqs q) ∧ Others w q .arm64 P v.mem u.mem) ∧
      gives s (behind w.toSource u.mem s) (seqsOf u.mem w.seqs q) (int u.mem (P + 24)) (int u.mem (w.ctx + 96)) (int u.mem (w.ctx + 128))) ∧ ARM64.Kept v u) (ARM64.dec z .entry) v :=
  (ARM64.decode_vg z (pre_of e h g hz hl) rd wr sp).mono fun _ r => ⟨gives_of e h g h0 hn hl r.1, r.2⟩
end decgo

/-! `At`, `Holds`, `good` and `few` can all be true, with the memory of `proofs/Zstd/Dec/Test.lean`: one sequence, tables of one cell, and 5 literals. -/
section
open decgo
def exWhere : Where := ⟨⟨0x10000, 0x2000, 0x3000, 0x5000, fun | .ll => 0x20000 | .ml => 0x21000 | .off => 0x22000⟩, 0x4000⟩
/-- A table of `n + 1` cells. -/
def exTable (w : decSymbol) (n : Nat) : Array decSymbol := (w :: List.replicate n 0).toArray
theorem ex_size {w n} : (exTable w n).size = n + 1 := by simp [exTable]
theorem ex_word {w : decSymbol} {n i : Nat} (h : i < n + 1) : ((exTable w n).toList.map (·.toNat)).getD i 0 = if i = 0 then w.toNat else 0 := by
  cases i with
  | zero => simp [exTable]
  | succ i => simp [exTable, List.getD_eq_getElem?_getD, show i < n by omega]
def exPart (first : decSymbol) : sequenceDec :=
  { (default : sequenceDec) with fse := some { (default : fseDecoder) with dt := ⟨exTable first 511, by rw [ex_size]; decide⟩ }, state := { (default : fseState) with state := first } }
/-- The first cell of a table; the others are 0. -/
def exFirst : Part → decSymbol | .ml => 0x300000000 | _ => 0
def exDecs : sequenceDecs := { (default : sequenceDecs) with
  litLengths := exPart (exFirst .ll), matchLengths := exPart (exFirst .ml), offsets := exPart (exFirst .off)
  prevOffset := ⟨#[1, 4, 8], by simp⟩, literals := ⟨Array.replicate 5 0, by simp⟩
  br := some { «in» := ⟨#[1], by simp⟩, value := 1, cursor := 0, bitsRead := 64 } }
def exSeqs : Slice seqVals := ⟨#[{ ll := 0, ml := 0, mo := 0 }], by simp⟩
attribute [local irreducible] exTable
theorem ex_tab (p : Part) : (inp exDecs).tab p = (exTable (exFirst p) 511).toList.map (·.toNat) := by cases p <;> rfl
example (v : Huff.V) : At v 0x1000 Dec.sampleMem exWhere exDecs exSeqs where
  args := by decide +kernel
  inn := by decide +kernel
  tabs p := by cases p <;> decide +kernel
  states p := by cases p <;> decide +kernel
  iteration := by decide +kernel
  seqs := by decide +kernel
  litRemain := by decide +kernel
  places := by cases v <;> exact Fse.places_of (by decide +kernel)
example : Holds exWhere Dec.sampleMem exDecs exSeqs where
  inn := by decide +kernel
  value := by decide +kernel
  cursor := by decide +kernel
  bitsRead := by decide +kernel
  tab p i hi := by
    have a : ∀ j, j < 8 → ∀ k, k < 64 → num Dec.sampleMem (exWhere.dt p) (8 * (64 * j + k)) = if 64 * j + k = 0 then (exFirst p).toNat else 0 := by cases p <;> decide +kernel
    have := a (i / 64) (by omega) (i % 64) (Nat.mod_lt _ (by decide))
    rw [Nat.div_add_mod] at this
    rw [this, word, ex_tab, ex_word hi]
  prev := by decide +kernel
  seqSize := by decide +kernel
  seqs := by decide +kernel
theorem ex_cell {p c} (h : (inp exDecs).has p c) : c = Dec.sampleCell p := by
  rcases h with rfl | ⟨i, hi, rfl⟩
  · cases p <;> decide +kernel
  · obtain rfl : i = 0 := by cases p <;> exact Nat.lt_one_iff.mp hi
    cases p <;> decide +kernel
example : good exDecs := by
  refine ⟨⟨by decide +kernel, fun p => by cases p <;> decide +kernel, fun p c h => ?_, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩
  rw [ex_cell h]; cases p <;> exact ⟨⟨by decide +kernel, by decide +kernel⟩, by decide +kernel⟩
example : few exDecs := ⟨fun _ => 0, fun p c h => by rw [ex_cell h]; cases p <;> decide, by decide⟩
end
