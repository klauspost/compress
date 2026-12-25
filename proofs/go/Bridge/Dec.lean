import Bridge.Mem
import Zstd.AMD64.Dec
import Zstd.ARM64.Dec
import Zstd.Dec.Test
import decgo.lemmas
/-! The contract that go2lean trusts for the functions `sequenceDecs_decode_…` is what the assembly does, on both processors: `gives` holds for what a decoder leaves in
memory. Not proved: `At`, that `decode` sets the fields of the context as it should, and that Go's objects are apart. -/
open Go2Lean Bridge Zstd Zstd.Asm Zstd.Seq
open VG (Mem Addr Region InRegions)
namespace decgo

/-- Where the assembly finds what Go gives it. -/
structure Where where
  (s br ctx inn seqs : Addr)
  dt : Part → Addr
/-- The word of a table that a part's `fse.dt` has. -/
def word (s : sequenceDecs) (p : Part) (i : Nat) : Nat := ((inp s).tab p).getD i 0
/-- A number of a sequence, of 64 bits. -/
def vals (q : seqVals) : BitVec 64 × BitVec 64 × BitVec 64 := (q.ll.toBitVec, q.ml.toBitVec, q.mo.toBitVec)
/-- The decoder `s`, with its reader and tables, and the sequences `q` are in memory. -/
structure Holds (w : Where) (m : Mem) (s : sequenceDecs) (q : Slice seqVals) : Prop where
  inn : bn m w.inn (s.br.getD default).«in».data.size = (inp s).inn
  value : m.readW (w.br + 24) 64 = (s.br.getD default).value.toBitVec
  cursor : m.readW (w.br + 32) 64 = (s.br.getD default).cursor.toBitVec
  bitsRead : m (w.br + 40) = (s.br.getD default).bitsRead.toBitVec
  tab : ∀ p i, i < 512 → num m (w.dt p) (8 * i) = word s p i
  prev : m.readW (w.s + 144) 64 = (s.prevOffset.data[0]!).toBitVec ∧ m.readW (w.s + 152) 64 = (s.prevOffset.data[1]!).toBitVec ∧ m.readW (w.s + 160) 64 = (s.prevOffset.data[2]!).toBitVec
  seqSize : m.readW (w.s + 256) 64 = s.seqSize.toBitVec
  seqs : ∀ i, i < q.data.size → (m.readW (w.seqs + BitVec.ofNat 64 (24 * i)) 64, m.readW (w.seqs + BitVec.ofNat 64 (24 * i + 8)) 64, m.readW (w.seqs + BitVec.ofNat 64 (24 * i + 16)) 64) = vals q.data[i]!

/-- What the assembly's contract calls these. -/
def given (w : Where) (s : sequenceDecs) (q : Slice seqVals) : Dec.Given :=
  ⟨⟨w.s, w.br, w.ctx, w.inn, (s.br.getD default).«in».data.size, q.data.size, w.dt, fun p => 2 ^ (inp s).log p⟩, w.seqs⟩
/-- What `decode` puts in the context for the assembly, whose arguments are at `P`, and that Go's objects are apart. -/
structure At (v : Huff.V) (P : Addr) (m : Mem) (w : Where) (s : sequenceDecs) (q : Slice seqVals) : Prop where
  args : m.readW P 64 = w.s ∧ m.readW (P + 8) 64 = w.br ∧ m.readW (P + 16) 64 = w.ctx
  inn : m.readW w.br 64 = w.inn
  tabs : ∀ p : Part, m.readW (w.ctx + BitVec.ofNat 64 (24 * p.n)) 64 = w.dt p
  states : ∀ p : Part, num m w.ctx (72 + 8 * p.n) = (inp s).state p
  iteration : num m w.ctx 96 + 1 = q.data.size
  seqs : m.readW (w.ctx + 104) 64 = w.seqs
  litRemain : num m w.ctx 128 = s.literals.data.size
  places : Places ((given w s q).rd P) ((given w s q).wr v P)

variable {v : Huff.V} {P : Addr} {m m' : Mem} {w : Where} {s : sequenceDecs} {q : Slice seqVals} {z : Dec.Fills}
theorem small_int {b : BitVec 64} (h : b.toNat < 2 ^ 63) : (⟨⟨b⟩⟩ : Int64).toInt = b.toNat := by
  rw [show (⟨⟨b⟩⟩ : Int64).toInt = b.toInt from rfl, BitVec.toInt_eq_toNat_cond, ite_eq_left (by omega)]
theorem value_eq (h : Holds w m s q) : (given w s q).value m = (inp s).value := congrArg BitVec.toNat h.value
theorem cursor_eq (h : Holds w m s q) : (given w s q).cursor m = (inp s).cursor := congrArg BitVec.toNat h.cursor
theorem used_eq (h : Holds w m s q) : (given w s q).bitsRead m = (inp s).used := congrArg BitVec.toNat h.bitsRead
theorem stream_eq (h : Holds w m s q) : (given w s q).stream m = Huff.stream (inp s).inn := by rw [← h.inn, stream_bn]; rfl
theorem table_eq (h : Holds w m s q) (p : Part) (i : Nat) (hi : i < 512) : (given w s q).table m p i = (inp s).table p i := congrArg (Dec.cell p) (h.tab p i hi)
theorem log_lt (g : good s) (p : Part) : 2 ^ (inp s).log p ≤ 512 := Nat.pow_le_pow_right (by decide) (g.1.size p).2
theorem has_eq (e : At v P m w s q) (h : Holds w m s q) (g : good s) {p c} (a : (given w s q).has m p c) : (inp s).has p c := by
  rcases a with rfl | ⟨i, hi, rfl⟩
  · exact .inl (congrArg (Dec.cell p) (e.states p))
  · exact .inr ⟨i, hi, table_eq h p i (Nat.lt_of_lt_of_le hi (log_lt g p))⟩
theorem start_eq (e : At v P m w s q) (h : Holds w m s q) (g : good s) : (given w s q).start m s.literals.data.size = (inp s).start s.literals.data.size := by
  unfold Dec.Src.start Dec.In.start
  rw [cursor_eq h, used_eq h]
  have hs : (fun p : Part => Dec.cell p (num m (given w s q).ctx (72 + 8 * p.n))) = fun p => Dec.cell p ((inp s).state p) := funext fun p => congrArg (Dec.cell p) (e.states p)
  have h1 : num m (given w s q).s 144 = (inp s).prev.r1 := congrArg BitVec.toNat h.prev.1
  have h2 : num m (given w s q).s 152 = (inp s).prev.r2 := congrArg BitVec.toNat h.prev.2.1
  have h3 : num m (given w s q).s 160 = (inp s).prev.r3 := congrArg BitVec.toNat h.prev.2.2
  rw [hs, h1, h2, h3]
theorem decoded_eq (e : At v P m w s q) (h : Holds w m s q) (g : good s) : (given w s q).result m = (inp s).decoded q.data.size s.literals.data.size := by
  unfold Dec.Given.result Dec.Src.decoded Dec.In.decoded
  rw [show num m (given w s q).ctx 128 = s.literals.data.size from e.litRemain, used_eq h, start_eq e h g, stream_eq h]
  congr 1
  exact Dec.all_congr g.1 (fun p i hi => table_eq h p i (Nat.lt_of_lt_of_le hi (log_lt g p))) _ g.1.start

theorem pre_of (e : At v P m w s q) (h : Holds w m s q) (g : good s) (hz : z = .one → few s) (hl : (s.literals.data.size : Int) < 1099511627776) : Dec.Pre (given w s q) v z P m := by
  obtain ⟨⟨a, a'⟩, ⟨b, b'⟩, c, c'⟩ := g.1.prev
  refine ⟨e.args, ⟨e.iteration, e.inn, e.tabs, ?_, log_lt g, fun p c hc => (g.1.cells p c (has_eq e h g hc)).1, fun hz' => ?_, fun d hd => ?_⟩, e.seqs, ?_, e.places⟩
  · rw [value_eq h, cursor_eq h, used_eq h, stream_eq h]
    have := g.1.reader; simp only [List.length_map, Array.length_toList] at this; exact this
  · obtain ⟨most, x, y⟩ := hz hz'
    exact ⟨most, fun p c hc => x p c (has_eq e h g hc), y⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · rw [show num m (given w s q).s 144 = (inp s).prev.r1 from congrArg BitVec.toNat h.prev.1]; exact ⟨a, a'⟩
    · rw [show num m (given w s q).s 152 = (inp s).prev.r2 from congrArg BitVec.toNat h.prev.2.1]; exact ⟨b, b'⟩
    · rw [show num m (given w s q).s 160 = (inp s).prev.r3 from congrArg BitVec.toNat h.prev.2.2]; exact ⟨c, c'⟩
  · rw [show num m (given w s q).ctx 128 = _ from e.litRemain]; omega

/-- What a decoder leaves in memory are values of the model. -/
theorem gives_of (e : At v P m w s q) (h : Holds w m s q) (g : good s) (h0 : s.seqSize = 0) (hn : (q.data.size : Int) < 1099511627776) (hl : (s.literals.data.size : Int) < 1099511627776)
    (p : Dec.Post (given w s q) v P m m') : ∃ (t : sequenceDecs) (q' : Slice seqVals) (ret iteration litRemain : Int64), Holds w m' t q' ∧ q'.data.size = q.data.size ∧ t.br.isSome ∧
      m'.readW (P + 24) 64 = ret.toBitVec ∧ m'.readW (w.ctx + 96) 64 = iteration.toBitVec ∧ m'.readW (w.ctx + 128) 64 = litRemain.toBitVec ∧ gives s t q' ret iteration litRemain := by
  have dr := decoded_eq e h g
  -- What it may only read is as it was.
  have keep : ∀ r ∈ (given w s q).rd P, ∀ a, r.Contains a 1 → m' a = m a := by
    intro r hr a ha
    refine p.same a ?_
    have low := e.places.low; have ap := e.places.apart.2
    simp only [Dec.Given.wr, given, List.cons_append, List.nil_append, List.forall_mem_cons, List.forall_mem_append] at low ap
    obtain ⟨-, l1, l2, l3, l4, -⟩ := low
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := ap
    have b1 := a1 r hr a; have b2 := a2 r hr a; have b3 := a3 r hr a; have b4 := a4 r hr a
    simp only [Region.Contains] at b1 b2 b3 b4 ha
    rintro ⟨r', hr', c⟩
    simp only [given, List.mem_cons] at hr'
    rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | hr'
    · simp only [Region.Contains] at c; exact b1 (by bv_omega) ha
    · simp only [Region.Contains] at c; exact b1 (by bv_omega) ha
    · simp only [Region.Contains] at c; exact b2 (by bv_omega) ha
    · simp only [Region.Contains] at c; exact b3 (by bv_omega) ha
    · simp only [Region.Contains] at c; exact b3 (by bv_omega) ha
    · exact a4 r hr a c ha
    · rcases List.mem_append.1 hr' with hr' | hr'
      · exact a5 r' hr' r hr a c ha
      · rw [List.mem_singleton.1 hr'] at c; exact a6.1 r hr a c ha
  let br' : bitReader := { (s.br.getD default) with value := ⟨m'.readW (w.br + 24) 64⟩, cursor := ⟨⟨m'.readW (w.br + 32) 64⟩⟩, bitsRead := ⟨m' (w.br + 40)⟩ }
  let W : Addr → Int64 := fun a => ⟨⟨m'.readW a 64⟩⟩
  let t : sequenceDecs := { s with br := some br', prevOffset := ⟨#[W (w.s + 144), W (w.s + 152), W (w.s + 160)], by simp⟩, seqSize := W (w.s + 256) }
  let q' : Slice seqVals := ⟨((List.range q.data.size).map fun i => { ll := W (w.seqs + BitVec.ofNat 64 (24 * i)), ml := W (w.seqs + BitVec.ofNat 64 (24 * i + 8)), mo := W (w.seqs + BitVec.ofNat 64 (24 * i + 16)) }).toArray, by simpa using q.size_lt⟩
  have qs : q'.data.size = q.data.size := by simp [q']
  refine ⟨t, q', W (P + 24), W (w.ctx + 96), W (w.ctx + 128), ⟨?_, rfl, rfl, rfl, fun p i hi => ?_, ⟨rfl, rfl, rfl⟩, rfl, fun i hi => ?_⟩, qs, rfl, rfl, rfl, rfl, ?_, rfl⟩
  · refine Eq.trans ?_ h.inn
    have := e.places.low ⟨w.inn, (s.br.getD default).«in».data.size⟩ (by simp [Dec.Given.rd, given])
    refine bn_same fun i hi => keep ⟨w.inn, (s.br.getD default).«in».data.size⟩ (by simp [Dec.Given.rd, given]) _ ?_
    have hi : i < (s.br.getD default).«in».data.size := hi
    simp only [Region.Contains] at this ⊢; bv_omega
  · refine Eq.trans ?_ (h.tab p i hi)
    have mem : (⟨w.dt p, 4096⟩ : Region) ∈ (given w s q).rd P := by cases p <;> simp [Dec.Given.rd, given]
    have := e.places.low _ (List.mem_append_left _ mem)
    have := read_same (m := m) (m' := m') (a := w.dt p + BitVec.ofNat 64 (8 * i)) (w := 8) fun j hj => keep _ mem _ (by simp only [Region.Contains] at this ⊢; bv_omega)
    simpa only [num, Mem.readW, BitVec.setWidth_eq] using this
  · have hi : i < q.data.size := by omega
    have e : q'.data[i]! = { ll := W (w.seqs + BitVec.ofNat 64 (24 * i)), ml := W (w.seqs + BitVec.ofNat 64 (24 * i + 8)), mo := W (w.seqs + BitVec.ofNat 64 (24 * i + 16)) } := by simp [q', hi]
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
      have d0 : num m (given w s q).s 256 = 0 := by rw [show num m (given w s q).s 256 = _ from congrArg BitVec.toNat h.seqSize, h0]; rfl
      have ds := d.size; rw [d0] at ds
      have ds : num m' w.s 256 = Dec.made l := ds.trans (by unfold Dec.made at sz ⊢; omega)
      obtain ⟨p1, p2, p3⟩ := d.left.prev
      have dl : num m' w.ctx 128 = x.lits := d.lits
      have iv : ∀ (a : Addr) (k n : Nat), num m' a k = n → n < 2 ^ 63 → (W (a + BitVec.ofNat 64 k)).toInt = n := fun a k n e l => by
        rw [← e]; exact small_int (by rw [show (m'.readW (a + BitVec.ofNat 64 k) 64).toNat = n from e]; exact l)
      refine ⟨?_, ?_, ⟨d.left.bit.1, d.left.bit.2⟩, ?_, ?_, ?_, ?_⟩
      · exact iv P 24 0 r0 (by decide)
      · refine Eq.trans ?_ d.seqs.symm
        have ql : q'.data.toList = (List.range q.data.size).map fun i => ({ ll := W (w.seqs + BitVec.ofNat 64 (24 * i)), ml := W (w.seqs + BitVec.ofNat 64 (24 * i + 8)), mo := W (w.seqs + BitVec.ofNat 64 (24 * i + 16)) } : seqVals) := by simp [q']
        dsimp only; rw [ql, List.map_map]
        refine List.map_congr_left fun i hi => ?_
        rfl
      · exact d.left.value.trans (by rw [stream_eq h]; rfl)
      · exact congr (congr (congrArg Prev.mk p1) p2) p3
      · exact iv w.ctx 128 _ dl (by omega)
      · exact iv w.s 256 _ ds (by omega)
    | none =>
      intro r
      have iv : ∀ (a : Addr) (k : Nat), num m' a k < 2 ^ 63 → (W (a + BitVec.ofNat 64 k)).toInt = num m' a k := fun a k l => small_int l
      rcases r with ⟨r, i⟩ | ⟨r, c0, u⟩
      · have i : num m' w.ctx 96 < q.data.size := i
        have e1 := iv P 24 (by omega); have e2 := iv w.ctx 96 (by omega)
        left
        refine ⟨?_, ?_, ?_⟩
        · show (W (P + BitVec.ofNat 64 24)).toInt = 1 ∨ (W (P + BitVec.ofNat 64 24)).toInt = 4 ∨ (W (P + BitVec.ofNat 64 24)).toInt = 6
          rw [e1]; omega
        · show 0 ≤ (W (w.ctx + BitVec.ofNat 64 96)).toInt; omega
        · show (W (w.ctx + BitVec.ofNat 64 96)).toInt < _; omega
      · have e1 := iv P 24 (by omega)
        exact .inr ⟨e1.trans (by rw [r]; rfl), c0, u⟩

/-- amd64, with BMI2 and without; and the functions that fill the reader once or twice for a sequence. -/
theorem decode_amd64 (bmi2 : Bool) (z : Dec.Fills) {v : VG.X86_64.State} (e : At (AMD64.kind bmi2) P v.mem w s q) (h : Holds w v.mem s q) (g : good s) (h0 : s.seqSize = 0)
    (hz : z = .one → few s) (hn : (q.data.size : Int) < 1099511627776) (hl : (s.literals.data.size : Int) < 1099511627776)
    (rd : v.rd = (given w s q).rd P) (wr : v.wr = (given w s q).wr (AMD64.kind bmi2) P) (sp : (v.gpr .rsp).toNat + 56 = P.toNat) :
    VRun AMD64.vexec VG.X86_64.eval (AMD64.dec bmi2 z) (fun u => (∃ t q' ret iteration litRemain, Holds w u.mem t q' ∧ q'.data.size = q.data.size ∧ t.br.isSome ∧ u.mem.readW (P + 24) 64 = Int64.toBitVec ret ∧
      u.mem.readW (w.ctx + 96) 64 = Int64.toBitVec iteration ∧ u.mem.readW (w.ctx + 128) 64 = Int64.toBitVec litRemain ∧ gives s t q' ret iteration litRemain) ∧ u.gpr .rsp = v.gpr .rsp) (AMD64.dec bmi2 z .entry) v :=
  (AMD64.decode_vg bmi2 z (pre_of e h g hz hl) rd wr sp).mono fun _ r => ⟨gives_of e h g h0 hn hl r.1, r.2⟩
/-- arm64 -/
theorem decode_arm64 (z : Dec.Fills) {v : VG.AArch64.State} (e : At .arm64 P v.mem w s q) (h : Holds w v.mem s q) (g : good s) (h0 : s.seqSize = 0)
    (hz : z = .one → few s) (hn : (q.data.size : Int) < 1099511627776) (hl : (s.literals.data.size : Int) < 1099511627776)
    (rd : v.rd = (given w s q).rd P) (wr : v.wr = (given w s q).wr .arm64 P) (sp : v.sp.toNat + 72 = P.toNat) :
    VRun ARM64.vexec VG.AArch64.eval (ARM64.dec z) (fun u => (∃ t q' ret iteration litRemain, Holds w u.mem t q' ∧ q'.data.size = q.data.size ∧ t.br.isSome ∧ u.mem.readW (P + 24) 64 = Int64.toBitVec ret ∧
      u.mem.readW (w.ctx + 96) 64 = Int64.toBitVec iteration ∧ u.mem.readW (w.ctx + 128) 64 = Int64.toBitVec litRemain ∧ gives s t q' ret iteration litRemain) ∧ ARM64.Kept v u) (ARM64.dec z .entry) v :=
  (ARM64.decode_vg z (pre_of e h g hz hl) rd wr sp).mono fun _ r => ⟨gives_of e h g h0 hn hl r.1, r.2⟩
end decgo

/-! `At`, `Holds`, `good` and `few` can all be true, with the memory of `proofs/Zstd/Dec/Test.lean`: one sequence, tables of one cell, and 5 literals. -/
section
open decgo
def exWhere : Where := ⟨0x10000, 0x2000, 0x3000, 0x5000, 0x4000, fun | .ll => 0x20000 | .ml => 0x21000 | .off => 0x22000⟩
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
