import Bridge.Mem
import Zstd.AMD64.Exe
import Zstd.ARM64.Exe
import Zstd.Exe.Test
import decgo.lemmasx
/-! The contract that go2lean trusts for the functions `sequenceDecs_executeSimple_…` is what the assembly does, on both processors. Not proved: `AtX`, that `executeSimple`
sets the fields of the context as it should, and that Go's objects are apart. -/
open Go2Lean Bridge Zstd Zstd.Asm Zstd.Seq Zstd.Copy
open Zstd.Exe hiding nb
open VG (Mem Addr Region InRegions)
namespace decgo
/-- Where the assembly finds what Go gives it. -/
structure WhereX where
  (ctx seqs out his lit : Addr)
/-- The sequences `q`, the output, the history and the literals are in memory. -/
structure HoldsX (w : WhereX) (m : Mem) (q : Slice seqVals) (out hist lits : Slice UInt8) : Prop where
  seqs : ∀ i, i < q.data.size → (m.readW (w.seqs + BitVec.ofNat 64 (24 * i)) 64, m.readW (w.seqs + BitVec.ofNat 64 (24 * i + 8)) 64, m.readW (w.seqs + BitVec.ofNat 64 (24 * i + 16)) 64) =
    (q.data[i]!.ll.toBitVec, q.data[i]!.ml.toBitVec, q.data[i]!.mo.toBitVec)
  out : bytes m w.out out.data.size = by8 (nb out)
  his : bytes m w.his hist.data.size = by8 (nb hist)
  lit : bytes m w.lit lits.data.size = by8 (nb lits)
/-- What the assembly's contract calls these. `c` is the capacity of the output. -/
def givenX (w : WhereX) (q : Slice seqVals) (hist lits : Slice UInt8) (t c : Int64) : Exe.Given :=
  ⟨w.ctx, w.seqs, w.out, w.his, w.lit, q.data.size, t.toInt.toNat, c.toInt.toNat, hist.data.size, lits.data.size⟩
/-- What `executeSimple` puts in the context for the assembly, whose argument is at `P`, and that Go's objects are apart. The slack `z` behind the literals is in their capacity. -/
structure AtX (v : Asm.Arch) (z : Slack) (P : Addr) (m : Mem) (w : WhereX) (q : Slice seqVals) (hist lits : Slice UInt8) (t win c : Int64) : Prop where
  arg : m.readW P 64 = w.ctx
  ptrs : m.readW w.ctx 64 = w.seqs ∧ m.readW (w.ctx + 32) 64 = w.out ∧ m.readW (w.ctx + 56) 64 = w.his ∧ m.readW (w.ctx + 80) 64 = w.lit
  nums : num m w.ctx 8 = q.data.size ∧ num m w.ctx 64 = hist.data.size ∧ num m w.ctx 24 = 0 ∧ num m w.ctx 104 = t.toInt.toNat ∧ num m w.ctx 112 = 0 ∧ num m w.ctx 120 = win.toInt.toNat
  places : Places ((givenX w q hist lits t c).rd z P) ((givenX w q hist lits t c).wr v P)

variable {v : Asm.Arch} {z : Slack} {P : Addr} {m m' : Mem} {w : WhereX} {q : Slice seqVals} {out hist lits : Slice UInt8} {t win c : Int64}
/-- The sequences as the format has them. -/
abbrev sq (q : Slice seqVals) : List Seq := q.data.toList.map fun q => ⟨q.ll.toBitVec.toNat, q.ml.toBitVec.toNat, q.mo.toBitVec.toNat⟩
theorem all_eq (h : HoldsX w m q out hist lits) : (givenX w q hist lits t c).all m = sq q := by
  refine List.ext_getElem? fun i => ?_
  by_cases hi : i < q.data.size
  · have := h.seqs i hi
    simp only [Prod.mk.injEq] at this
    obtain ⟨a, b, e⟩ := this
    have E : (givenX w q hist lits t c).seq m i = ⟨q.data[i]!.ll.toBitVec.toNat, q.data[i]!.ml.toBitVec.toNat, q.data[i]!.mo.toBitVec.toNat⟩ := by
      rw [← a, ← b, ← e]; rfl
    have L : (givenX w q hist lits t c).cnt = q.data.size := rfl
    simp only [Exe.Given.all, sq, List.getElem?_map, List.getElem?_range (L ▸ hi), Option.map_some, E]
    simp [hi]
  · rw [List.getElem?_eq_none (by simp [Exe.Given.all, givenX]; omega), List.getElem?_eq_none (by simp; omega)]
theorem bytes_take {a : Addr} {n k : Nat} (h : k ≤ n) : bytes m a k = (bytes m a n).take k := by
  simp [bytes, ← List.map_take, List.take_range, Nat.min_eq_left h]
theorem result_eq (e : AtX v z P m w q hist lits t win c) (h : HoldsX w m q out hist lits) (ht : t.toInt ≤ out.data.size) :
    (givenX w q hist lits t c).result m = exec win.toInt.toNat (sq q) (by8 (nb lits)) (by8 (nb hist) ++ by8 ((nb out).take t.toInt.toNat)) := by
  unfold Exe.Given.result
  rw [all_eq h, show num m (givenX w q hist lits t c).ctx 120 = _ from e.nums.2.2.2.2.2, show bytes m (givenX w q hist lits t c).lit (givenX w q hist lits t c).llen = _ from h.lit,
    show bytes m (givenX w q hist lits t c).his (givenX w q hist lits t c).hlen = _ from h.his,
    show bytes m (givenX w q hist lits t c).out (givenX w q hist lits t c).pos = by8 ((nb out).take t.toInt.toNat) from by
      show bytes m w.out t.toInt.toNat = _
      rw [bytes_take (n := out.data.size) (by omega), h.out]; simp [by8, List.map_take]]
theorem pre_ofX (e : AtX v z P m w q hist lits t win c) (h : HoldsX w m q out hist lits) (a : able q lits) (h0 : 0 ≤ t.toInt) (i : inside q t out) (hc : (out.data.size : Int) ≤ c.toInt)
    (hz : z = .over → slack q t c) (hw : 0 ≤ win.toInt) : Exe.Pre (givenX w q hist lits t c) v z P m := by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := e.nums
  have i : t.toInt + (size (sq q) : Int) ≤ out.data.size := i
  have wl := Int64.toInt_lt win
  refine ⟨e.arg, e.ptrs, ⟨n1, n2, n3, n4, n5, ?_⟩, by rw [all_eq h]; exact a.1, by rw [all_eq h]; exact a.2, ?_, e.places⟩
  · rw [show num m (givenX w q hist lits t c).ctx 120 = _ from n6]; omega
  · rw [all_eq h]
    show t.toInt.toNat + size (sq q) + z.n ≤ c.toInt.toNat
    cases z with
    | exact => show _ + 0 ≤ _; omega
    | over => have s : t.toInt + (size (sq q) : Int) + 32 ≤ c.toInt := hz rfl; show _ + 32 ≤ _; omega

/-- What a function leaves in memory are values of the model. -/
theorem gives_ofX (e : AtX v z P m w q hist lits t win c) (h : HoldsX w m q out hist lits) (h0 : 0 ≤ t.toInt) (i : inside q t out)
    (hq : (q.data.size : Int) < 1099511627776) (p : Exe.Post (givenX w q hist lits t c) v P m m') : ∃ (ok : Bool) (seqIndex outPosition litPosition : Int64) (out' : Slice UInt8),
      HoldsX w m' q out' hist lits ∧ m' (P + 8) = (if ok then 1 else 0) ∧ m'.readW (w.ctx + 24) 64 = seqIndex.toBitVec ∧ m'.readW (w.ctx + 104) 64 = outPosition.toBitVec ∧
      m'.readW (w.ctx + 112) 64 = litPosition.toBitVec ∧ out'.data.size = out.data.size ∧ (ok = true → 0 ≤ outPosition.toInt ∧ 0 ≤ litPosition.toInt ∧ runs q out hist lits out' t win outPosition litPosition) ∧
      (ok = false → fails q out hist lits t win ∧ 0 ≤ seqIndex.toInt ∧ seqIndex.toInt < q.data.size) := by
  have i : t.toInt + (size (sq q) : Int) ≤ out.data.size := i
  have dr := result_eq e h (by omega)
  -- What it may only read is as it was.
  have keep : ∀ r ∈ (givenX w q hist lits t c).rd z P, ∀ a, r.Contains a 1 → m' a = m a := by
    intro r hr a ha
    refine p.same a ?_
    have low := e.places.low; have ap := e.places.apart.2
    simp only [Exe.Given.wr, List.cons_append, List.nil_append, List.forall_mem_cons, List.forall_mem_append] at low ap
    obtain ⟨-, l1, l2, -⟩ := low
    obtain ⟨a1, a2, a3, a4⟩ := ap
    have b1 := a1 r hr a; have b2 := a2 r hr a
    simp only [Region.Contains] at b1 b2 ha
    rintro ⟨r', hr', c'⟩
    simp only [List.mem_cons] at hr'
    rcases hr' with rfl | rfl | rfl | hr'
    · simp only [Region.Contains] at c'; exact b1 (by bv_omega) ha
    · simp only [Region.Contains] at c'; exact b1 (by bv_omega) ha
    · simp only [Region.Contains] at c'; exact b2 (by bv_omega) ha
    · rcases List.mem_append.1 hr' with hr' | hr'
      · exact a3 r' hr' r hr a c' ha
      · rw [List.mem_singleton.1 hr'] at c'; exact a4.1 r hr a c' ha
  have kb : ∀ (b : Addr) (n k : Nat), (⟨b, n⟩ : Region) ∈ (givenX w q hist lits t c).rd z P → k ≤ n → bytes m' b k = bytes m b k := fun b n k hr hk => by
    have := e.places.low _ (List.mem_append_left _ hr)
    refine List.map_congr_left fun j hj => keep _ hr _ ?_
    have := List.mem_range.1 hj
    simp only [Region.Contains] at this ⊢; bv_omega
  let out' : Slice UInt8 := ⟨((List.range out.data.size).map fun i => (⟨m' (w.out + BitVec.ofNat 64 i)⟩ : UInt8)).toArray, by simpa using out.size_lt⟩
  have os : out'.data.size = out.data.size := by simp [out']
  have ob : bytes m' w.out out.data.size = by8 (nb out') := by
    simp only [bytes, by8, nb, out', List.map_map]
    exact List.map_congr_left fun j _ => BitVec.eq_of_toNat_eq (by simp)
  let W : Addr → Int64 := fun a => ⟨⟨m'.readW a 64⟩⟩
  have iv : ∀ (a : Addr) (k : Nat), num m' a k < 2 ^ 63 → (W (a + BitVec.ofNat 64 k)).toInt = num m' a k := fun a k l => by
    rw [show (W (a + BitVec.ofNat 64 k)).toInt = (m'.readW (a + BitVec.ofNat 64 k) 64).toInt from rfl, BitVec.toInt_eq_toNat_cond, ite_eq_left (by unfold num at l; omega)]; rfl
  have H : HoldsX w m' q out' hist lits := by
    refine ⟨fun j hj => ?_, by rw [os]; exact ob, (kb _ _ _ (by simp [Exe.Given.rd, givenX]) (Nat.le_refl _)).trans h.his, (kb w.lit (lits.data.size + z.n) _ (by simp [Exe.Given.rd, givenX]) (by omega)).trans h.lit⟩
    have mem : (⟨w.seqs, 24 * q.data.size⟩ : Region) ∈ (givenX w q hist lits t c).rd z P := by simp [Exe.Given.rd, givenX]
    have low := e.places.low _ (List.mem_append_left _ mem)
    have R : ∀ d, d + 8 ≤ 24 → m'.readW (w.seqs + BitVec.ofNat 64 (24 * j + d)) 64 = m.readW (w.seqs + BitVec.ofNat 64 (24 * j + d)) 64 := fun d hd => by
      have := read_same (m := m) (m' := m') (a := w.seqs + BitVec.ofNat 64 (24 * j + d)) (w := 8) fun l hl => keep _ mem _ (by simp only [Region.Contains] at low ⊢; bv_omega)
      exact BitVec.eq_of_toNat_eq (by simpa only [Mem.readW, BitVec.setWidth_eq] using this)
    rw [← h.seqs j hj, R 8 (by omega), R 16 (by omega)]
    have := R 0 (by omega); rw [Nat.add_zero] at this; rw [this]
  have r := p.result; rw [dr] at r
  revert r
  cases x : exec win.toInt.toNat (sq q) (by8 (nb lits)) (by8 (nb hist) ++ by8 ((nb out).take t.toInt.toNat)) with
  | some y =>
    obtain ⟨l, o⟩ := y
    rintro ⟨r0, r1, r2, r3, r4⟩
    have r4 : num m' w.ctx 112 ≤ lits.data.size := r4
    have ls := lits.size_lt; have us := out.size_lt
    have hl : (bytes m w.his hist.data.size).length = hist.data.size := by simp [bytes]
    have len := (exec_length x).1
    have pe : num m' w.ctx 104 = t.toInt.toNat + size (sq q) := by
      have a := congrArg List.length r2
      simp only [givenX, bytes, by8, List.length_append, List.length_map, List.length_range, List.length_take, Array.length_toList] at a len
      omega
    have i1 := iv w.ctx 104 (by omega); have i2 := iv w.ctx 112 (by omega)
    refine ⟨true, W (w.ctx + 24), W (w.ctx + 104), W (w.ctx + 112), out', H, r0, rfl, rfl, rfl, os, fun _ => ⟨?_, ?_, l, o, x, ?_, ?_, ?_, ?_⟩, fun h => by cases h⟩
    · show 0 ≤ (W (w.ctx + BitVec.ofNat 64 104)).toInt; omega
    · show 0 ≤ (W (w.ctx + BitVec.ofNat 64 112)).toInt; omega
    · show o = by8 (nb hist) ++ by8 ((nb out').take (W (w.ctx + BitVec.ofNat 64 104)).toInt.toNat)
      rw [i1, Int.toNat_natCast, ← h.his]
      refine r2.trans (congrArg _ ?_)
      show bytes m' w.out (num m' w.ctx 104) = _
      rw [bytes_take (n := out.data.size) (by omega), ob]; simp [by8, List.map_take]
    · show l = by8 ((nb lits).drop (W (w.ctx + BitVec.ofNat 64 112)).toInt.toNat)
      rw [i2, Int.toNat_natCast]
      refine r3.trans ?_
      rw [show bytes m (givenX w q hist lits t c).lit (givenX w q hist lits t c).llen = _ from h.lit]; simp [by8, List.map_drop]; rfl
    · show (W (w.ctx + BitVec.ofNat 64 104)).toInt.toNat ≤ (nb out').length
      rw [i1, nb_len, os]; omega
    · show (W (w.ctx + BitVec.ofNat 64 112)).toInt.toNat ≤ (nb lits).length
      rw [i2, nb_len]; omega
  | none =>
    rintro ⟨r0, r1⟩
    have r1 : num m' w.ctx 24 < q.data.size := r1
    have i1 := iv w.ctx 24 (by omega)
    refine ⟨false, W (w.ctx + 24), W (w.ctx + 104), W (w.ctx + 112), out', H, r0, rfl, rfl, rfl, os, (fun h => by cases h), fun _ => ⟨x, ?_, ?_⟩⟩
    · show 0 ≤ (W (w.ctx + BitVec.ofNat 64 24)).toInt; omega
    · show (W (w.ctx + BitVec.ofNat 64 24)).toInt < _; omega

/-- amd64: the function that copies up to 32 bytes too many, and the one that does not. -/
theorem execute_amd64 (z : Slack) {v : VG.X86_64.State} (e : AtX .amd64 z P v.mem w q hist lits t win c) (h : HoldsX w v.mem q out hist lits) (a : able q lits) (h0 : 0 ≤ t.toInt) (i : inside q t out)
    (hc : (out.data.size : Int) ≤ c.toInt) (hz : z = .over → slack q t c) (hw : 0 ≤ win.toInt) (hq : (q.data.size : Int) < 1099511627776)
    (rd : v.rd = (givenX w q hist lits t c).rd z P) (wr : v.wr = (givenX w q hist lits t c).wr .amd64 P) (sp : (v.gpr .rsp).toNat + 48 = P.toNat) :
    VRun AMD64.vexec VG.X86_64.eval (AMD64.exe z) (fun u => (∃ (ok : Bool) (seqIndex outPosition litPosition : Int64) (out' : Slice UInt8),
      HoldsX w u.mem q out' hist lits ∧ u.mem (P + 8) = (if ok then 1 else 0) ∧ u.mem.readW (w.ctx + 24) 64 = seqIndex.toBitVec ∧ u.mem.readW (w.ctx + 104) 64 = outPosition.toBitVec ∧
      u.mem.readW (w.ctx + 112) 64 = litPosition.toBitVec ∧ out'.data.size = out.data.size ∧ (ok = true → 0 ≤ outPosition.toInt ∧ 0 ≤ litPosition.toInt ∧ runs q out hist lits out' t win outPosition litPosition) ∧
      (ok = false → fails q out hist lits t win ∧ 0 ≤ seqIndex.toInt ∧ seqIndex.toInt < q.data.size)) ∧ u.gpr .rsp = v.gpr .rsp) (AMD64.exe z .entry) v :=
  (AMD64.execute_vg z (pre_ofX e h a h0 i hc hz hw) rd wr sp).mono fun _ r => ⟨gives_ofX e h h0 i hq r.1, r.2⟩
/-- arm64 -/
theorem execute_arm64 (z : Slack) {v : VG.AArch64.State} (e : AtX .arm64 z P v.mem w q hist lits t win c) (h : HoldsX w v.mem q out hist lits) (a : able q lits) (h0 : 0 ≤ t.toInt) (i : inside q t out)
    (hc : (out.data.size : Int) ≤ c.toInt) (hz : z = .over → slack q t c) (hw : 0 ≤ win.toInt) (hq : (q.data.size : Int) < 1099511627776)
    (rd : v.rd = (givenX w q hist lits t c).rd z P) (wr : v.wr = (givenX w q hist lits t c).wr .arm64 P) (sp : v.sp.toNat + 56 = P.toNat) :
    VRun ARM64.vexec VG.AArch64.eval (ARM64.exe z) (fun u => (∃ (ok : Bool) (seqIndex outPosition litPosition : Int64) (out' : Slice UInt8),
      HoldsX w u.mem q out' hist lits ∧ u.mem (P + 8) = (if ok then 1 else 0) ∧ u.mem.readW (w.ctx + 24) 64 = seqIndex.toBitVec ∧ u.mem.readW (w.ctx + 104) 64 = outPosition.toBitVec ∧
      u.mem.readW (w.ctx + 112) 64 = litPosition.toBitVec ∧ out'.data.size = out.data.size ∧ (ok = true → 0 ≤ outPosition.toInt ∧ 0 ≤ litPosition.toInt ∧ runs q out hist lits out' t win outPosition litPosition) ∧
      (ok = false → fails q out hist lits t win ∧ 0 ≤ seqIndex.toInt ∧ seqIndex.toInt < q.data.size)) ∧ ARM64.Kept v u) (ARM64.exe z .entry) v :=
  (ARM64.execute_vg z (pre_ofX e h a h0 i hc hz hw) rd wr sp).mono fun _ r => ⟨gives_ofX e h h0 i hq r.1, r.2⟩
end decgo

/-! `AtX`, `HoldsX`, `able`, `inside` and `slack` can all be true, with the memory of `proofs/Zstd/Exe/Test.lean`: one sequence, with one literal and a match of 5 bytes. -/
section
open decgo
def exWhereX : WhereX := ⟨0x3000, 0x4000, 0x5000, 0x6000, 0x7000⟩
def exSeqsX : Slice seqVals := ⟨#[{ ll := 1, ml := 5, mo := 3 }], by simp⟩
def exByte (n : UInt8) (k : Nat) (h : k < 100) : Slice UInt8 := ⟨#[n] ++ Array.replicate k 0, by simp; omega⟩
example (v : Asm.Arch) (z : Slack) : AtX v z 0x1000 Exe.sampleMem exWhereX exSeqsX (exByte 7 0 (by decide)) (exByte 9 0 (by decide)) 1 1024 39 where
  arg := by decide +kernel
  ptrs := by decide +kernel
  nums := by decide +kernel
  places := by cases v <;> cases z <;> exact Fse.places_of (by decide +kernel)
example : HoldsX exWhereX Exe.sampleMem exSeqsX (exByte 8 6 (by decide)) (exByte 7 0 (by decide)) (exByte 9 0 (by decide)) where
  seqs := by decide +kernel
  out := by decide +kernel
  his := by decide +kernel
  lit := by decide +kernel
example : able exSeqsX (exByte 9 0 (by decide)) := ⟨fun q h => by obtain rfl := List.mem_singleton.mp h; decide, by decide⟩
example : inside exSeqsX 1 (exByte 8 6 (by decide)) := by unfold inside; decide +kernel
example : slack exSeqsX 1 39 := by unfold slack; decide +kernel
end
