import Zstd.Fse.Core
import Bridge.Spec
/-! From the contract of `Fse/Contract.lean`, about memory, to that of `Spec/Go.lean`, about Go's values. -/
namespace Zstd
open Zstd.Asm
open VG (Mem Addr Region InRegions)

/-- `n` numbers of `w` bytes each from `a`. -/
def nums (w : Nat) (m : Mem) (a : Addr) (n : Nat) : List Nat := (List.range n).map fun i => (m.read (a + BitVec.ofNat 64 (w * i)) w).toNat
theorem nums_length {w m a n} : (nums w m a n).length = n := by simp [nums]
theorem nums_getD {w m a n i} (h : i < n) : (nums w m a n).getD i 0 = (m.read (a + BitVec.ofNat 64 (w * i)) w).toNat := by
  simp [nums, List.getD_eq_getElem?_getD, h]
theorem nums_out {w m a n i} (h : n ≤ i) : (nums w m a n).getD i 0 = 0 := by simp [nums, List.getD_eq_getElem?_getD, h]
/-- `n` numbers of 16 bits with a sign. -/
def ints (m : Mem) (a : Addr) (n : Nat) : List Int := (List.range n).map fun i => (m.readW (a + BitVec.ofNat 64 (2 * i)) 16).toInt

theorem apart_of {a b : Addr} {n m : Nat} (ha : a.toNat + n < 2 ^ 48) (hb : b.toNat + m < 2 ^ 48) (h : a.toNat + n ≤ b.toNat ∨ b.toNat + m ≤ a.toNat) :
    Region.Disjoint ⟨a, n⟩ ⟨b, m⟩ := by intro x; simp only [Region.Contains]; bv_omega
theorem read_same {m m' : Mem} {a : Addr} {w : Nat} (h : ∀ i, i < w → m' (a + BitVec.ofNat 64 i) = m (a + BitVec.ofNat 64 i)) : (m'.read a w).toNat = (m.read a w).toNat := by
  have e : ∀ m'' : Mem, (∀ i, i < w → m'' (a + BitVec.ofNat 64 i) = m (a + BitVec.ofNat 64 i)) → (m''.read a w).toNat = le (flat m) a.toNat w := by
    intro m'' h
    refine read_le _ _ _ _ _ fun j hj => ?_
    rw [h j hj]; simp only [flat, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [e m' h, e m fun _ _ => rfl]

namespace Fse
/-- Where the arguments of `buildDtable_asm(s, ctx)` at `P` are, that `ctx` points to the fields of `s`, and that memory is as Go lays it out. A `fseDecoder` has
5128 bytes, and a `buildDtableAsmContext` 48. `ext` has `n` entries. -/
structure At (P : Addr) (m : Mem) (s ctx ext : Addr) (n : Nat) : Prop where
  args : m.readW P 64 = s ∧ m.readW (P + 8) 64 = ctx
  ptrs : m.readW ctx 64 = s + 4100 ∧ m.readW (ctx + 8) 64 = s + 4612 ∧ m.readW (ctx + 16) 64 = s ∧ m.readW (ctx + 24) 64 = ext
  low : s.toNat + 5128 < 2 ^ 48 ∧ ctx.toNat + 48 < 2 ^ 48 ∧ ext.toNat + 8 * n < 2 ^ 48 ∧ P.toNat + 24 < 2 ^ 48
  /-- Four objects of Go's: the decoder, the context, `ext`, and the arguments with the result. -/
  apart : [⟨s, 5128⟩, ⟨ctx, 48⟩, ⟨ext, 8 * n⟩, ⟨P, 24⟩].Pairwise Region.Disjoint

/-- The fields of `s` in memory. -/
def vars (m : Mem) (s : Addr) : Vars :=
  ⟨nums 8 m s 512, (m.readW (s + 4096) 16).toNat, (m (s + 4098)).toNat, (m (s + 4099)).toNat, nums 2 m (s + 4100) 256, ints m (s + 4612) 256, (m (s + 5124)).toNat⟩
theorem vars_dt {m : Mem} {s : Addr} : (vars m s).dt = nums 8 m s 512 := by rw [vars]
/-- The pointers that `fillDtable` sets. -/
def given (m : Mem) (s ctx ext : Addr) : Given := ⟨s, ctx, s + 4100, s + 4612, s, ext, (vars m s).log, (vars m s).probs⟩

variable {P s ctx ext : Addr} {m m' : Mem} {n : Nat}
theorem Vars.Ok.sizes {e : List Nat} (ok : (vars m s).Ok e) : (vars m s).probs.length = (vars m s).symbolLen ∧ (vars m s).symbolLen ≤ 256 ∧ 2 ^ (vars m s).log ≤ 512 ∧
    0 < (vars m s).symbolLen := by
  have h := ok.norm; have v := ok.valid.size
  have l : (vars m s).norm.length = 256 := by simp [vars, ints]
  refine ⟨by rw [Vars.probs, List.length_take]; omega, by omega, by omega, Nat.pos_of_ne_zero fun z => ?_⟩
  have := ok.valid.sum
  rw [Vars.probs, z, List.take_zero, List.map_nil, List.sum_nil] at this; omega

theorem Vars.Ok.pre (e : At P m s ctx ext n) (ok : (vars m s).Ok (nums 8 m ext n)) : Pre (given m s ctx ext) P m := by
  obtain ⟨z1, z2, z3, z0⟩ := ok.sizes
  have z4 := ok.ext; rw [nums_length] at z4
  obtain ⟨l1, l2, l3, l4⟩ := e.low
  have e1 : (s + 4096).toNat = s.toNat + 4096 := by bv_omega
  have e2 : (s + 4100).toNat = s.toNat + 4100 := by bv_omega
  have e3 : (s + 4612).toNat = s.toNat + 4612 := by bv_omega
  have e4 : (P + 16).toNat = P.toNat + 16 := by bv_omega
  refine ⟨ok.valid, by show (vars m s).probs.length ≤ 256; omega, e.args, e.ptrs, z1.symm, rfl, fun k hk => ?_, by show s.toNat < _; omega, ?_⟩
  · have hk : k < (vars m s).probs.length := hk
    have : k < 256 := by omega
    show _ = (vars m s).probs.getD k 0
    rw [Vars.probs, List.getD_eq_getElem?_getD, List.getElem?_take]
    have q : k < (vars m s).symbolLen := by omega
    rw [ite_eq_left q]; simp [vars, ints, this, given]
  · have ap := e.apart
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, false_implies, implies_true] at ap
    obtain ⟨⟨a1, a2, a3⟩, ⟨a4, a5⟩, a6⟩ := ap
    have a1 := (disj a1).ne; have a2 := (disj a2).ne; have a3 := (disj a3).ne; have a4 := (disj a4).ne; have a5 := (disj a5).ne; have a6 := (disj a6).ne
    generalize hc : (vars m s).probs.length = c at *
    generalize ht : 2 ^ (vars m s).log = t at *
    refine ⟨?_, ?_, ?_⟩
    · simp only [given, Given.rd, Given.wr, hc, ht, List.cons_append, List.nil_append, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      omega
    · simp only [given, Given.wr, hc, ht, List.pairwise_cons, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, List.Pairwise.nil]
      refine ⟨⟨?_, ?_⟩, ?_⟩ <;> apply apart_of <;> omega
    · simp only [given, Given.rd, Given.wr, hc, ht, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩ <;> apply apart_of <;> omega

theorem built (e : At P m s ctx ext n) (ok : (vars m s).Ok (nums 8 m ext n)) (d : Post (given m s ctx ext) P m m') :
    (vars m s).Built (vars m' s) (nums 8 m ext n) (nums 8 m' ext n) (m'.readW (P + 16) 64).toInt := by
  obtain ⟨z1, z2, z3, z0⟩ := ok.sizes
  have z4 := ok.ext; rw [nums_length] at z4
  obtain ⟨l1, l2, l3, l4⟩ := e.low
  have e2 : (s + 4100).toNat = s.toNat + 4100 := by bv_omega
  have e4 : (P + 16).toNat = P.toNat + 16 := by bv_omega
  have ap := e.apart
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, false_implies, implies_true] at ap
  obtain ⟨⟨a1, a2, a3⟩, ⟨a4, a5⟩, a6⟩ := ap
  have a2 := (disj a2).ne; have a3 := (disj a3).ne; have a6 := (disj a6).ne
  -- A byte that is in none of the three parts that it writes.
  have same : ∀ a : Addr, ¬ (s.toNat ≤ a.toNat ∧ a.toNat < s.toNat + 8 * 2 ^ (vars m s).log) → ¬ (s.toNat + 4100 ≤ a.toNat ∧ a.toNat < s.toNat + 4612) →
      ¬ (P.toNat + 16 ≤ a.toNat ∧ a.toNat < P.toNat + 24) → m' a = m a := by
    intro a h1 h2 h3
    refine d.same a ?_
    rintro ⟨r, hr, h⟩
    simp only [given, Given.wr, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> simp only [Region.Contains] at h
    · exact h2 (by bv_omega)
    · exact h1 (by bv_omega)
    · exact h3 (by bv_omega)
  have sameN : ∀ (w : Nat) (a : Addr) (k : Nat), (∀ i, i < w * k → m' (a + BitVec.ofNat 64 i) = m (a + BitVec.ofNat 64 i)) → nums w m' a k = nums w m a k := by
    intro w a k h
    refine List.map_congr_left fun i hi => read_same fun j hj => ?_
    have hi := List.mem_range.1 hi
    have q : w * i + j < w * k := by have : w * (i + 1) ≤ w * k := Nat.mul_le_mul_left _ hi; rw [Nat.mul_add] at this; omega
    have := h (w * i + j) q
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this
  have field : ∀ k, 4612 ≤ k ∧ k < 5128 ∨ 4096 ≤ k ∧ k < 4100 → m' (s + BitVec.ofNat 64 k) = m (s + BitVec.ofNat 64 k) := by
    intro k hk
    have : (s + BitVec.ofNat 64 k).toNat = s.toNat + k := by bv_omega
    apply same <;> rw [this] <;> omega
  have r8 : ∀ (m : Mem) (a : Addr), (m.read a 8).toNat = (m.readW a 64).toNat := by intro m a; simp only [Mem.readW, BitVec.setWidth_eq]
  have r2 : ∀ a : Addr, (∀ i, i < 2 → m' (a + BitVec.ofNat 64 i) = m (a + BitVec.ofNat 64 i)) → m'.readW a 16 = m.readW a 16 := by
    intro a h; have := read_same h; refine BitVec.eq_of_toNat_eq ?_; simpa only [Mem.readW, BitVec.setWidth_eq] using this
  refine ⟨by rw [d.ret]; decide, by simp only [vars, nums_length], fun u hu => ?_, fun u hu => ?_, by simp only [vars, nums_length], ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · have hs : (cell (vars m s).log (vars m s).probs u).sym < (vars m s).probs.length := (ok.valid.symbol_ok hu).1
    have t := d.table u hu
    simp only [vars_dt]
    rw [nums_getD (by omega), nums_getD (by omega), r8, r8]
    exact congrArg BitVec.toNat t |>.trans (by simp only [cellWord, Given.word, given, BitVec.ofNat_toNat, BitVec.setWidth_eq])
  · simp only [vars_dt]
    by_cases q : u < 512
    · rw [nums_getD q, nums_getD q]
      refine read_same fun j hj => ?_
      have : (s + BitVec.ofNat 64 (8 * u) + BitVec.ofNat 64 j).toNat = s.toNat + 8 * u + j := by bv_omega
      apply same <;> rw [this] <;> omega
    · rw [nums_out (by omega), nums_out (by omega)]
  · simp only [vars]; rw [r2]; intro i hi
    have := field (4096 + i) (by omega); rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this
  · have := field 4098 (by omega); simp only [vars]; exact congrArg BitVec.toNat this
  · have := field 4099 (by omega); simp only [vars]; exact congrArg BitVec.toNat this
  · show ints m' (s + 4612) 256 = ints m (s + 4612) 256
    refine List.map_congr_left fun i hi => ?_
    have hi := List.mem_range.1 hi
    rw [r2]; intro j hj
    have := field (4612 + 2 * i + j) (by omega); rwa [BitVec.ofNat_add, BitVec.ofNat_add, ← BitVec.add_assoc, ← BitVec.add_assoc] at this
  · have := field 5124 (by omega); simp only [vars]; exact congrArg BitVec.toNat this
  · refine sameN 8 ext n fun i hi => ?_
    have : (ext + BitVec.ofNat 64 i).toNat = ext.toNat + i := by bv_omega
    apply same <;> rw [this] <;> omega
end Fse
end Zstd
