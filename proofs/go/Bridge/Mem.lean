import Zstd.Call
import Bridge.HuffSpec
/-! Memory as Go's values: lists of numbers. -/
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

/-- What a function may only read is as it was, if it changes at most the regions `l`, and these are parts of `wr`. -/
theorem keep_of {rd wr l : List Region} {m m' : Mem} (p : Places rd wr) (same : ∀ a, ¬ InRegions l a 1 → m' a = m a) (sub : ∀ r' ∈ l, ∃ r ∈ wr, ∀ a, r'.Contains a 1 → r.Contains a 1) :
    ∀ r ∈ rd, ∀ a, r.Contains a 1 → m' a = m a := by
  intro r hr a ha
  refine same a ?_
  rintro ⟨r', hr', c⟩
  obtain ⟨w, hw, s⟩ := sub r' hr'
  exact p.apart.2 w hw r hr a (s a c) ha

/-- `n` bytes from `a`, as numbers. -/
def bn (m : Mem) (a : Addr) (n : Nat) : List Nat := (List.range n).map fun i => (m (a + BitVec.ofNat 64 i)).toNat
theorem bn_len {m a n} : (bn m a n).length = n := by simp [bn]
theorem bn_get {m a n i} (h : i < n) : (bn m a n).getD i 0 = (m (a + BitVec.ofNat 64 i)).toNat := by simp [bn, List.getD_eq_getElem?_getD, h]
theorem bn_same {m m' : Mem} {a n} (h : ∀ i, i < n → m' (a + BitVec.ofNat 64 i) = m (a + BitVec.ofNat 64 i)) : bn m' a n = bn m a n :=
  List.map_congr_left fun i hi => by rw [h i (List.mem_range.1 hi)]
theorem stream_bn (m : Mem) (n : Nat) : ∀ a, Huff.stream (bn m a n) = (m.read a n).toNat := by
  induction n with
  | zero => intro a; simp [bn, Huff.stream, Mem.read]
  | succ n ih =>
    intro a
    have e : (m.read (a + 1) n).toNat = le (flat m) (a.toNat + 1) n := read_le _ _ _ _ _ fun j _ => by
      simp only [flat, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]; rfl
    rw [flat_read, le_succ, flat_at, ← e, ← ih]
    have h : (List.range n).map ((fun i => (m (a + BitVec.ofNat 64 i)).toNat) ∘ Nat.succ) = bn m (a + 1) n := List.map_congr_left fun i _ => by
      show (m (a + BitVec.ofNat 64 (i + 1))).toNat = _
      rw [Nat.add_comm, BitVec.ofNat_add, ← BitVec.add_assoc]; rfl
    rw [← h]
    simp only [bn, List.range_succ_eq_map, List.map_cons, List.map_map, Huff.stream, BitVec.ofNat_eq_ofNat, BitVec.add_zero]

end Zstd
