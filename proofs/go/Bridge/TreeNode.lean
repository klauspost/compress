import Bridge.Num
import Bridge.NumInt
/-! A node of huff0's tree is one number of 64 bits: the count, the parent, the symbol and the length of the code, from the lowest bits up. -/
open Go2Lean
namespace Zstd.Written
def nCount (e : UInt64) : Nat := e.toNat % 2 ^ 32
def nParent (e : UInt64) : Nat := e.toNat / 2 ^ 32 % 2 ^ 16
def nSym (e : UInt64) : Nat := e.toNat / 2 ^ 48 % 2 ^ 8
def nBits (e : UInt64) : Nat := e.toNat / 2 ^ 56
/-- `v` is `e` with other values in the field of `w` bits from bit `s` on: `m` has the bits that stay. -/
theorem put_field {e v m : UInt64} {x s w : Nat} (hx : x < 2 ^ w) (hw : s + w ≤ 64) (hm : ∀ i, i < 64 → m.toNat.testBit i = !(decide (s ≤ i) && decide (i < s + w))) (hv : v.toNat = (e.toNat &&& m.toNat) ||| (x <<< s)) :
    v.toNat / 2 ^ s % 2 ^ w = x ∧ ∀ s' w', (s' + w' ≤ s ∨ s + w ≤ s') → s' + w' ≤ 64 → v.toNat / 2 ^ s' % 2 ^ w' = e.toNat / 2 ^ s' % 2 ^ w' := by
  constructor
  · refine Nat.eq_of_testBit_eq fun i => ?_
    rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, hv, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft]
    by_cases l : i < w
    · rw [hm _ (by omega)]; simp [l, show s ≤ i + s by omega, show i + s < s + w by omega]
    · rw [Nat.testBit_lt_two_pow (x := x) (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))]; simp [l]; exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))
  · intro s' w' h h'
    refine Nat.eq_of_testBit_eq fun i => ?_
    rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, hv, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft]
    by_cases l : i < w'
    · rw [hm _ (by omega)]
      rcases h with h | h
      · simp [show ¬ s ≤ i + s' by omega]
      · have : x.testBit (i + s' - s) = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))
        simp [this, show ¬ i + s' < s + w by omega]
    · simp [l]
theorem mask_count : ∀ i, i < 64 → (0xffffffff00000000 : UInt64).toNat.testBit i = !(decide (0 ≤ i) && decide (i < 0 + 32)) := by decide
theorem mask_parent : ∀ i, i < 64 → (0xffff0000ffffffff : UInt64).toNat.testBit i = !(decide (32 ≤ i) && decide (i < 32 + 16)) := by decide
theorem mask_bits : ∀ i, i < 64 → (0x00ffffffffffffff : UInt64).toNat.testBit i = !(decide (56 ≤ i) && decide (i < 56 + 8)) := by decide
theorem bits_mod (e : UInt64) : e.toNat / 2 ^ 56 % 2 ^ 8 = nBits e := Nat.mod_eq_of_lt (by have := e.toNat_lt; omega)
theorem set_count (e : UInt64) (c : UInt32) : let v := (e &&& 0xffffffff00000000) ||| (conv c : UInt64); nCount v = c.toNat ∧ nParent v = nParent e ∧ nSym v = nSym e ∧ nBits v = nBits e := by
  intro v
  have h := put_field (e := e) (v := v) (x := c.toNat) (s := 0) (w := 32) c.toNat_lt (by decide) mask_count (by rw [UInt64.toNat_or, UInt64.toNat_and, Bridge.conv32_64]; rfl)
  exact ⟨by simpa [nCount] using h.1, h.2 32 16 (by decide) (by decide), h.2 48 8 (by decide) (by decide), by rw [← bits_mod, ← bits_mod]; exact h.2 56 8 (by decide) (by decide)⟩
theorem shl64 (x : UInt64) (n : Nat) (h : n < 64) (hx : x.toNat < 2 ^ (64 - n)) : (x <<< UInt64.ofNat n).toNat = x.toNat <<< n := by
  rw [Bridge.shl x n h, Nat.shiftLeft_eq, Nat.mod_eq_of_lt]
  have := (Nat.mul_lt_mul_right (Nat.two_pow_pos n)).2 hx
  rwa [← Nat.pow_add, show 64 - n + n = 64 by omega] at this
theorem conv16_64 (x : UInt16) : (conv x : UInt64).toNat = x.toNat := by
  have := x.toNat_lt; simp [conv, GoInteger.toGoInt, GoInteger.ofGoInt, UInt64.ofInt]; omega
theorem set_parent (e : UInt64) (p : UInt16) : let v : UInt64 := (e &&& (0xffff0000ffffffff : UInt64)) ||| ((conv p : UInt64) <<< (32 : UInt64)); nCount v = nCount e ∧ nParent v = p.toNat ∧ nSym v = nSym e ∧ nBits v = nBits e := by
  intro v
  have a := conv16_64 p; have b := p.toNat_lt
  have h := put_field (e := e) (v := v) (x := p.toNat) (s := 32) (w := 16) b (by decide) mask_parent (by
    rw [UInt64.toNat_or, UInt64.toNat_and, show (32 : UInt64) = UInt64.ofNat 32 from rfl, shl64 _ _ (by decide) (by omega), a])
  exact ⟨by simpa [nCount] using h.2 0 32 (by decide) (by decide), h.1, h.2 48 8 (by decide) (by decide), by rw [← bits_mod, ← bits_mod]; exact h.2 56 8 (by decide) (by decide)⟩
theorem set_bits (e : UInt64) (n : UInt8) : let v : UInt64 := (e &&& (0x00ffffffffffffff : UInt64)) ||| ((conv n : UInt64) <<< (56 : UInt64)); nCount v = nCount e ∧ nParent v = nParent e ∧ nSym v = nSym e ∧ nBits v = n.toNat := by
  intro v
  have a := Bridge.conv8_64 n; have b := n.toNat_lt
  have h := put_field (e := e) (v := v) (x := n.toNat) (s := 56) (w := 8) b (by decide) mask_bits (by
    rw [UInt64.toNat_or, UInt64.toNat_and, show (56 : UInt64) = UInt64.ofNat 56 from rfl, shl64 _ _ (by decide) (by omega), a])
  exact ⟨by simpa [nCount] using h.2 0 32 (by decide) (by decide), h.2 32 16 (by decide) (by decide), h.2 48 8 (by decide) (by decide), by rw [← bits_mod]; exact h.1⟩
theorem made_node (c : UInt32) (s : UInt8) : let v : UInt64 := (conv c : UInt64) ||| ((conv s : UInt64) <<< (48 : UInt64)); nCount v = c.toNat ∧ nSym v = s.toNat := by
  intro v
  have a := Bridge.conv8_64 s; have b := s.toNat_lt; have c1 := Bridge.conv32_64 c; have c2 := c.toNat_lt
  have e : v.toNat = c.toNat + s.toNat * 2 ^ 48 := by
    rw [UInt64.toNat_or, show (48 : UInt64) = UInt64.ofNat 48 from rfl, shl64 _ _ (by decide) (by omega), a, c1, Nat.or_comm, Nat.shiftLeft_eq, Nat.mul_comm,
      ← Nat.two_pow_add_eq_or_of_lt (by omega : c.toNat < 2 ^ 48)]; omega
  constructor
  · unfold nCount; rw [e]; omega
  · unfold nSym; rw [e]; omega
theorem get_count (e : UInt64) : (conv e : UInt32).toNat = nCount e := by
  simp [conv, GoInteger.toGoInt, GoInteger.ofGoInt, UInt32.ofInt, nCount]; omega
theorem get_parent (e : UInt64) : (conv (e >>> 32) : UInt16).toNat = nParent e := by
  rw [Bridge.conv64_16, show (32 : UInt64) = UInt64.ofNat 32 from rfl, Bridge.shr _ _ (by decide)]; rfl
theorem get_sym (e : UInt64) : (conv (e >>> 48) : UInt8).toNat = nSym e := by
  have h := Bridge.shr e 48 (by decide)
  simp only [conv, GoInteger.toGoInt, GoInteger.ofGoInt, UInt8.ofInt]
  rw [show (48 : UInt64) = UInt64.ofNat 48 from rfl, h]; simp [nSym]; omega
theorem get_bits (e : UInt64) : (conv (e >>> 56) : UInt8).toNat = nBits e := by
  have h := Bridge.shr e 56 (by decide); have := e.toNat_lt
  simp only [conv, GoInteger.toGoInt, GoInteger.ofGoInt, UInt8.ofInt]
  rw [show (56 : UInt64) = UInt64.ofNat 56 from rfl, h]; simp [nBits]; omega
/-! The fields of the nodes in an array, and the counts of a histogram. -/
abbrev cs (a : Slice UInt64) (x : Nat) : Nat := nCount (a.data[x]!)
abbrev pa (a : Slice UInt64) (x : Nat) : Nat := nParent (a.data[x]!)
abbrev sy (a : Slice UInt64) (x : Nat) : Nat := nSym (a.data[x]!)
abbrev bs (a : Slice UInt64) (x : Nat) : Nat := nBits (a.data[x]!)
abbrev hist (c : Slice UInt32) (x : Nat) : Nat := (c.data[x]!).toNat
end Zstd.Written
