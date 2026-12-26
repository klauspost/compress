import Bridge.Num
import Bridge.HuffLoop
/-! Four bytes that Go loads one by one. -/
open Go2Lean
namespace Bridge
/-- One more byte above the others. -/
theorem or_byte {x : UInt32} {a : UInt8} {k : Nat} (hk : k ≤ 24) (hx : x.toNat < 2 ^ k) : (x ||| (conv a : UInt32) <<< UInt32.ofNat k).toNat = x.toNat + 2 ^ k * a.toNat := by
  have ha := a.toNat_lt
  have hp : (2 : Nat) ^ k ≤ 2 ^ 24 := Nat.pow_le_pow_right (by omega) hk
  have : 2 ^ k * a.toNat < 2 ^ 32 := by
    have := Nat.mul_le_mul hp (Nat.le_of_lt_succ (n := 255) ha); omega
  rw [UInt32.toNat_or, UInt32.toNat_shiftLeft, conv8_32, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (a := k) (by omega), Nat.mod_eq_of_lt (a := k) (by omega),
    Nat.shiftLeft_eq, Nat.mul_comm a.toNat, Nat.mod_eq_of_lt this, Nat.or_comm, Nat.mul_comm, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt hx, Nat.add_comm]
/-- Four bytes, as Go puts them together. -/
theorem word_bytes {s c d : Slice UInt8} {o : Nat} (h4 : o + 4 ≤ s.data.size) (sc : c.data.size + o = s.data.size) (hc : ∀ k : Nat, k < c.data.size → c.data[k]! = s.data[o + k]!)
    (hd : (d.data.size : Int) = Int64.toInt 4 - Int64.toInt 0 ∧ ∀ k : Nat, k < d.data.size → d.data[k]! = c.data[(Int64.toInt 0).toNat + k]!) :
    ((conv d.data[(Int64.toInt 0).toNat]! : UInt32) ||| (conv d.data[(Int64.toInt 1).toNat]! : UInt32) <<< 8 ||| (conv d.data[(Int64.toInt 2).toNat]! : UInt32) <<< 16 |||
      (conv d.data[(Int64.toInt 3).toNat]! : UInt32) <<< 24).toNat = Zstd.Huff.stream (nb s) / 2 ^ (8 * o) % 2 ^ 32 := by
  have ed : d.data.size = 4 := by have := hd.1; simp at this; omega
  have g (i : Nat) (hi : i < 4) : d.data[i]!.toNat = Zstd.Huff.stream (nb s) / 2 ^ (8 * o) / 2 ^ (8 * i) % 256 := by
    have e := hd.2 i (by omega)
    rw [show (Int64.toInt 0).toNat = 0 from rfl, Nat.zero_add, hc i (by omega)] at e
    rw [e, ← nb_get (by omega), ← Zstd.Huff.stream_byte nb_lt, Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.mul_add]
  rw [show (Int64.toInt 0).toNat = 0 from rfl, show (Int64.toInt 1).toNat = 1 from rfl, show (Int64.toInt 2).toNat = 2 from rfl, show (Int64.toInt 3).toNat = 3 from rfl]
  have g0 := g 0 (by omega); have g1 := g 1 (by omega); have g2 := g 2 (by omega); have g3 := g 3 (by omega)
  generalize Zstd.Huff.stream (nb s) / 2 ^ (8 * o) = X at *
  generalize d.data[0]! = d0 at *; generalize d.data[1]! = d1 at *; generalize d.data[2]! = d2 at *; generalize d.data[3]! = d3 at *
  have l0 := d0.toNat_lt; have l1 := d1.toNat_lt; have l2 := d2.toNat_lt
  have e0 : (conv d0 : UInt32).toNat = d0.toNat := Bridge.conv8_32 d0
  have e1 := or_byte (x := (conv d0 : UInt32)) (a := d1) (k := 8) (by omega) (by omega)
  have e2 := or_byte (x := (conv d0 : UInt32) ||| (conv d1 : UInt32) <<< 8) (a := d2) (k := 16) (by omega) (by rw [show (8 : UInt32) = UInt32.ofNat 8 from rfl, e1]; omega)
  have e3 := or_byte (x := (conv d0 : UInt32) ||| (conv d1 : UInt32) <<< 8 ||| (conv d2 : UInt32) <<< 16) (a := d3) (k := 24) (by omega)
    (by rw [show (16 : UInt32) = UInt32.ofNat 16 from rfl, e2, show (8 : UInt32) = UInt32.ofNat 8 from rfl, e1]; omega)
  rw [show (24 : UInt32) = UInt32.ofNat 24 from rfl, e3, show (16 : UInt32) = UInt32.ofNat 16 from rfl, e2, show (8 : UInt32) = UInt32.ofNat 8 from rfl, e1, e0]
  omega
end Bridge
