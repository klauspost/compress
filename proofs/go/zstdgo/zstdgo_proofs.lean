/-
Proofs of the contracts of package zstdgo.

go2lean made this file. `go2lean gen` adds a proof for each new
function; it does not change the proofs that are here.
-/
import zstdgo.zstdgo_gen
import Bridge.Num

open Go2Lean Std.WP
set_option experimental.vcgen true

namespace zstdgo

/-! Conversions that go2lean has no lemma for. -/
@[go_simp] theorem conv_uint8_uint64 (x : UInt8) : (conv x : UInt64).toNat = x.toNat := by
  have := x.toNat_lt; simp [conv, GoInteger.toGoInt, GoInteger.ofGoInt, UInt64.ofInt]; omega
@[go_simp] theorem conv_uint8_uint16 (x : UInt8) : (conv x : UInt16).toNat = x.toNat := by
  have := x.toNat_lt; simp [conv, GoInteger.toGoInt, GoInteger.ofGoInt, UInt16.ofInt]; omega
@[go_simp] theorem conv_uint32_uint16 (x : UInt32) : (conv x : UInt16).toNat = x.toNat % 65536 := by
  have := x.toNat_lt; simp [conv, GoInteger.toGoInt, GoInteger.ofGoInt, UInt16.ofInt]; omega
@[go_simp] theorem conv_uint32_int32 (x : UInt32) : (conv x : Int32).toInt = (x.toNat : Int).bmod (2 ^ 32) := by
  simp [conv, GoInteger.toGoInt, GoInteger.ofGoInt]
@[go_simp] theorem conv_int32_int16 (x : Int32) : (conv x : Int16).toInt = x.toInt.bmod (2 ^ 16) := by
  simp [conv, GoInteger.toGoInt, GoInteger.ofGoInt]

/-- One more byte above the others. -/
theorem or_byte {x : UInt32} {a : UInt8} {k : Nat} (hk : k ≤ 24) (hx : x.toNat < 2 ^ k) : (x ||| (conv a : UInt32) <<< UInt32.ofNat k).toNat = x.toNat + 2 ^ k * a.toNat := by
  have ha := a.toNat_lt
  have hp : (2 : Nat) ^ k ≤ 2 ^ 24 := Nat.pow_le_pow_right (by omega) hk
  have : 2 ^ k * a.toNat < 2 ^ 32 := by
    have := Nat.mul_le_mul hp (Nat.le_of_lt_succ (n := 255) ha); omega
  rw [UInt32.toNat_or, UInt32.toNat_shiftLeft, Bridge.conv8_32, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (a := k) (by omega), Nat.mod_eq_of_lt (a := k) (by omega),
    Nat.shiftLeft_eq, Nat.mul_comm a.toNat, Nat.mod_eq_of_lt this, Nat.or_comm, Nat.mul_comm, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt hx, Nat.add_comm]
/-- Four bytes, as Go puts them together. -/
theorem word_bytes {b : byteReader} {c d : Slice UInt8} (h0 : 0 ≤ b.off.toInt) (h4 : 4 ≤ (b.b.data.size : Int) - b.off.toInt) (hb : (b.b.data.size : Int) < 2 ^ 63)
    (hc : (c.data.size : Int) = Int64.toInt b.b.len - b.off.toInt ∧ ∀ k : Nat, k < c.data.size → c.data[k]! = b.b.data[b.off.toInt.toNat + k]!)
    (hd : (d.data.size : Int) = Int64.toInt 4 - Int64.toInt 0 ∧ ∀ k : Nat, k < d.data.size → d.data[k]! = c.data[(Int64.toInt 0).toNat + k]!) :
    word b.b b.off ((conv d.data[(Int64.toInt 0).toNat]! : UInt32) ||| (conv d.data[(Int64.toInt 1).toNat]! : UInt32) <<< 8 ||| (conv d.data[(Int64.toInt 2).toNat]! : UInt32) <<< 16 |||
      (conv d.data[(Int64.toInt 3).toNat]! : UInt32) <<< 24) := by
  have ec : (c.data.size : Int) = b.b.data.size - b.off.toInt := by rw [hc.1, Slice.toInt_len]
  have ed : d.data.size = 4 := by have := hd.1; simp at this; omega
  have g (i : Nat) (hi : i < 4) : d.data[i]!.toNat = Zstd.Huff.stream (b.b.data.toList.map (·.toNat)) / 2 ^ (8 * b.off.toInt.toNat) / 2 ^ (8 * i) % 256 := by
    have e := hd.2 i (by omega)
    rw [show (Int64.toInt 0).toNat = 0 from rfl, Nat.zero_add, hc.2 i (by omega)] at e
    rw [e, ← Bridge.nb_get (by omega), ← Zstd.Huff.stream_byte Bridge.nb_lt, Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.mul_add]
  unfold word
  rw [show (Int64.toInt 0).toNat = 0 from rfl, show (Int64.toInt 1).toNat = 1 from rfl, show (Int64.toInt 2).toNat = 2 from rfl, show (Int64.toInt 3).toNat = 3 from rfl]
  have g0 := g 0 (by omega); have g1 := g 1 (by omega); have g2 := g 2 (by omega); have g3 := g 3 (by omega)
  generalize Zstd.Huff.stream (b.b.data.toList.map (·.toNat)) / 2 ^ (8 * b.off.toInt.toNat) = X at *
  generalize d.data[0]! = d0 at *; generalize d.data[1]! = d1 at *; generalize d.data[2]! = d2 at *; generalize d.data[3]! = d3 at *
  have l0 := d0.toNat_lt; have l1 := d1.toNat_lt; have l2 := d2.toNat_lt
  have e0 : (conv d0 : UInt32).toNat = d0.toNat := Bridge.conv8_32 d0
  have e1 := or_byte (x := (conv d0 : UInt32)) (a := d1) (k := 8) (by omega) (by omega)
  have e2 := or_byte (x := (conv d0 : UInt32) ||| (conv d1 : UInt32) <<< 8) (a := d2) (k := 16) (by omega) (by rw [show (8 : UInt32) = UInt32.ofNat 8 from rfl, e1]; omega)
  have e3 := or_byte (x := (conv d0 : UInt32) ||| (conv d1 : UInt32) <<< 8 ||| (conv d2 : UInt32) <<< 16) (a := d3) (k := 24) (by omega)
    (by rw [show (16 : UInt32) = UInt32.ofNat 16 from rfl, e2, show (8 : UInt32) = UInt32.ofNat 8 from rfl, e1]; omega)
  rw [show (24 : UInt32) = UInt32.ofNat 24 from rfl, e3, show (16 : UInt32) = UInt32.ofNat 16 from rfl, e2, show (8 : UInt32) = UInt32.ofNat 8 from rfl, e1, e0]
  omega

theorem byteReader.advance.correct : byteReader.advance.spec := by
  intro b n
  vcgen [byteReader.advance]
  all_goals try unfold moved
  all_goals try go_auto
  all_goals (rename_i h; cases h; rfl)
go_spec byteReader.advance.correct

theorem byteReader.remain.correct : byteReader.remain.spec := by
  intro b
  go_verify [byteReader.remain]
go_spec byteReader.remain.correct

theorem byteReader.Uint32.correct : byteReader.Uint32.spec := by
  intro b
  vcgen [byteReader.Uint32]
  all_goals try go_auto
  all_goals
    exact word_bytes (‹_ ∧ _ ≤ _› : 0 ≤ b.off.toInt ∧ b.off.toInt ≤ (b.b.data.size : Int)).1 ‹4 ≤ (b.b.data.size : Int) - b.off.toInt› (Int.ofNat_lt.2 b.b.size_lt) (by assumption) (by assumption)
go_spec byteReader.Uint32.correct

theorem byteReader.Uint32NC.correct : byteReader.Uint32NC.spec := by
  intro b
  vcgen [byteReader.Uint32NC]
  all_goals try go_auto
  all_goals
    obtain ⟨⟨h1, h2⟩, h3⟩ := ‹(0 ≤ b.off.toInt ∧ b.off.toInt ≤ (b.b.data.size : Int)) ∧ 4 ≤ (b.b.data.size : Int) - b.off.toInt›
    exact word_bytes h1 h3 (Int.ofNat_lt.2 b.b.size_lt) (by assumption) (by assumption)
go_spec byteReader.Uint32NC.correct

end zstdgo
