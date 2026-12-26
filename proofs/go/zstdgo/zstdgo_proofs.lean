/-
Proofs of the contracts of package zstdgo.

go2lean made this file. `go2lean gen` adds a proof for each new
function; it does not change the proofs that are here.
-/
import zstdgo.zstdgo_gen
import Bridge.Load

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

/-- Four bytes, as Go puts them together. -/
theorem word_bytes {b : byteReader} {c d : Slice UInt8} (h0 : 0 ≤ b.off.toInt) (h4 : 4 ≤ (b.b.data.size : Int) - b.off.toInt) (hb : (b.b.data.size : Int) < 2 ^ 63)
    (hc : (c.data.size : Int) = Int64.toInt b.b.len - b.off.toInt ∧ ∀ k : Nat, k < c.data.size → c.data[k]! = b.b.data[b.off.toInt.toNat + k]!)
    (hd : (d.data.size : Int) = Int64.toInt 4 - Int64.toInt 0 ∧ ∀ k : Nat, k < d.data.size → d.data[k]! = c.data[(Int64.toInt 0).toNat + k]!) :
    word b.b b.off ((conv d.data[(Int64.toInt 0).toNat]! : UInt32) ||| (conv d.data[(Int64.toInt 1).toNat]! : UInt32) <<< 8 ||| (conv d.data[(Int64.toInt 2).toNat]! : UInt32) <<< 16 |||
      (conv d.data[(Int64.toInt 3).toNat]! : UInt32) <<< 24) :=
  Bridge.word_bytes (by omega) (by have := hc.1.trans (by rw [Slice.toInt_len] : _ = (b.b.data.size : Int) - b.off.toInt); omega) hc.2 hd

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
