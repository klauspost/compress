/-
Proofs of the contracts of package zstdgo.

go2lean made this file. `go2lean gen` adds a proof for each new
function; it does not change the proofs that are here.
-/
import zstdgo.zstdgo_gen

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

theorem byteReader.advance.correct : byteReader.advance.spec := by
  intro b n
  vcgen [byteReader.advance]
  all_goals try unfold moved
  all_goals go_auto
go_spec byteReader.advance.correct

theorem byteReader.remain.correct : byteReader.remain.spec := by
  intro b
  go_verify [byteReader.remain]
go_spec byteReader.remain.correct

theorem byteReader.Uint32.correct : byteReader.Uint32.spec := by
  intro b
  go_verify [byteReader.Uint32]
go_spec byteReader.Uint32.correct

theorem byteReader.Uint32NC.correct : byteReader.Uint32NC.spec := by
  intro b
  go_verify [byteReader.Uint32NC]
go_spec byteReader.Uint32NC.correct

end zstdgo
