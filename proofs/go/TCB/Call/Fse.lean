import TCB.Fse
import TCB.Values
import Zstd.TCB.Memory
import zstdgo.zstdgo_gen
/-! Where a call of `buildDtable_asm` finds what Go gives it. -/
namespace Zstd.Fse
open VG (Mem Addr Region)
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
/-- The pointers that `fillDtable` sets. -/
def given (m : Mem) (s ctx ext : Addr) : Given := ⟨s, ctx, s + 4100, s + 4612, s, ext, (vars m s).log, (vars m s).probs⟩

end Zstd.Fse

namespace zstdgo
open Go2Lean Zstd Zstd.Fse
/-- The values in a decoder of go2lean's model. -/
def fields (d : fseDecoder) : Vars :=
  ⟨d.dt.data.toList.map (·.toNat), d.symbolLen.toNat, d.actualTableLog.toNat, d.maxBits.toNat, d.stateTable.data.toList.map (·.toNat), d.norm.data.toList.map (·.toInt), d.preDefined.toNat⟩
def exts (x : symbolExt) : List Nat := x.data.toList.map (·.toNat)

end zstdgo
