import encgo.encgo_gen
import huffgo.huffgo_gen
import zstdgo.zstdgo_gen
import TCB.Call.Literals
/-! What the calls of `loadDict` are: huff0's `ReadTable`, which is `huffgo`'s, and zstd's `readNCount`, which is `readAndBuild` of `zstdgo`. -/
open Go2Lean
namespace encgo
/-- The `Scratch` that `ReadTable` returns if it is given none: a new one, for which `prepare` chooses a table log of 11, with what `huffgo`'s `ReadTable` leaves in `t`. -/
def huff0Scratch.read (t : huffgo.Scratch) : huff0Scratch :=
  { TableLog := 11, symbolLen := t.symbolLen, actualTableLog := t.actualTableLog, prevTable := each (fun c => ⟨c.val, c.nBits⟩) t.prevTable, prevTableLog := t.prevTableLog, canRestore := t.canRestore }
/-- `g` does what `ReadTable` does without a `Scratch`. -/
def huff0ReadTable.IsCallOf (g : Slice UInt8 → Option huff0Scratch → GoM (Option huff0Scratch × Slice UInt8 × Option Err)) : Prop :=
  ∀ (x r : Slice UInt8) (e : Option Err) (t : Option huffgo.Scratch), huffgo.ReadTable x (some {}) = .ok (r, e, t) → ∃ e', (e' = none ↔ e = none) ∧ g x none = .ok (t.map .read, r, e')
def huff0ReadTable.IsCall : Prop := IsCallOf huff0ReadTable
/-- What `loadDict` uses of a decoder of zstd, and a new one that has it. -/
def decoded.of (d : zstdgo.fseDecoder) : decoded := ⟨d.norm, d.symbolLen, d.actualTableLog⟩
def decoded.wide (d : decoded) : zstdgo.fseDecoder := { norm := d.norm, symbolLen := d.symbolLen, actualTableLog := d.actualTableLog }
/-- `g` does what `readAndBuild` does. `x` is `symbolExtX`, which `initPredefined` makes, as `zstdgo`'s `meanings` does. -/
def decoded.readNCount.IsCallOf (g : Option decoded → Option byteReader → tableIndex → GoM (Option Err × Option decoded × Option byteReader)) : Prop :=
  ∃ x : tableIndex → zstdgo.symbolExt, (∀ t : tableIndex, t.toNat ≤ 2 → ∃ m, zstdgo.meanings t = .ok (m, x t)) ∧
    ∀ (d : decoded) (b : byteReader) (t : tableIndex) (e : Option Err) (d' : Option zstdgo.fseDecoder) (b' : Option zstdgo.byteReader),
      zstdgo.fseDecoder.readAndBuild (some d.wide) (some ⟨b.b, b.off⟩) t (some (x t)) = .ok (e, d', b') → g (some d) (some b) t = .ok (e, d'.map .of, b'.map fun b => ⟨b.b, b.off⟩)
def decoded.readNCount.IsCall : Prop := IsCallOf decoded.readNCount
/-- They ask for nothing impossible: some functions are such calls. `dict_possible` proves it. -/
def DictPossible : Prop := (∃ g, huff0ReadTable.IsCallOf g) ∧ ∃ g, decoded.readNCount.IsCallOf g
end encgo
