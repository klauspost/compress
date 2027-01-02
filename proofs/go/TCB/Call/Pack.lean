import packgo.packgo_gen
import treego.treego_gen
import streamgo.streamgo_gen
import fencgo.fencgo_gen
/-! What the calls are that huff0's `Compress1X` and `Compress4X` make of functions that are proved in packages of their own. `run` is what a call does, and `IsCallOf g` says that `g` does that. -/
open Go2Lean
namespace packgo
/-- `f` of each element. -/
def each {α β : Type} (f : α → β) (s : Slice α) : Slice β := ⟨s.data.map f, by rw [Array.size_map]; exact s.size_lt⟩
def name (package : String) (e : Option Err) : Option Err := if Err.isSentinel e ("github.com/klauspost/compress/proofs/go/" ++ package) then ErrIncompressible else e

/-- `treego`'s `buildCTableLog` with the fields of `s`. `n` is what the memory for the nodes has. -/
def Scratch.buildCTableLog.run (n : Slice UInt64) (s : Scratch) : GoM (Option Err × Option Scratch) := do
  let (e, t) ← treego.Scratch.buildCTableLog (some ⟨s.count, s.symbolLen, s.actualTableLog, each (fun c => ⟨c.val, c.nBits⟩) s.cTable, n⟩)
  return (e, t.map fun t => { s with count := t.count, symbolLen := t.symbolLen, actualTableLog := t.actualTableLog, cTable := each (fun c => ⟨c.val, c.nBits⟩) t.cTable })
def Scratch.buildCTableLog.IsCallOf (g : Option Scratch → Slice UInt8 → GoM (Option Err × Option Scratch)) : Prop := ∀ (s : Scratch) (x : Slice UInt8), ∃ n, g (some s) x = run n s
/-- The call of `buildCTable` and `optimalDepth` is one. -/
def Scratch.buildCTableLog.IsCall : Prop := IsCallOf Scratch.buildCTableLog

/-- `s` with the fields of `h`, and `o` as `Out`. -/
def Scratch.after (s : Scratch) (h : fencgo.huffScratch) (o : Slice UInt8) : Scratch :=
  { s with
    count := h.count, symbolLen := h.symbolLen, actualTableLog := h.actualTableLog, prevTableLog := h.prevTableLog,
    prevTable := each (fun c => ⟨c.val, c.nBits⟩) h.prevTable, cTable := each (fun c => ⟨c.val, c.nBits⟩) h.cTable, Out := o }
/-- `fencgo`'s `appendHeader` of `s.cTable`, behind `s.Out`. `w` and `f` are the other memory that it uses: `prepare` makes the `fse.Scratch`, if there is none. -/
def Scratch.write.run (w : Slice UInt8) (f : fencgo.Scratch) (s : Scratch) : GoM (Option Err × Option Scratch) := do
  let c := each (fun c => ⟨c.val, c.nBits⟩) s.cTable
  let (o, e, h) ← fencgo.huffTable.appendHeader' c s.Out (some ⟨s.count, s.symbolLen, s.actualTableLog, s.prevTableLog, each (fun c => ⟨c.val, c.nBits⟩) s.prevTable, c, some f, w⟩) s.actualTableLog s.symbolLen
  return (name "fencgo.errIncompressible" e, h.map fun h => s.after h o)
def Scratch.write.IsCallOf (g : Option Scratch → Slice UInt8 → GoM (Option Err × Option Scratch)) : Prop := ∀ (s : Scratch) (x : Slice UInt8), ∃ (w : Slice UInt8) (f : fencgo.Scratch),
  w.data.size = 256 ∧ f.count.data.size = 256 ∧ f.norm.data.size = 256 ∧ g (some s) x = run w f s
/-- The call of `cTable.write` is one. -/
def Scratch.write.IsCall : Prop := IsCallOf Scratch.write

/-- `streamgo`'s `compress4X` with the fields of `s`, or `compress1xDo`, which `compress1X` calls with `s.Out`. -/
def Scratch.compressor.run (s : Scratch) (x : Slice UInt8) (four : Bool) : GoM (Slice UInt8 × Option Err × Option Scratch) := do
  let t : streamgo.Scratch := ⟨s.actualTableLog, each (fun c => ⟨c.val, c.nBits⟩) s.cTable, s.Out⟩
  if four then
    let (o, e, t) ← streamgo.Scratch.compress4X (some t) x
    return (o, name "streamgo.ErrIncompressible" e, t.map fun t => { s with actualTableLog := t.actualTableLog, cTable := each (fun c => ⟨c.val, c.nBits⟩) t.cTable, Out := t.Out })
  else return (← streamgo.Scratch.compress1xDo (some t) s.Out x, none, some s)
def Scratch.compressor.IsCallOf (g : Option Scratch → Slice UInt8 → Bool → GoM (Slice UInt8 × Option Err × Option Scratch)) : Prop := ∀ (s : Scratch) (x : Slice UInt8) (four : Bool), g (some s) x four = run s x four
/-- The call of the function that `compress` gets is one. -/
def Scratch.compressor.IsCall : Prop := IsCallOf Scratch.compressor

/-- They ask for nothing impossible: some functions are such calls. `calls_possible` proves it. -/
def CallsPossible : Prop := (∃ g, Scratch.buildCTableLog.IsCallOf g) ∧ (∃ g, Scratch.write.IsCallOf g) ∧ ∃ g, Scratch.compressor.IsCallOf g

end packgo
