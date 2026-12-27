import encgo.encgo_gen
import packgo.packgo_gen
/-! What zstd's calls of huff0 are: `Compress1X`, `Compress4X`, `RestorePrevTable` and `TransferCTable` of `packgo`, with the same `Scratch`. -/
open Go2Lean
namespace encgo
/-- `f` of each element. -/
def each {α β : Type} (f : α → β) (s : Slice α) : Slice β := ⟨s.data.map f, by rw [Array.size_map]; exact s.size_lt⟩
/-- The same `Scratch` with the names of `packgo`, and back. -/
def huff0Scratch.there (s : huff0Scratch) : packgo.Scratch :=
  { count := s.count, Out := s.Out, OutTable := s.OutTable, OutData := s.OutData, srcLen := s.srcLen, TableLog := s.TableLog, Reuse := s.Reuse, WantLogLess := s.WantLogLess, OptimalDepth := s.OptimalDepth,
    ReuseMargin := s.ReuseMargin, symbolLen := s.symbolLen, maxCount := s.maxCount, clearCount := s.clearCount, actualTableLog := s.actualTableLog, prevTableLog := s.prevTableLog,
    prevTable := each (fun c => ⟨c.val, c.nBits⟩) s.prevTable, cTable := each (fun c => ⟨c.val, c.nBits⟩) s.cTable, oldTable := each (fun c => ⟨c.val, c.nBits⟩) s.oldTable, oldTableLog := s.oldTableLog, canRestore := s.canRestore }
def huff0Scratch.back (s : packgo.Scratch) : huff0Scratch :=
  { count := s.count, Out := s.Out, OutTable := s.OutTable, OutData := s.OutData, srcLen := s.srcLen, TableLog := s.TableLog, Reuse := s.Reuse, WantLogLess := s.WantLogLess, OptimalDepth := s.OptimalDepth,
    ReuseMargin := s.ReuseMargin, symbolLen := s.symbolLen, maxCount := s.maxCount, clearCount := s.clearCount, actualTableLog := s.actualTableLog, prevTableLog := s.prevTableLog,
    prevTable := each (fun c => ⟨c.val, c.nBits⟩) s.prevTable, cTable := each (fun c => ⟨c.val, c.nBits⟩) s.cTable, oldTable := each (fun c => ⟨c.val, c.nBits⟩) s.oldTable, oldTableLog := s.oldTableLog, canRestore := s.canRestore }
/-- The error `e'` here is the error `e` there: none, `ErrIncompressible`, `ErrUseRLE`, or another. -/
def SameErr (e e' : Option Err) : Prop := (e' = none ↔ e = none) ∧
  Err.isSentinel e' "github.com/klauspost/compress/proofs/go/encgo.huff0ErrIncompressible" = Err.isSentinel e "github.com/klauspost/compress/proofs/go/packgo.ErrIncompressible" ∧
  Err.isSentinel e' "github.com/klauspost/compress/proofs/go/encgo.huff0ErrUseRLE" = Err.isSentinel e "github.com/klauspost/compress/proofs/go/packgo.ErrUseRLE"
/-- `g` does what `f` does, which is `Compress1X` or `Compress4X`. -/
def Compresses (f : Slice UInt8 → Option packgo.Scratch → GoM (Slice UInt8 × Bool × Option Err × Option packgo.Scratch)) (g : Slice UInt8 → Option huff0Scratch → GoM (Slice UInt8 × Bool × Option Err × Option huff0Scratch)) : Prop :=
  ∀ (x : Slice UInt8) (s : huff0Scratch) (o : Slice UInt8) (b : Bool) (e : Option Err) (t : packgo.Scratch), f x (some s.there) = .ok (o, b, e, some t) → ∃ e', SameErr e e' ∧ g x (some s) = .ok (o, b, e', some (.back t))
def huff0Compress1X.IsCallOf := Compresses packgo.Compress1X
def huff0Compress1X.IsCall : Prop := IsCallOf huff0Compress1X
def huff0Compress4X.IsCallOf := Compresses packgo.Compress4X
def huff0Compress4X.IsCall : Prop := IsCallOf huff0Compress4X
def huff0Scratch.RestorePrevTable.IsCallOf (g : Option huff0Scratch → GoM (Bool × Option huff0Scratch)) : Prop :=
  ∀ (s : huff0Scratch) (b : Bool) (t : packgo.Scratch), packgo.Scratch.RestorePrevTable (some s.there) = .ok (b, some t) → g (some s) = .ok (b, some (.back t))
def huff0Scratch.RestorePrevTable.IsCall : Prop := IsCallOf huff0Scratch.RestorePrevTable
def huff0Scratch.TransferCTable.IsCallOf (g : Option huff0Scratch → Option huff0Scratch → GoM (Option huff0Scratch)) : Prop :=
  ∀ (s src : huff0Scratch) (t : packgo.Scratch), packgo.Scratch.TransferCTable (some s.there) (some src.there) = .ok (some t) → g (some s) (some src) = .ok (some (.back t))
def huff0Scratch.TransferCTable.IsCall : Prop := IsCallOf huff0Scratch.TransferCTable
/-- They ask for nothing impossible: some functions are such calls. `huff0_possible` proves it. -/
def Huff0Possible : Prop := (∃ g, huff0Compress1X.IsCallOf g) ∧ (∃ g, huff0Compress4X.IsCallOf g) ∧ (∃ g, huff0Scratch.RestorePrevTable.IsCallOf g) ∧ ∃ g, huff0Scratch.TransferCTable.IsCallOf g
end encgo
