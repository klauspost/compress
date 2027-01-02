import Zstd.AMD64.Fse
import Zstd.ARM64.Fse
import Zstd.AMD64.Huff1
import Zstd.ARM64.Huff1
import Zstd.AMD64.Huff4
import Zstd.ARM64.Huff4
import Zstd.AMD64.Dec
import Zstd.ARM64.Dec
import Zstd.AMD64.Exe
import Zstd.ARM64.Exe
import Zstd.AMD64.Sync
import Zstd.ARM64.Sync
import Zstd.AMD64.Enc
import Zstd.ARM64.Enc
import TCB.Call.Fse
import TCB.Call.Huff4
import TCB.Call.Exe
import TCB.Call.Sync
import TCB.Call.Enc
/-! That a Go call of an assembly function is a run of its machine code, which begins with Go's values in memory, where `At` and `Holds` say, and returns what it leaves there.
`Bridge/Contracts.lean` proves from this the contract that go2lean takes for true of each function. So nobody has to compare what the Go comments ask for and promise with what is
proved of the assembly.

Each says what the call returns only if what the code may only read is in memory as it was: the input, the tables, the sequences, the history and the literals; and all else that the result
takes from before the call (`Others`), such as the other fields of `sequenceDecs` and the slice in a bit reader. The proofs of the contracts show that it is, from the machine code. So that no
such function changes them is proved, and not one more thing to trust.

Each speaks only of arguments that a Go call can have: those with a first element where Go takes its address, with the lengths that Go's arrays have, and short enough to lie in
memory together. For others there would be no such run, and to assume one would prove anything. -/
open Go2Lean Zstd Zstd.Asm Bridge
open VG (Mem Addr Region)

namespace Zstd
/-- A run of the code at `l` from `v` ends in `t`, so `t` is all that is proved of where such a run ends. -/
def EndsIn {S J C L : Type} (step : J → S → Option S) (cond : C → S → Option Bool) (code : L → List (Vn J C L)) (l : L) (v t : S) : Prop := ∀ Q, VRun step cond code Q (code l) v → Q t
/-- A call of a function on either machine, from after its prologue to its `RET`, that begins with the memory `m` and ends with `m'`. Its arguments are at `P`, `frame` bytes
above the stack pointer, and it may only read `rd` and write `wr`. There are two functions for amd64 if BMI2 matters. -/
inductive Ran {L : Type} (x86 : Bool → L → List (Vn AMD64.VI VG.X86_64.Cond L)) (arm : L → List (Vn ARM64.VI VG.AArch64.Cond L)) (l : L) (frame : Nat × Nat) (rd : List Region)
    (wr : Huff.V → List Region) (P : Addr) : Huff.V → Mem → Mem → Prop
  | amd64 (bmi2 : Bool) {v t : VG.X86_64.State} : v.rd = rd → v.wr = wr (AMD64.kind bmi2) → (v.gpr .rsp).toNat + frame.1 = P.toNat →
      EndsIn AMD64.vexec VG.X86_64.eval (x86 bmi2) l v t → Ran x86 arm l frame rd wr P (AMD64.kind bmi2) v.mem t.mem
  | arm64 {v t : VG.AArch64.State} : v.rd = rd → v.wr = wr .arm64 → v.sp.toNat + frame.2 = P.toNat →
      EndsIn ARM64.vexec VG.AArch64.eval arm l v t → Ran x86 arm l frame rd wr P .arm64 v.mem t.mem
/-- The processor, where it is all the same whether amd64 has BMI2. -/
def arch : Huff.V → Arch | .arm64 => .arm64 | _ => .amd64
end Zstd

namespace zstdgo
/-- `fillDtable`, which calls `buildDtable_asm` with pointers to the fields of `s`, is its machine code. Nothing is said of what is in `stateTable`. A log above 9 would let the code write behind
`dt`, which has room for 2^9 cells. -/
def fseDecoder.fillDtable.IsAsm : Prop := ∀ (d : fseDecoder) (x : symbolExt), d.actualTableLog.toNat ≤ 9 → d.dt.data.size = 512 → d.norm.data.size = 256 → x.data.size = 53 → ∃ P s ctx ext a m m',
  Fse.At P m s ctx ext 53 ∧ { Fse.vars m s with stateTable := [] } = { fields d with stateTable := [] } ∧ nums 8 m ext 53 = exts x ∧
  Ran (fun _ => AMD64.fse) ARM64.fse .entry (8, 8) ((Fse.given m s ctx ext).rd P) (fun _ => (Fse.given m s ctx ext).wr P) P a m m' ∧
  ∃ e err, (nums 8 m' ext 53 = exts x → fseDecoder.fillDtable (some d) (some x) = .ok (err, some e)) ∧ ((m'.readW (P + 16) 64).toInt = 0 → err = none) ∧
    { Fse.vars m' s with stateTable := [] } = { fields e with stateTable := [] } ∧ e.stateTable.data.size = d.stateTable.data.size

end zstdgo

namespace huffgo
open Zstd.Huff
/-- A `decompress1x_…main_loop_asm`, called with pointers to `br`, `d.dt.single[0]`, `dst[0]`, `br.in[0]` and `br.in[br.off]`, is the machine code of the loop `z`. -/
def IsLoop1 (z : Z) (f : Option Decoder → Option bitReaderShifted → Slice UInt8 → GoM (Int64 × Option bitReaderShifted × Slice UInt8)) : Prop :=
  ∀ d b dst, valid d → d.actualTableLog.toNat ≤ z.log → full b b.«in» → b.«in».data.size < 2 ^ 45 → 0 < dst.data.size → dst.data.size < 2 ^ 45 → ∃ P w a m m',
    At P m w d b dst ∧ Holds w m d b dst ∧ Ran (AMD64.huff1 · z) (ARM64.huff1 z) .entry (8, 8) ((given w d b dst).rd P) (fun _ => (given w d b dst).wr) P a m m' ∧
    (Holds w m' d (reader w m' b) (slice m' w.out dst.data.size dst.size_lt) ∧ Others w dst m m' →
      f (some d) (some b) dst = .ok (int m' (w.ctx + 40), some (reader w m' b), slice m' w.out dst.data.size dst.size_lt))

/-- A `decompress4x_…main_loop_asm`, called with pointers to `br[0]`, `d.dt.single[0]`, `dst[0]`, `dst[limit]`, `src[0]` and to `br[i].off` in each stream, is the machine code of
the loop `z`. The streams lie in `src`. -/
def IsLoop4 (z : Z) (f : Option Decoder → Slice bitReaderShifted → Slice UInt8 → Int64 → Int64 → Slice UInt8 → GoM (Int64 × Slice bitReaderShifted × Slice UInt8)) : Prop :=
  ∀ d br dst ev limit src, valid d → d.actualTableLog.toNat ≤ z.log → asked4 br dst ev limit src → 0 < limit.toInt → dst.data.size < 2 ^ 45 → src.data.size < 2 ^ 45 → ∃ P w a m m',
    At4 a P m w d br dst src ev limit ∧ Holds4 w m d br dst src ∧
    Ran (AMD64.huff4 · z) (ARM64.huff4 z) .entry (56, 72) ((given4 w d br dst src ev limit).rd P) (fun a => (given4 w d br dst src ev limit).wr a P) P a m m' ∧
    (Holds4 w m' d (readers w m' br) (slice m' w.out dst.data.size dst.size_lt) src ∧ Others4 w dst a P m m' →
      f (some d) br dst ev limit src = .ok (int m' (w.ctx + 40), readers w m' br, slice m' w.out dst.data.size dst.size_lt))
def Decoder.decompress1x_4b_main_loop_asm.IsAsm : Prop := IsLoop1 .n14 Decoder.decompress1x_4b_main_loop_asm
def Decoder.decompress1x_8b_main_loop_asm.IsAsm : Prop := IsLoop1 .n7 Decoder.decompress1x_8b_main_loop_asm
def Decoder.decompress1x_main_loop_asm.IsAsm : Prop := IsLoop1 .n5 Decoder.decompress1x_main_loop_asm
def Decoder.decompress4x_4b_main_loop_asm.IsAsm : Prop := IsLoop4 .n14 Decoder.decompress4x_4b_main_loop_asm
def Decoder.decompress4x_8b_main_loop_asm.IsAsm : Prop := IsLoop4 .n7 Decoder.decompress4x_8b_main_loop_asm
def Decoder.decompress4x_main_loop_asm.IsAsm : Prop := IsLoop4 .n5 Decoder.decompress4x_main_loop_asm

end huffgo

namespace decgo
/-- `decodeAsm` is the machine code of the `sequenceDecs_decode_…` that fits. -/
def sequenceDecs.decodeAsm.IsAsm : Prop := ∀ (s : sequenceDecs) (q : Slice seqVals) (one : Bool), s.br ≠ none → s.litLengths.fse ≠ none → s.matchLengths.fse ≠ none → s.offsets.fse ≠ none →
  good s → 0 < q.data.size → q.data.size < 2 ^ 40 → s.literals.data.size < 2 ^ 40 → (s.br.getD default).«in».data.size < 2 ^ 45 → ∃ P w a m m',
    At a P m w s q ∧ Holds w m s q ∧
    Ran (AMD64.dec · (if one then .one else .two)) (ARM64.dec (if one then .one else .two)) .entry (56, 72) ((given w s q).rd P) (fun a => (given w s q).wr a P) P a m m' ∧
    (Holds w m' (behind w.toSource m' s) (seqsOf m' w.seqs q) ∧ Others w q a P m m' → sequenceDecs.decodeAsm (some s) q one =
      .ok (int m' (P + 24), int m' (w.ctx + 96), int m' (w.ctx + 128), some (behind w.toSource m' s), seqsOf m' w.seqs q))

/-- `executeSimpleAsm` is the machine code of the `sequenceDecs_executeSimple_…` that fits. There are `c` bytes for the output, and `l` for the literals. -/
def executeSimpleAsm.IsAsm : Prop := ∀ (q : Slice seqVals) (out hist lits : Slice UInt8) (t win c l : Int64) (safe : Bool), q.data.size < 2 ^ 40 → hist.data.size < 2 ^ 45 →
  0 ≤ t.toInt → t.toInt ≤ out.data.size → 0 ≤ win.toInt → out.data.size ≤ c.toInt → c.toInt < 2 ^ 47 → lits.data.size ≤ l.toInt → l.toInt < 2 ^ 45 →
  (safe = false → (lits.data.size : Int) + 32 ≤ l.toInt) → ∃ P w a m m', AtX (arch a) (if safe then .exact else .over) P m w q hist lits t win c ∧ HoldsX w m q out hist lits ∧
    Ran (fun _ => AMD64.exe (if safe then .exact else .over)) (ARM64.exe (if safe then .exact else .over)) .entry (48, 56) ((givenX w q hist lits t c).rd (if safe then .exact else .over) P)
      (fun a => (givenX w q hist lits t c).wr (arch a) P) P a m m' ∧
    (HoldsX w m' q (slice m' w.out out.data.size out.size_lt) hist lits → executeSimpleAsm q out hist lits t win c l safe =
      .ok (decide (m' (P + 8) ≠ 0), int m' (w.ctx + 24), int m' (w.ctx + 104), int m' (w.ctx + 112), slice m' w.out out.data.size out.size_lt))

/-- `decodeSyncAsm` is the machine code of the `sequenceDecs_decodeSync_…` that fits. Nothing is said of the three numbers that only the texts of errors have. -/
def sequenceDecs.decodeSyncAsm.IsAsm : Prop := ∀ (s : sequenceDecs) (hist out : Slice UInt8) (win : Int64) (safe one : Bool), s.br ≠ none → s.litLengths.fse ≠ none →
  s.matchLengths.fse ≠ none → s.offsets.fse ≠ none → good s → 1 ≤ s.nSeqs.toInt → s.nSeqs.toInt < 2 ^ 40 → s.literals.data.size < 2 ^ 40 → 0 ≤ win.toInt → hist.data.size < 2 ^ 45 →
  (s.br.getD default).«in».data.size < 2 ^ 45 → out.data.size < 2 ^ 45 → start s.out out → s.out.data.size ≤ out.data.size → s.literals.data.size ≤ s.litCap.toInt → s.litCap.toInt < 2 ^ 45 →
  (safe = false → (s.literals.data.size : Int) + 32 ≤ s.litCap.toInt) → ∃ P w a m m', AtS a (kindOf safe one) P m w s hist out.data.size win ∧ HoldsS w m s hist ∧
    Ran (AMD64.syn · (kindOf safe one)) (ARM64.syn (kindOf safe one)) .entry (112, 120) ((givenS w s hist out.data.size).rd (kindOf safe one) P)
      (fun a => (givenS w s hist out.data.size).wr a P) P a m m' ∧
    ∃ ll ml mo, HoldsS w m' (behind w.toSource m' s) hist ∧ OthersS w s out.data.size a P m m' → sequenceDecs.decodeSyncAsm (some s) hist out win safe one =
      .ok (int m' (P + 24), int m' (w.ctx + 136), int m' (w.ctx + 168), int m' (w.ctx + 104), ll, ml, mo, some (behind w.toSource m' s), slice m' w.out out.data.size out.size_lt)

end decgo

namespace encgo
open Zstd.Enc
/-- `encodeSeqsChunk`, called with pointers to `seqs[seqIdx]` and to the first elements of its other slices, is the machine code of the `encodeSeqs_…` that fits. -/
def encodeSeqsChunk.IsAsm : Prop := ∀ seqs last stop out b t1 t2 t3 n1 n2 n3 s1 s2 s3, seqs.data.size < 2 ^ 40 → -1 ≤ stop.toInt → stop.toInt < last.toInt → last.toInt < seqs.data.size →
  0 ≤ b.pos.toInt → b.pos.toInt < out.data.size → out.data.size < 2 ^ 46 → t1.data.size = 256 → t2.data.size = 256 → t3.data.size = 256 →
  0 < n1.data.size → n1.data.size ≤ 512 → 0 < n2.data.size → n2.data.size ≤ 512 → 0 < n3.data.size → n3.data.size ≤ 512 → ∃ P w a m m',
    At a P m w (tabs seqs t1 t2 t3 n1 n2 n3) stop last out.data.size b (three s1 s2 s3) ∧ Holds w m (tabs seqs t1 t2 t3 n1 n2 n3) out ∧
    Ran AMD64.enc ARM64.enc .entry (64, 72) ((given w (tabs seqs t1 t2 t3 n1 n2 n3) stop last out.data.size b).rd P)
      (fun a => (given w (tabs seqs t1 t2 t3 n1 n2 n3) stop last out.data.size b).wr a P) P a m m' ∧
    (Holds w m' (tabs seqs t1 t2 t3 n1 n2 n3) (slice m' w.out out.data.size out.size_lt) → encodeSeqsChunk seqs last stop out b t1 t2 t3 n1 n2 n3 s1 s2 s3 =
      .ok (waiting w m', states w m' .off, states w m' .ml, states w m' .ll, slice m' w.out out.data.size out.size_lt))
end encgo
