import Zstd.AMD64.Sim
import Zstd.Xxh.Core
/-! **The theorems about xxhash's functions**, on Verified Garbage's machine. They say nothing about the value of the hash. -/
namespace Zstd.AMD64
open Zstd.Asm Zstd.Xxh

/-- The code of `Sum64` and `writeBlocks` in the instructions of the architecture, which check/check.py compares with what Go links. -/
def sum : Sum.Lab → List (Vn VI VG.X86_64.Cond Sum.Lab) := vcode sumLay (Sum.code .amd64)
def blk : Blocks.Lab → List (Vn VI VG.X86_64.Cond Blocks.Lab) := vcode (blocksLay .amd64) (Blocks.code .amd64)
/-- Called as `SumPre` says, and allowed to touch only `rd` and `wr`, `Sum64` returns without a fault, `SumPost` holds, and the stack pointer is as it was. -/
theorem sum64_vg {g : Given} {P : VG.Addr} {v : VG.X86_64.State} (h : SumPre g P v.mem) (rd : v.rd = g.sumRd P) (wr : v.wr = sumWr P)
    (sp : (v.gpr .rsp).toNat + 8 = P.toNat) (primes : v.syms "primes" = g.primes) :
    VRun vexec VG.X86_64.eval sum (fun t => SumPost P v.mem t.mem ∧ t.gpr .rsp = v.gpr .rsp) (sum .entry) v := by
  have p8 : 8 ≤ P.toNat := by omega
  have X := h.fixed p8
  rw [← rd, ← wr] at X
  have whole : Whole (one sumLay) ctrans (Sum.code .amd64) := by intro l; cases l <;> decide +kernel
  exact (run_vg whole sp X (fun i _ => words ..) (fun s _ => h.run p8 .amd64 s) (fun x e => by cases e; exact congrArg _ primes)).mono fun t ⟨u, _, ⟨_, r⟩, k⟩ => ⟨h.post p8 r, k⟩
/-- The same of `writeBlocks`, with its `Digest` at `d`. -/
theorem writeBlocks_vg {g : Given} {d P : VG.Addr} {v : VG.X86_64.State} (h : BlocksPre g d P v.mem) (rd : v.rd = g.blocksRd P) (wr : v.wr = blocksWr d P)
    (sp : (v.gpr .rsp).toNat + 144 = P.toNat) (primes : v.syms "primes" = g.primes) :
    VRun vexec VG.X86_64.eval blk (fun t => BlocksPost g d P v.mem t.mem ∧ t.gpr .rsp = v.gpr .rsp) (blk .entry) v := by
  have p8 : (blocksLay .amd64).sp ≤ P.toNat := by show 144 ≤ _; omega
  have X := h.fixed p8
  rw [← rd, ← wr] at X
  have whole : Whole (one (blocksLay .amd64)) ctrans (Blocks.code .amd64) := by intro l; cases l <;> decide +kernel
  exact (run_vg whole sp X (fun i _ => words ..) (fun s _ => h.run p8 s) (fun x e => by cases e; exact congrArg _ primes)).mono fun t ⟨u, o, ⟨_, r⟩, k⟩ => ⟨h.post p8 o r, k⟩
end Zstd.AMD64
#print axioms Zstd.AMD64.sum64_vg
#print axioms Zstd.AMD64.writeBlocks_vg
