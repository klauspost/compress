import Zstd.ARM64.Sim
import Zstd.Xxh.Core
/-! **The theorems about xxhash's functions**, on Verified Garbage's machine. They say nothing about the value of the hash. -/
namespace Zstd.ARM64
open Zstd.Asm Zstd.Xxh

/-- The code of `Sum64` and `writeBlocks` in the instructions of the architecture, which check/check.py compares with what Go links. -/
def sum : Sum.Lab → List (Vn VI VG.AArch64.Cond Sum.Lab) := vcode sumLay (Sum.code .arm64)
def blk : Blocks.Lab → List (Vn VI VG.AArch64.Cond Blocks.Lab) := vcode (blocksLay .arm64) (Blocks.code .arm64)
/-- Called as `SumPre` says, and allowed to touch only `rd` and `wr`, `Sum64` returns without a fault, `SumPost` holds, and the registers in `Kept` are as they were. -/
theorem sum64_vg {g : Given} {P : VG.Addr} {v : VG.AArch64.State} (h : SumPre g P v.mem) (rd : v.rd = g.sumRd P) (wr : v.wr = sumWr P)
    (sp : v.sp.toNat + 8 = P.toNat) (primes : v.syms "primes" = g.primes) :
    VRun vexec VG.AArch64.eval sum (fun t => SumPost P v.mem t.mem ∧ Kept v t) (sum .entry) v := by
  have p8 : 8 ≤ P.toNat := by omega
  have X := h.fixed p8
  rw [← rd, ← wr] at X
  have whole : Whole (multi sumLay) ctrans (Sum.code .arm64) := by intro l; cases l <;> decide +kernel
  exact (run_vg whole sp X (fun i _ => words ..) (fun s _ => h.run p8 .arm64 s) (fun x e => by cases e; exact congrArg _ primes)).mono fun t ⟨u, _, ⟨_, r⟩, k⟩ => ⟨h.post p8 r, k⟩
/-- The same of `writeBlocks`, with its `Digest` at `d`. -/
theorem writeBlocks_vg {g : Given} {d P : VG.Addr} {v : VG.AArch64.State} (h : BlocksPre g d P v.mem) (rd : v.rd = g.blocksRd P) (wr : v.wr = blocksWr d P)
    (sp : v.sp.toNat + 152 = P.toNat) (primes : v.syms "primes" = g.primes) :
    VRun vexec VG.AArch64.eval blk (fun t => BlocksPost g d P v.mem t.mem ∧ Kept v t) (blk .entry) v := by
  have p8 : (blocksLay .arm64).sp ≤ P.toNat := by show 152 ≤ _; omega
  have X := h.fixed p8
  rw [← rd, ← wr] at X
  have whole : Whole (multi (blocksLay .arm64)) ctrans (Blocks.code .arm64) := by intro l; cases l <;> decide +kernel
  exact (run_vg whole sp X (fun i _ => words ..) (fun s _ => h.run p8 s) (fun x e => by cases e; exact congrArg _ primes)).mono fun t ⟨u, o, ⟨_, r⟩, k⟩ => ⟨h.post p8 o r, k⟩
end Zstd.ARM64
#print axioms Zstd.ARM64.sum64_vg
#print axioms Zstd.ARM64.writeBlocks_vg
