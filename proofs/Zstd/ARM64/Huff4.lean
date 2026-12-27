import Zstd.ARM64.Sim
import Zstd.Huff4.Core
/-! **The theorem about huff0's four-stream loops**, on Verified Garbage's machine. -/
namespace Zstd.ARM64
open Zstd.Huff Zstd.Huff4 Zstd.Asm

/-- The code of `decompress4x_…main_loop_arm64` in the instructions of the architecture, which check/check.py compares with what Go links. -/
def huff4 (z : Z) : Lab → List (Vn VI VG.AArch64.Cond Lab) := vcode (lay .arm64) (Huff4.code .arm64 z)
/-- Called as `Pre` says, and allowed to touch only `rd` and `wr`, a loop returns without a fault, `Post` holds, and the registers in `Kept` are as they were. -/
theorem decompress4x_vg {g : Given} {z : Z} {P : VG.Addr} {v : VG.AArch64.State} (h : Pre g z .arm64 P v.mem) (rd : v.rd = g.rd P) (wr : v.wr = g.wr .arm64 P)
    (sp : v.sp.toNat + 72 = P.toNat) :
    VRun vexec VG.AArch64.eval (huff4 z) (fun t => Post g z .arm64 P v.mem t.mem ∧ Kept v t) (huff4 z .entry) v := by
  have p8 : (lay .arm64).sp ≤ P.toNat := by show 72 ≤ _; omega
  have X := h.fixed p8
  rw [← rd, ← wr] at X
  obtain ⟨args, run⟩ := h.run p8
  have whole : Whole (multi (lay .arm64)) ctrans (Huff4.code .arm64 z) := by intro l; cases z <;> cases l <;> decide +kernel
  exact (run_vg whole sp X args run).mono fun t ⟨u, o, ⟨_, r⟩, k⟩ => ⟨h.post p8 o r, k⟩
end Zstd.ARM64
#print axioms Zstd.ARM64.decompress4x_vg
