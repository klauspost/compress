import Zstd.ARM64.Sim
import Zstd.Huff1.Core
/-! **The theorem about huff0's single-stream loops**, on Verified Garbage's machine. -/
namespace Zstd.ARM64
open Zstd.Huff Zstd.Huff1 Zstd.Asm

/-- The code of `decompress1x_…main_loop_arm64` in the instructions of the architecture, which check/check.py compares with what Go links. -/
def huff1 (z : Z) : Lab → List (Vn VI VG.AArch64.Cond Lab) := vcode lay (Huff1.code .arm64 z)
/-- Called as `Pre` says, and allowed to touch only `rd` and `wr`, a loop returns without a fault, `Post` holds, and the registers in `Kept` are as they were. -/
theorem decompress1x_vg {g : Given} {z : Z} {P : VG.Addr} {v : VG.AArch64.State} (h : Pre g z P v.mem) (rd : v.rd = g.rd P) (wr : v.wr = g.wr)
    (sp : v.sp.toNat + 8 = P.toNat) :
    VRun vexec VG.AArch64.eval (huff1 z) (fun t => Post g z v.mem t.mem ∧ Kept v t) (huff1 z .entry) v := by
  have p8 : 8 ≤ P.toNat := by omega
  have X := h.fixed p8
  rw [← rd, ← wr] at X
  obtain ⟨args, run⟩ := h.run p8 .arm64
  have whole : Whole (multi lay) ctrans (Huff1.code .arm64 z) := by intro l; cases z <;> cases l <;> decide +kernel
  exact (run_vg whole sp X args run).mono fun t ⟨u, o, ⟨_, r⟩, k⟩ => ⟨h.post p8 o r, k⟩
end Zstd.ARM64
#print axioms Zstd.ARM64.decompress1x_vg
