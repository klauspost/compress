import Zstd.ARM64.Sim
import Zstd.Exe.Core
/-! **The theorem about the functions that execute sequences**, on Verified Garbage's machine. -/
namespace Zstd.ARM64
open Zstd.Asm Zstd.Copy

/-- The code of `sequenceDecs_executeSimple_…` in the instructions of the architecture, which check/check.py compares with what Go links. -/
def exe (z : Slack) : Exe.Lab → List (Vn VI VG.AArch64.Cond Exe.Lab) := vcode (Exe.lay .arm64) (Exe.code .arm64 z)
/-- Called as `Pre` says, and allowed to touch only `rd` and `wr`, a function returns without a fault, `Post` holds, and the registers in `Kept` are as they were. -/
theorem execute_vg {g : Exe.Given} (z : Slack) {P : VG.Addr} {v : VG.AArch64.State} (h : Exe.Pre g .arm64 z P v.mem) (rd : v.rd = g.rd z P) (wr : v.wr = g.wr .arm64 P)
    (sp : v.sp.toNat + 56 = P.toNat) :
    VRun vexec VG.AArch64.eval (exe z) (fun t => Exe.Post g .arm64 P v.mem t.mem ∧ Kept v t) (exe z .entry) v := by
  have p8 : (Exe.lay .arm64).sp ≤ P.toNat := by show 56 ≤ _; omega
  have X := h.fixed p8
  rw [← rd, ← wr] at X
  obtain ⟨args, run⟩ := h.run p8
  have whole : Whole (multi (Exe.lay .arm64)) ctrans (Exe.code .arm64 z) := by intro l; cases z <;> cases l <;> decide +kernel
  exact (run_vg whole sp X args run).mono fun t ⟨u, o, ⟨_, r⟩, k⟩ => ⟨h.post p8 o r, k⟩
end Zstd.ARM64
#print axioms Zstd.ARM64.execute_vg
