import Zstd.AMD64.Sim
import Zstd.Exe.Core
/-! **The theorem about the functions that execute sequences**, on Verified Garbage's machine. -/
namespace Zstd.AMD64
open Zstd.Asm Zstd.Copy

/-- The code of `sequenceDecs_executeSimple_…` in the instructions of the architecture, which check/check.py compares with what Go links. -/
def exe (z : Slack) : Exe.Lab → List (Vn VI VG.X86_64.Cond Exe.Lab) := vcode (Exe.lay .amd64) (Exe.code .amd64 z)
/-- Called as `Pre` says, and allowed to touch only `rd` and `wr`, a function returns without a fault, `Post` holds, and the stack pointer is as it was. -/
theorem execute_vg {g : Exe.Given} (z : Slack) {P : VG.Addr} {v : VG.X86_64.State} (h : Exe.Pre g .amd64 z P v.mem) (rd : v.rd = g.rd z P) (wr : v.wr = g.wr .amd64 P)
    (sp : (v.gpr .rsp).toNat + 48 = P.toNat) :
    VRun vexec VG.X86_64.eval (exe z) (fun t => Exe.Post g .amd64 P v.mem t.mem ∧ t.gpr .rsp = v.gpr .rsp) (exe z .entry) v := by
  have p8 : (Exe.lay .amd64).sp ≤ P.toNat := by show 48 ≤ _; omega
  have X := h.fixed p8
  rw [← rd, ← wr] at X
  obtain ⟨args, run⟩ := h.run p8
  have whole : Whole (one (Exe.lay .amd64)) ctrans (Exe.code .amd64 z) := by intro l; cases z <;> cases l <;> decide +kernel
  exact (run_vg whole sp X args run).mono fun t ⟨u, o, ⟨_, r⟩, k⟩ => ⟨h.post p8 o r, k⟩
end Zstd.AMD64
#print axioms Zstd.AMD64.execute_vg
