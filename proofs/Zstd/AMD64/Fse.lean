import Zstd.AMD64.Sim
import Zstd.Fse.Core
/-! **The theorem about `buildDtable_asm`**, on Verified Garbage's machine. -/
namespace Zstd.AMD64
open Zstd.Fse Zstd.Asm

/-- The code of `buildDtable_asm` in the instructions of the architecture, which check/check.py compares with what Go links. -/
def fse : Lab → List (Vn VI VG.X86_64.Cond Lab) := vcode lay (Fse.code .amd64)
/-- Called as `Pre` says, and allowed to touch only `rd` and `wr`, the function returns without a fault, `Post` holds, and the stack pointer is as it was. -/
theorem buildDtable_vg {g : Given} {P : VG.Addr} {v : VG.X86_64.State} (h : Pre g P v.mem) (rd : v.rd = g.rd P) (wr : v.wr = g.wr P) (sp : (v.gpr .rsp).toNat + 8 = P.toNat) :
    VRun vexec VG.X86_64.eval fse (fun t => Post g P v.mem t.mem ∧ t.gpr .rsp = v.gpr .rsp) (fse .entry) v := by
  have p8 : 8 ≤ P.toNat := by omega
  have X := h.fixed p8
  rw [← rd, ← wr] at X
  obtain ⟨args, run⟩ := h.run p8 .amd64
  have whole : Whole (one lay) ctrans (Fse.code .amd64) := by intro l; cases l <;> decide +kernel
  exact (run_vg whole sp X args run).mono fun t ⟨u, o, ⟨_, r⟩, k⟩ => ⟨h.post p8 o r, k⟩
end Zstd.AMD64
#print axioms Zstd.AMD64.buildDtable_vg
