import Zstd.ARM64.Sim
import Zstd.Fse.Core
/-! **The theorem about `buildDtable_asm`**, on Verified Garbage's machine. -/
namespace Zstd.ARM64
open Zstd.Fse Zstd.Asm

/-- The code of `buildDtable_asm` in the instructions of the architecture, which check/check.py compares with what Go links. -/
def fse : Lab → List (Vn VI VG.AArch64.Cond Lab) := vcode lay (Fse.code .arm64)
/-- Called as `Pre` says, and allowed to touch only `rd` and `wr`, the function returns without a fault, `Post` holds, and the registers in `Kept` are as they were. -/
theorem buildDtable_vg {g : Given} {P : VG.Addr} {v : VG.AArch64.State} (h : Pre g P v.mem) (rd : v.rd = g.rd P) (wr : v.wr = g.wr P) (sp : v.sp.toNat + 8 = P.toNat) :
    VRun vexec VG.AArch64.eval fse (fun t => Post g P v.mem t.mem ∧ Kept v t) (fse .entry) v := by
  have p8 : 8 ≤ P.toNat := by omega
  have X := h.fixed p8
  rw [← rd, ← wr] at X
  obtain ⟨args, run⟩ := h.run p8 .arm64
  have whole : Whole (multi lay) ctrans (Fse.code .arm64) := by intro l; cases l <;> decide +kernel
  exact (run_vg whole sp X args run).mono fun t ⟨u, o, ⟨_, r⟩, k⟩ => ⟨h.post p8 o r, k⟩
end Zstd.ARM64
#print axioms Zstd.ARM64.buildDtable_vg
