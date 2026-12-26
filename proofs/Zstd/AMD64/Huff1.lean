import Zstd.AMD64.Sim
import Zstd.Huff1.Core
/-! **The theorem about huff0's single-stream loops**, on Verified Garbage's machine. -/
namespace Zstd.AMD64
open Zstd.Huff Zstd.Huff1 Zstd.Asm

/-- The code of `decompress1x_…main_loop_bmi2` or `…_amd64` in the instructions of the architecture, which check/check.py compares with what Go links. -/
def huff1 (bmi2 : Bool) (z : Z) : Lab → List (Vn VI VG.X86_64.Cond Lab) := vcode lay (Huff1.code (if bmi2 then .bmi2 else .amd64) z)
/-- Called as `Pre` says, and allowed to touch only `rd` and `wr`, a loop returns without a fault, `Post` holds, and the stack pointer is as it was. -/
theorem decompress1x_vg {g : Given} {z : Z} (bmi2 : Bool) {P : VG.Addr} {v : VG.X86_64.State} (h : Pre g z P v.mem) (rd : v.rd = g.rd P) (wr : v.wr = g.wr)
    (sp : (v.gpr .rsp).toNat + 8 = P.toNat) :
    VRun vexec VG.X86_64.eval (huff1 bmi2 z) (fun t => Post g z v.mem t.mem ∧ t.gpr .rsp = v.gpr .rsp) (huff1 bmi2 z .entry) v := by
  have p8 : 8 ≤ P.toNat := by omega
  have X := h.fixed p8
  rw [← rd, ← wr] at X
  obtain ⟨args, run⟩ := h.run p8 (if bmi2 then .bmi2 else .amd64)
  have whole : Whole (one lay) ctrans (Huff1.code (if bmi2 then .bmi2 else .amd64) z) := by intro l; cases bmi2 <;> cases z <;> cases l <;> decide +kernel
  exact (run_vg whole sp X args run).mono fun t ⟨u, o, ⟨_, r⟩, k⟩ => ⟨h.post p8 o r, k⟩
end Zstd.AMD64
#print axioms Zstd.AMD64.decompress1x_vg
