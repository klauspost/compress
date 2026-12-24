import Zstd.AMD64.Sim
import Zstd.Huff4.Core
/-! **The theorem about huff0's four-stream loops**, on Verified Garbage's machine. -/
namespace Zstd.AMD64
open Zstd.Huff Zstd.Huff4 Zstd.Asm

/-- The code of `decompress4x_…main_loop_bmi2` or `…_amd64` in the instructions of the architecture, which check/check.py compares with what Go links. -/
def huff4 (bmi2 : Bool) (z : Z) : Lab → List (Vn VI VG.X86_64.Cond Lab) := vcode (lay (kind bmi2)) (Huff4.code (kind bmi2) z)
/-- Called as `Pre` says, and allowed to touch only `rd` and `wr`, a loop returns without a fault, `Post` holds, and the stack pointer is as it was. -/
theorem decompress4x_vg {g : Given} {z : Z} (bmi2 : Bool) {P : VG.Addr} {v : VG.X86_64.State} (h : Pre g z (kind bmi2) P v.mem) (rd : v.rd = g.rd P)
    (wr : v.wr = g.wr (kind bmi2) P) (sp : (v.gpr .rsp).toNat + 56 = P.toNat) :
    VRun vexec VG.X86_64.eval (huff4 bmi2 z) (fun t => Post g z (kind bmi2) P v.mem t.mem ∧ t.gpr .rsp = v.gpr .rsp) (huff4 bmi2 z .entry) v := by
  have e : (lay (kind bmi2)).sp = 56 := by cases bmi2 <;> rfl
  have p8 : (lay (kind bmi2)).sp ≤ P.toNat := by omega
  have X := h.fixed p8
  rw [← rd, ← wr] at X
  obtain ⟨args, run⟩ := h.run p8
  have whole : Whole (one (lay (kind bmi2))) ctrans (Huff4.code (kind bmi2) z) := by intro l; cases bmi2 <;> cases z <;> cases l <;> decide +kernel
  exact (run_vg whole (by rw [e]; exact sp) X args run).mono fun t ⟨u, o, ⟨_, r⟩, k⟩ => ⟨h.post p8 o r, k⟩
end Zstd.AMD64
#print axioms Zstd.AMD64.decompress4x_vg
