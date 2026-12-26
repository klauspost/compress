import Zstd.AMD64.Sim
import Zstd.Dec.Core
/-! **The theorem about the sequence decoders that only decode**, on Verified Garbage's machine. -/
namespace Zstd.AMD64
open Zstd.Huff Zstd.Dec Zstd.Asm

/-- The code of `sequenceDecs_decode_…` in the instructions of the architecture, which check/check.py compares with what Go links. -/
def dec (bmi2 : Bool) (z : Fills) : Lab → List (Vn VI VG.X86_64.Cond Lab) := vcode (Dec.lay (kind bmi2)) (Dec.code (kind bmi2) z)
/-- Called as `Pre` says, and allowed to touch only `rd` and `wr`, a decoder returns without a fault, `Post` holds, and the stack pointer is as it was. -/
theorem decode_vg {g : Dec.Given} (bmi2 : Bool) (z : Fills) {P : VG.Addr} {v : VG.X86_64.State} (h : Dec.Pre g (kind bmi2) z P v.mem) (rd : v.rd = g.rd P)
    (wr : v.wr = g.wr (kind bmi2) P) (sp : (v.gpr .rsp).toNat + 56 = P.toNat) :
    VRun vexec VG.X86_64.eval (dec bmi2 z) (fun t => Dec.Post g (kind bmi2) P v.mem t.mem ∧ t.gpr .rsp = v.gpr .rsp) (dec bmi2 z .entry) v := by
  have e : (Dec.lay (kind bmi2)).sp = 56 := by cases bmi2 <;> rfl
  have p8 : (Dec.lay (kind bmi2)).sp ≤ P.toNat := by omega
  have X := h.fixed p8
  rw [← rd, ← wr] at X
  obtain ⟨args, run⟩ := h.run p8
  have whole : Whole (one (Dec.lay (kind bmi2))) ctrans (Dec.code (kind bmi2) z) := by intro l; cases bmi2 <;> cases z <;> cases l <;> decide +kernel
  exact (run_vg whole (by rw [e]; exact sp) X args run).mono fun t ⟨u, o, ⟨_, r⟩, k⟩ => ⟨h.post p8 o r, k⟩
end Zstd.AMD64
#print axioms Zstd.AMD64.decode_vg
