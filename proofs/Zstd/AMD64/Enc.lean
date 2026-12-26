import Zstd.AMD64.Sim
import Zstd.Enc.Core
/-! **The theorem about the encoder's sequence loops**, on Verified Garbage's machine. -/
namespace Zstd.AMD64
open Zstd.Huff Zstd.Enc Zstd.Asm

/-- The code of `encodeSeqs_bmi2` or `encodeSeqs_amd64` in the instructions of the architecture, which check/check.py compares with what Go links. -/
def enc (bmi2 : Bool) : Lab → List (Vn VI VG.X86_64.Cond Lab) := vcode (Enc.lay (kind bmi2)) (Enc.code (kind bmi2))
/-- Called as `Pre` says, and allowed to touch only `rd` and `wr`, a loop returns without a fault, `Post` holds, and the stack pointer is as it was. -/
theorem encodeSeqs_vg {g : Enc.Given} (bmi2 : Bool) {P : VG.Addr} {v : VG.X86_64.State} (h : Enc.Pre g (kind bmi2) P v.mem) (rd : v.rd = g.rd P)
    (wr : v.wr = g.wr (kind bmi2) P) (sp : (v.gpr .rsp).toNat + 64 = P.toNat) :
    VRun vexec VG.X86_64.eval (enc bmi2) (fun t => Enc.Post g (kind bmi2) P v.mem t.mem ∧ t.gpr .rsp = v.gpr .rsp) (enc bmi2 .entry) v := by
  have e : (Enc.lay (kind bmi2)).sp = 64 := by cases bmi2 <;> rfl
  have p8 : (Enc.lay (kind bmi2)).sp ≤ P.toNat := by omega
  have X := h.fixed p8
  rw [← rd, ← wr] at X
  obtain ⟨args, run⟩ := h.run p8
  have whole : Whole (one (Enc.lay (kind bmi2))) ctrans (Enc.code (kind bmi2)) := by intro l; cases bmi2 <;> cases l <;> decide +kernel
  exact (run_vg whole (by rw [e]; exact sp) X args run).mono fun t ⟨u, o, ⟨_, r⟩, k⟩ => ⟨h.post p8 o r, k⟩
end Zstd.AMD64
#print axioms Zstd.AMD64.encodeSeqs_vg
