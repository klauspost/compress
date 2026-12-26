import Zstd.AMD64.Sim
import Zstd.Sync.Core
/-! **The theorem about the sequence decoders that also execute**, on Verified Garbage's machine. -/
namespace Zstd.AMD64
open Zstd.Huff Zstd.Sync Zstd.Asm

/-- The code of `sequenceDecs_decodeSync_…` in the instructions of the architecture, which check/check.py compares with what Go links. -/
def syn (bmi2 : Bool) (k : Kind) : Sync.Lab → List (Vn VI VG.X86_64.Cond Sync.Lab) := vcode (Sync.lay (kind bmi2)) (Sync.code (kind bmi2) k)
/-- Called as `Pre` says, and allowed to touch only `rd` and `wr`, a decoder returns without a fault, `Post` holds, and the stack pointer is as it was. -/
theorem decodeSync_vg {g : Sync.Given} (bmi2 : Bool) (k : Kind) {P : VG.Addr} {v : VG.X86_64.State} (h : Sync.Pre g (kind bmi2) k P v.mem) (rd : v.rd = g.rd k P)
    (wr : v.wr = g.wr (kind bmi2) P) (sp : (v.gpr .rsp).toNat + 112 = P.toNat) :
    VRun vexec VG.X86_64.eval (syn bmi2 k) (fun t => Sync.Post g (kind bmi2) k P v.mem t.mem ∧ t.gpr .rsp = v.gpr .rsp) (syn bmi2 k .entry) v := by
  have e : (Sync.lay (kind bmi2)).sp = 112 := by cases bmi2 <;> rfl
  have p8 : (Sync.lay (kind bmi2)).sp ≤ P.toNat := by omega
  have X := h.fixed p8
  rw [← rd, ← wr] at X
  obtain ⟨args, run⟩ := h.run p8
  have whole : Whole (one (Sync.lay (kind bmi2))) ctrans (Sync.code (kind bmi2) k) := by intro l; cases bmi2 <;> cases k <;> cases l <;> decide +kernel
  exact (run_vg whole (by rw [e]; exact sp) X args run (gl := by intro x h; cases bmi2 <;> cases h)).mono fun t ⟨u, o, ⟨_, r⟩, k⟩ => ⟨h.post p8 o r, k⟩
end Zstd.AMD64
#print axioms Zstd.AMD64.decodeSync_vg
