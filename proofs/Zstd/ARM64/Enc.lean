import Zstd.ARM64.Sim
import Zstd.Enc.Core
/-! **The theorem about the encoder's sequence loop**, on Verified Garbage's machine. -/
namespace Zstd.ARM64
open Zstd.Huff Zstd.Enc Zstd.Asm

/-- The code of `encodeSeqs_arm64` in the instructions of the architecture, which check/check.py compares with what Go links. -/
def enc : Lab → List (Vn VI VG.AArch64.Cond Lab) := vcode (Enc.lay .arm64) (Enc.code .arm64)
/-- Called as `Pre` says, and allowed to touch only `rd` and `wr`, the loop returns without a fault, `Post` holds, and the registers in `Kept` are as they were. -/
theorem encodeSeqs_vg {g : Enc.Given} {P : VG.Addr} {v : VG.AArch64.State} (h : Enc.Pre g .arm64 P v.mem) (rd : v.rd = g.rd P) (wr : v.wr = g.wr .arm64 P)
    (sp : v.sp.toNat + 72 = P.toNat) :
    VRun vexec VG.AArch64.eval enc (fun t => Enc.Post g .arm64 P v.mem t.mem ∧ Kept v t) (enc .entry) v := by
  have p8 : (Enc.lay .arm64).sp ≤ P.toNat := by show 72 ≤ _; omega
  have X := h.fixed p8
  rw [← rd, ← wr] at X
  obtain ⟨args, run⟩ := h.run p8
  have whole : Whole (multi (Enc.lay .arm64)) ctrans (Enc.code .arm64) := by intro l; cases l <;> decide +kernel
  exact (run_vg whole sp X args run).mono fun t ⟨u, o, ⟨_, r⟩, k⟩ => ⟨h.post p8 o r, k⟩
end Zstd.ARM64
#print axioms Zstd.ARM64.encodeSeqs_vg
