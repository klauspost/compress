import Zstd.ARM64.Sim
import Zstd.Dec.Core
/-! **The theorem about the sequence decoders that only decode**, on Verified Garbage's machine. -/
namespace Zstd.ARM64
open Zstd.Huff Zstd.Dec Zstd.Asm

/-- The code of `sequenceDecs_decode_…` in the instructions of the architecture, which check/check.py compares with what Go links. -/
def dec (z : Fills) : Lab → List (Vn VI VG.AArch64.Cond Lab) := vcode (Dec.lay .arm64) (Dec.code .arm64 z)
/-- Called as `Pre` says, and allowed to touch only `rd` and `wr`, a decoder returns without a fault, `Post` holds, and the registers in `Kept` are as they were. -/
theorem decode_vg {g : Dec.Given} (z : Fills) {P : VG.Addr} {v : VG.AArch64.State} (h : Dec.Pre g .arm64 z P v.mem) (rd : v.rd = g.rd P) (wr : v.wr = g.wr .arm64 P)
    (sp : v.sp.toNat + 72 = P.toNat) :
    VRun vexec VG.AArch64.eval (dec z) (fun t => Dec.Post g .arm64 P v.mem t.mem ∧ Kept v t) (dec z .entry) v := by
  have p8 : (Dec.lay .arm64).sp ≤ P.toNat := by show 72 ≤ _; omega
  have X := h.fixed p8
  rw [← rd, ← wr] at X
  obtain ⟨args, run⟩ := h.run p8
  have whole : Whole (multi (Dec.lay .arm64)) ctrans (Dec.code .arm64 z) := by intro l; cases z <;> cases l <;> decide +kernel
  exact (run_vg whole sp X args run).mono fun t ⟨u, o, ⟨_, r⟩, k⟩ => ⟨h.post p8 o r, k⟩
end Zstd.ARM64
#print axioms Zstd.ARM64.decode_vg
