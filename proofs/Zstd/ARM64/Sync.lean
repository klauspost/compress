import Zstd.ARM64.Sim
import Zstd.Sync.Core
/-! **The theorem about the sequence decoders that also execute**, on Verified Garbage's machine. -/
namespace Zstd.ARM64
open Zstd.Huff Zstd.Sync Zstd.Asm

/-- The code of `sequenceDecs_decodeSync_…` in the instructions of the architecture, which check/check.py compares with what Go links. -/
def syn (k : Kind) : Sync.Lab → List (Vn VI VG.AArch64.Cond Sync.Lab) := vcode (Sync.lay .arm64) (Sync.code .arm64 k)
/-- Called as `Pre` says, and allowed to touch only `rd` and `wr`, a decoder returns without a fault, `Post` holds, and the registers in `Kept` are as they were. -/
theorem decodeSync_vg {g : Sync.Given} (k : Kind) {P : VG.Addr} {v : VG.AArch64.State} (h : Sync.Pre g .arm64 k P v.mem) (rd : v.rd = g.rd k P) (wr : v.wr = g.wr .arm64 P)
    (sp : v.sp.toNat + 120 = P.toNat) :
    VRun vexec VG.AArch64.eval (syn k) (fun t => Sync.Post g .arm64 k P v.mem t.mem ∧ Kept v t) (syn k .entry) v := by
  have p8 : (Sync.lay .arm64).sp ≤ P.toNat := by show 120 ≤ _; omega
  have X := h.fixed p8
  rw [← rd, ← wr] at X
  obtain ⟨args, run⟩ := h.run p8
  have whole : Whole (multi (Sync.lay .arm64)) ctrans (Sync.code .arm64 k) := by intro l; cases k <;> cases l <;> decide +kernel
  exact (run_vg whole sp X args run).mono fun t ⟨u, o, ⟨_, r⟩, k⟩ => ⟨h.post p8 o r, k⟩
end Zstd.ARM64
#print axioms Zstd.ARM64.decodeSync_vg
