import Bridge.Call
import Zstd.AMD64.Fse
import Zstd.ARM64.Fse
/-! **The assembly keeps the promises of `Bridge/Spec.lean`**, on Verified Garbage's machines. -/
namespace Zstd
namespace AMD64
open Zstd.Asm Zstd.Fse
theorem buildDtable_go {P s ctx ext : VG.Addr} {n : Nat} {v : VG.X86_64.State} (e : At P v.mem s ctx ext n) (ok : (vars v.mem s).Ok (nums 8 v.mem ext n))
    (rd : v.rd = (given v.mem s ctx ext).rd P) (wr : v.wr = (given v.mem s ctx ext).wr P) (sp : (v.gpr .rsp).toNat + 8 = P.toNat) :
    VRun vexec VG.X86_64.eval fse (fun t => (vars v.mem s).Built (vars t.mem s) (nums 8 v.mem ext n) (nums 8 t.mem ext n) (t.mem.readW (P + 16) 64).toInt ∧
      t.gpr .rsp = v.gpr .rsp) (fse .entry) v :=
  (buildDtable_vg (ok.pre e) rd wr sp).mono fun _ d => ⟨built e ok d.1, d.2⟩
end AMD64

namespace ARM64
open Zstd.Asm Zstd.Fse
theorem buildDtable_go {P s ctx ext : VG.Addr} {n : Nat} {v : VG.AArch64.State} (e : At P v.mem s ctx ext n) (ok : (vars v.mem s).Ok (nums 8 v.mem ext n))
    (rd : v.rd = (given v.mem s ctx ext).rd P) (wr : v.wr = (given v.mem s ctx ext).wr P) (sp : v.sp.toNat + 8 = P.toNat) :
    VRun vexec VG.AArch64.eval fse (fun t => (vars v.mem s).Built (vars t.mem s) (nums 8 v.mem ext n) (nums 8 t.mem ext n) (t.mem.readW (P + 16) 64).toInt ∧
      Kept v t) (fse .entry) v :=
  (buildDtable_vg (ok.pre e) rd wr sp).mono fun _ d => ⟨built e ok d.1, d.2⟩
end ARM64
end Zstd
/-! The contract can be met: a decoder with one symbol that has all 32 cells. -/
section
open Zstd Zstd.Fse
def exMem : VG.Mem := fun a =>
  let at_ (b v n : Nat) : Bool := b ≤ a.toNat ∧ a.toNat < b + n ∧ v ≠ 0
  let by_ (b v : Nat) : BitVec 8 := BitVec.ofNat 8 (v >>> (8 * (a.toNat - b)))
  if at_ 1000 65536 8 then by_ 1000 65536 else if at_ 1008 200000 8 then by_ 1008 200000
  else if at_ 200000 1 8 then by_ 200000 (65536 + 4100) else if at_ 200008 1 8 then by_ 200008 (65536 + 4612)
  else if at_ 200016 1 8 then by_ 200016 65536 else if at_ 200024 1 8 then by_ 200024 300000
  else if a.toNat = 65536 + 4096 then 1 else if a.toNat = 65536 + 4098 then 5 else if a.toNat = 65536 + 4612 then 32 else 0
example : At 1000 exMem 65536 200000 300000 53 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide, ?_⟩
  simp only [List.pairwise_cons, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, List.Pairwise.nil]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> apply apart_of <;> decide
example : (vars exMem 65536).Ok (nums 8 exMem 300000 53) := by
  have e : (vars exMem 65536).probs = [32] := by decide +kernel
  have l : (vars exMem 65536).log = 5 := by decide +kernel
  exact ⟨by rw [e, l]; exact ⟨by decide, by decide, by decide⟩, by decide +kernel, by rw [l, vars_dt, nums_length]; decide, by decide +kernel⟩
end
