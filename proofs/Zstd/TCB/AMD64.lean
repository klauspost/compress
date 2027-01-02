import Zstd.TCB.Variants
import VerifiedGarbage.TCB.X86_64.Isa
set_option autoImplicit false
/-! The instructions that Verified Garbage's x86-64 machine does not have, quoted from the Intel SDM, Vol. 2. -/
namespace Zstd.AMD64
open VG.X86_64 hiding Src Cond

/-- Verified Garbage's instructions, and the ones it lacks. -/
inductive VI
  | vg (i : Instr)
  /-- `PREFETCHT0 m8`: "The PREFETCHh instruction is merely a hint and does not affect program behavior." It "does not cause [...] faults". -/
  | prefetcht0 (m : MemOp)
  /-- `MOV r64, r/m64`, `ADD r64, r/m64` and `IMUL r64, r/m64` with a memory operand that is relative to the instruction pointer: 8 bytes at `o` in the variable
  `name`, whose address is `State.syms name`, as for Verified Garbage's `leaSym`. For IMUL, "the destination operand (the first operand) is multiplied by the
  source operand (second operand)", and "the intermediate product (twice the size of the input operand) is truncated and stored in the destination
  operand". We leave the flags of the last two undefined. -/
  | movSym (d : Reg) (name : String) (o : Nat) | addSym (d : Reg) (name : String) (o : Nat) | imulSym (d : Reg) (name : String) (o : Nat)
def vexec : VI → State → Option State
  | .vg i, s => exec i s
  | .prefetcht0 _, s => some s
  | .movSym d x o, s => (s.load64 (s.syms x + BitVec.ofNat 64 o)).map fun a => s.setReg d a
  | .addSym d x o, s => (s.load64 (s.syms x + BitVec.ofNat 64 o)).map fun a => (s.setFlags none none none none).setReg d (s.gpr d + a)
  | .imulSym d x o, s => (s.load64 (s.syms x + BitVec.ofNat 64 o)).map fun a => (s.setFlags none none none none).setReg d (s.gpr d * a)

/-- The two kinds of processor. -/
def kind (bmi2 : Bool) : Huff.V := if bmi2 then .bmi2 else .amd64
end Zstd.AMD64
