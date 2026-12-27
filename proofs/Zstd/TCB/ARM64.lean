import VerifiedGarbage.TCB.AArch64.Isa
set_option autoImplicit false
/-! The instructions that Verified Garbage's arm64 machine does not have, from the Arm Architecture Reference Manual (DDI 0487, C6.2). -/
namespace Zstd.ARM64
open VG.AArch64 hiding Cond

/-- Verified Garbage's instructions, and the ones it lacks. Each is written as GNU as has it. -/
inductive VI
  | vg (i : Instr)
  /-- `prfm pldl1keep, [xn, #o]`: PRFM (immediate), an offset that is a multiple of 8, below 32768. "Prefetch memory (immediate) signals the memory
  system that data memory accesses from a specified address are likely to occur in the near future." It changes no register and no memory, and an
  address that cannot be read is no fault. -/
  | prfm (n : Reg) (o : Nat)
  /-- `adrp x27, a; add x27, x27, :lo12:a`, where `a` is `o` bytes into the variable `name`, whose address is `State.syms name`, as for Verified Garbage's
  `adrSym`; and `adrp x27, a; ldr xt, [x27, :lo12:a]`, which leaves the first address of a's page of 4096 bytes in `x27`. -/
  | adrSym (name : String) (o : Nat) | ldrSym (t : Reg) (name : String) (o : Nat)
/-- The register that Go's assembler keeps for itself, REGTMP. No register of the proof's machine is this one. -/
abbrev tmp : Reg := .x27
def vexec : VI → State → Option State
  | .vg i, s => exec i s
  | .adrSym x o, s => some (s.write .x tmp (s.syms x + BitVec.ofNat 64 o))
  | .ldrSym t x o, s => (s.load (s.syms x + BitVec.ofNat 64 o) 8).map fun a => (s.write .x tmp ((s.syms x + BitVec.ofNat 64 o) &&& ~~~4095)).write .x t (a.setWidth 64)
  | .prfm _ o, s => if o % 8 = 0 ∧ o < 32768 then some s else none

/-- What Go needs of the registers when a function returns: the stack pointer, `g`, the frame pointer and the return address are as they were. -/
def Kept (v t : State) : Prop := t.sp = v.sp ∧ t.gpr .x28 = v.gpr .x28 ∧ t.gpr .x29 = v.gpr .x29 ∧ t.gpr .x30 = v.gpr .x30
end Zstd.ARM64
