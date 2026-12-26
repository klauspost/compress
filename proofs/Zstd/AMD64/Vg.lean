import Zstd.Link
import VerifiedGarbage.TCB.X86_64.Isa
/-! Verified Garbage's x86-64 machine: its `State`, `exec` and `eval`, unmodified. Trusted here: the instructions it does not have
(`VI`), quoted from the Intel SDM, Vol. 2, and `trans`, which names the instructions of the steps of `Zstd.Machine`. That the names are
right is checked again by check/check.py, which compares them with the machine code. -/
namespace Zstd.AMD64
open Zstd.Asm
open VG hiding Byte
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

/-- `t1` to `t4` are only arm64's, and `trans` refuses them. The others that are left out are slots. -/
def reg : R → Option Reg
  | .ax => some .rax | .bx => some .rbx | .cx => some .rcx | .dx => some .rdx | .si => some .rsi | .di => some .rdi
  | .r8 => some .r8 | .r9 => some .r9 | .r10 => some .r10 | .r11 => some .r11 | .r12 => some .r12 | .r13 => some .r13
  | .r14 => some .r14 | .r15 => some .r15 | .bp => some .rbp | _ => none
/-- The vector registers. -/
def vreg : R → Option XReg | .v0 => some .xmm0 | .v1 => some .xmm1 | _ => none
/-- The slot that a register of the proof's machine is, if it is one. -/
def slot : R → Option Nat
  | .f0 => some 0 | .f1 => some 1 | .f2 => some 2 | .f3 => some 3 | .f4 => some 4 | .f5 => some 5
  | .f6 => some 6 | .f7 => some 7 | .f8 => some 8 | .f9 => some 9 | .f10 => some 10 | .f11 => some 11 | _ => none
def adr (a : Adr) : Option MemOp := do
  let x ← match a.x with
    | none => some none
    | some x => (reg x).map some
  some ⟨← reg a.b, x, a.s.mul 1, (a.d : Int) - a.n⟩
/-- `k(SP)`, and slot `i`. -/
def spOp (k : Nat) : MemOp := ⟨.rsp, none, 1, (k : Int)⟩
def slotOp (L : Lay) (i : Nat) : MemOp := spOp (L.low + 8 * i)
/-- An operand; an immediate must fit in 31 bits, so that extending its sign does nothing. -/
def src (L : Lay) : Src → Option X86_64.Src
  | .r q => match slot q with
    | some i => if i < L.slots then some (.mem (slotOp L i)) else none
    | none => (reg q).map .reg
  | .i n => if n < 2147483648 then some (.imm (BitVec.ofNat 32 n)) else none
def ctrans : Asm.Cond → Option X86_64.Cond
  | .e => some .e | .ne => some .ne | .b => some .b | .ae => some .ae | .a => some .a | .be => some .be
  | .lt => some .l | .ge => some .ge | .gt => some .g | .le => some .le | .s => some .s | .ns => some .ns | .bit0 .. | .nz _ => none
/-- `movzx` from `ah`, which has no encoding for `r8` to `r15`. -/
def ah (d : Reg) : Option VI := if d.ctorIdx < 8 then some (.vg (.movzxAh d)) else none
/-- What the instruction is, in a function whose arguments are where `L` says. -/
def trans (L : Lay) : I → Option VI
  | .mov d (.i n) => do if n < 18446744073709551616 then some (.vg (.movImm64 (← reg d) (BitVec.ofNat 64 n))) else none
  | .mov d (.r n) => match slot d with
    | some i => do if i < L.slots then some (.vg (.store (slotOp L i) (← reg n))) else none
    | none => do some (.vg (.mov (← reg d) (← src L (.r n))))
  | .zero d => do some (.vg (.alu .xor (← reg d) (.reg (← reg d))))
  | .lea d a => do some (.vg (.lea (← reg d) (← adr a)))
  | .add d n x => if d = n then match slot d, x with
    | some i, .r q => do if i < L.slots then some (.vg (.aluStore .add (slotOp L i) (← reg q))) else none
    | _, x => do some (.vg (.alu .add (← reg d) (← src L x))) else none
  | .decs d => match slot d with
    | some i => if i < L.slots then some (.vg (.decMem (slotOp L i))) else none
    | none => do some (.vg (.dec (← reg d)))
  | .neg d n => do if d = n then some (.vg (.neg (← reg d))) else none
  | .ubfx d n k w => do if k = 0 ∧ w = 8 then some (.vg (.movzx8r (← reg d) (← reg n))) else if k = 8 ∧ w = 8 ∧ n = .ax then ah (← reg d) else none
  | .bextr d n m => do some (.vg (.bextr (← reg d) (← reg n) (← reg m)))
  | .rolv d n m => do if d = n ∧ m = .cx then some (.vg (.rolCl (← reg d))) else none
  | .rol d n k => do if d = n ∧ 1 ≤ k ∧ k ≤ 63 then some (.vg (.shift .rol (← reg d) k)) else none
  | .glob d o => do some (.movSym (← reg d) (← L.glob) o)
  | .addg d o => do some (.addSym (← reg d) (← L.glob) o)
  | .mulg d o => do some (.imulSym (← reg d) (← L.glob) o)
  | .suba d i => do if i < L.args then some (.vg (.alu .sub (← reg d) (.mem (spOp (L.sp + 8 * i))))) else none
  | .ld8 d a => do some (.vg (.movLow8 (← reg d) (← adr a)))
  | .cmpm a n => do if n < 2147483648 then some (.vg (.cmpMemImm (← adr a) (BitVec.ofNat 32 n))) else none
  | .prefetch a => do some (.prefetcht0 (← adr a))
  | .addst a r => do some (.vg (.aluStore .add (← adr a) (← reg r)))
  | .subst a r => do some (.vg (.aluStore .sub (← adr a) (← reg r)))
  | .addm d a => do some (.vg (.alu .add (← reg d) (.mem (← adr a))))
  | .sub d n x => do if d = n then some (.vg (.alu .sub (← reg d) (← src L x))) else none
  | .and d n x => do if d = n then some (.vg (.alu .and (← reg d) (← src L x))) else none
  | .or d n x => do if d = n then some (.vg (.alu .or (← reg d) (← src L x))) else none
  | .xor d n x => do if d = n then some (.vg (.alu .xor (← reg d) (← src L x))) else none
  | .inc d => do some (.vg (.inc (← reg d)))
  | .dec d => do some (.vg (.dec (← reg d)))
  | .shl d n k => do if d = n ∧ 1 ≤ k ∧ k ≤ 63 then some (.vg (.shift .shl (← reg d) k)) else none
  | .shr d n k => do if d = n ∧ 1 ≤ k ∧ k ≤ 63 then some (.vg (.shift .shr (← reg d) k)) else none
  | .shlv d n m => do if d = n ∧ m = .cx then some (.vg (.shiftCl .shl (← reg d))) else none
  | .shrv d n m => do if d = n ∧ m = .cx then some (.vg (.shiftCl .shr (← reg d))) else none
  | .shlx d n m => do some (.vg (.shiftx .shlx (← reg d) (← reg n) (← reg m)))
  | .shrx d n m => do some (.vg (.shiftx .shrx (← reg d) (← reg n) (← reg m)))
  | .subs d n x => do if d = n then some (.vg (.alu .sub (← reg d) (← src L x))) else none
  | .subm d a => do some (.vg (.alu .sub (← reg d) (.mem (← adr a))))
  | .mul d n (.i k) => do if k < 2147483648 then some (.vg (.imul3 (← reg d) (← reg n) (BitVec.ofNat 32 k))) else none
  | .mul d n (.r m) => do if d = n then some (.vg (.imul (← reg d) (← reg m))) else none
  | .add32 d n m => do if d = n then some (.vg (.alu32 .add (← reg d) (.reg (← reg m)))) else none
  | .shr32 d n k => do if d = n ∧ 1 ≤ k ∧ k ≤ 31 then some (.vg (.shift32 .shr (← reg d) k)) else none
  | .bzhi d n m => do some (.vg (.bzhi (← reg d) (← reg n) (← reg m)))
  | .csel c d n m => do if d = m then some (.vg (.cmov (← ctrans c) (← reg d) (.reg (← reg n)))) else none
  | .bts d n => do some (.vg (.bts (← reg d) (← reg n)))
  | .ctz d n => do some (.vg (.bitScan .tzcnt (← reg d) (← reg n)))
  | .bsr d n => do some (.vg (.bitScan .bsr (← reg d) (← reg n)))
  | .cmp a x => match slot a, x with
    | some i, .i n => if i < L.slots ∧ n < 2147483648 then some (.vg (.cmpMemImm (slotOp L i) (BitVec.ofNat 32 n))) else none
    | _, x => do some (.vg (.alu .cmp (← reg a) (← src L x)))
  | .cmpw a n => do if ((BitVec.ofNat 8 n).signExtend 16).toNat = n then some (.vg (.cmpImm16 (← reg a) (BitVec.ofNat 8 n))) else none
  | .tst a => do some (.vg (.alu .test (← reg a) (.reg (← reg a))))
  | .ld 1 d a => do some (.vg (.movzx8 (← reg d) (← adr a)))
  | .ld 2 d a => do some (.vg (.movzx16 (← reg d) (← adr a)))
  | .ld 4 d a => do some (.vg (.mov32 (← reg d) (.mem (← adr a))))
  | .ld 8 d a => do some (.vg (.mov (← reg d) (.mem (← adr a))))
  | .ld 16 d a => do some (.vg (.movupsLoad (← vreg d) (← adr a)))
  | .ldsw d a => do some (.vg (.movsx16 (← reg d) (← adr a)))
  | .st 1 a n => do some (.vg (.store8 (← adr a) (← reg n)))
  | .st 2 a n => do some (.vg (.store16 (← adr a) (← reg n)))
  | .st 4 a n => do some (.vg (.store32 (← adr a) (← reg n)))
  | .st 8 a n => do some (.vg (.store (← adr a) (← reg n)))
  | .st 16 a n => do some (.vg (.movupsStore (← adr a) (← vreg n)))
  | .arg d i => do if i < L.args then some (.vg (.mov (← reg d) (.mem (spOp (L.sp + 8 * i))))) else none
  | .ret (.i n) => if n < 2147483648 ∧ L.res = 8 then some (.vg (.storeImm (spOp (L.sp + 8 * L.args)) (BitVec.ofNat 32 n))) else none
  | .retb (.i n) => if n < 256 ∧ L.res = 1 then some (.vg (.storeImm8 (spOp (L.sp + 8 * L.args)) (BitVec.ofNat 8 n))) else none
  | .ret (.r n) => do if L.res = 8 then some (.vg (.store (spOp (L.sp + 8 * L.args)) (← reg n))) else none
  | _ => none

/-- Every step is one instruction. -/
def one (L : Lay) (i : I) : Option (List VI) := (trans L i).map ([·])
/-- A listing in Verified Garbage's instructions. -/
def vcode {Lab : Type} (L : Lay) (code : Lab → List (Ln Lab)) (l : Lab) : List (Vn VI X86_64.Cond Lab) := trs (one L) ctrans (code l)
end Zstd.AMD64
