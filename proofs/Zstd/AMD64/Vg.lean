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
  /-- `BTS r64, r64`: "Selects the bit in a bit string (specified with the first operand, called the bit base) at the bit-position designated
  by the bit offset operand (second operand), stores the value of the bit in the CF flag, and sets the selected bit in the bit string to 1."
  "If the bit base operand specifies a register, the instruction takes the modulo 16, 32, or 64 of the bit offset operand". We leave all
  flags undefined. -/
  | bts (d n : Reg)
  /-- `MOVSX r64, m16`: "Copies the contents of the source operand (register or memory location) to the destination operand (register) and sign
  extends the value to 16 or 32 bits", here 64. "Flags Affected: None." -/
  | movsx16 (d : Reg) (m : MemOp)
  /-- `CMP r16, imm8`: "The comparison is performed by subtracting the second operand from the first operand and then setting the status flags
  in the same manner as the SUB instruction. When an immediate value is used as an operand, it is sign-extended to the length of the first
  operand." -/
  | cmpwi (a : Reg) (n : BitVec 8)
  /-- `BZHI r64a, r/m64, r64b`: "Zero bits in r/m64 starting with the position in r64b, write result to r64a." "The INDEX is specified by bits 7:0
  of the second source operand. The INDEX value is saturated at the value of OperandSize -1." The pseudocode copies the source and, if the
  index is less than the operand size, clears the bits from it on. We leave all flags undefined. -/
  | bzhi (d n m : Reg)
  /-- `BEXTR r64a, r/m64, r64b`: "Extracts contiguous bits from the first source operand (the second operand) using an index value and length value
  specified in the second source operand (the third operand). Bit 7:0 of the second source operand specifies the starting bit position of bit
  extraction. [...] Bit 15:8 of the second source operand specifies the maximum number of bits (LENGTH) beginning at the START position to extract."
  The rest of the destination is zero. We leave all flags undefined. -/
  | bextr (d n m : Reg)
  /-- `ROL r/m64, CL`: "shift (rotate) the bits of the first operand (destination operand) the number of bit positions specified in the second operand
  (count operand)", "toward more-significant bit positions, except for the most-significant bit, which is rotated to the least-significant bit
  location". "The count is masked to [...] 6 bits if using 64-bit operand size". We leave all flags undefined. -/
  | rolCl (d : Reg)
  /-- `MOVZX r32, AH`: the second byte of `rax`, "zero extends the value". In 64-bit mode the rest of the 64-bit register is zero. "Flags Affected: None." -/
  | movzxAh (d : Reg)
  /-- `ADD r/m64, r64` and `SUB r/m64, r64` with a memory operand: "Adds the destination operand (first operand) and the source operand (second operand)
  and then stores the result in the destination operand." "Subtracts the second operand (source operand) from the first operand (destination operand)
  and stores the result in the destination operand." The flags of SUB are those of CMP. We leave those of ADD undefined. -/
  | addM (m : MemOp) (r : Reg) | subM (m : MemOp) (r : Reg)
  /-- `DEC r/m64` with a memory operand: "Subtracts 1 from the destination operand, while preserving the state of the CF flag." "The OF, SF, ZF, AF, and PF
  flags are set according to the result." -/
  | decM (m : MemOp)
  /-- `CMP r/m64, imm32` with a memory operand, as `cmpwi`. -/
  | cmpMi (m : MemOp) (n : BitVec 32)
  /-- `PREFETCHT0 m8`: "The PREFETCHh instruction is merely a hint and does not affect program behavior." It "does not cause [...] faults". -/
  | prefetcht0 (m : MemOp)
  /-- `MOVUPS xmm1, xmm2/m128` and `MOVUPS xmm2/m128, xmm1` with a memory operand: "Move unaligned packed single-precision floating-point", 128 bits as
  they are. "The memory operand may be unaligned on a 16-byte boundary without causing a general-protection exception (#GP) to be generated." -/
  | movupsLoad (d : XReg) (m : MemOp) | movupsStore (m : MemOp) (n : XReg)
  /-- `MOV r64, r/m64`, `ADD r64, r/m64` and `IMUL r64, r/m64` with a memory operand that is relative to the instruction pointer: 8 bytes at `o` in the variable
  `name`, whose address is `State.syms name`, as for Verified Garbage's `leaSym`. For IMUL, "the destination operand (the first operand) is multiplied by the
  source operand (second operand)", and "the intermediate product (twice the size of the input operand) is truncated and stored in the destination
  operand". We leave the flags of the last two undefined. -/
  | movSym (d : Reg) (name : String) (o : Nat) | addSym (d : Reg) (name : String) (o : Nat) | imulSym (d : Reg) (name : String) (o : Nat)
def vexec : VI → State → Option State
  | .vg i, s => exec i s
  | .bts d n, s => some ((s.setFlags none none none none).setReg d (s.gpr d ||| 1#64 <<< ((s.gpr n).toNat % 64)))
  | .movsx16 d m, s => (s.load16 (s.ea m)).map fun a => s.setReg d (a.signExtend 64)
  | .bzhi d n m, s => some ((s.setFlags none none none none).setReg d
      (let i := (s.gpr m).toNat % 256; if i < 64 then ((s.gpr n).setWidth i).setWidth 64 else s.gpr n))
  | .bextr d n m, s => some ((s.setFlags none none none none).setReg d
      (let c := (s.gpr m).toNat; ((s.gpr n >>> (c % 256)).setWidth (c / 256 % 256)).setWidth 64))
  | .rolCl d, s => some ((s.setFlags none none none none).setReg d ((s.gpr d).rotateLeft ((s.gpr .rcx).toNat % 64)))
  | .movzxAh d, s => some (s.setReg d ((s.gpr .rax >>> 8).setWidth 8 |>.setWidth 64))
  | .addM m r, s => (s.load64 (s.ea m)).bind fun a => (s.setFlags none none none none).store64 (s.ea m) (a + s.gpr r)
  | .subM m r, s => (s.load64 (s.ea m)).bind fun a => (cmpFlags s a (s.gpr r)).store64 (s.ea m) (a - s.gpr r)
  | .decM m, s => (s.load64 (s.ea m)).bind fun a => (s.setFlags s.cf (some (subOverflow a 1 (a - 1))) (some (a - 1 == 0)) (some (a - 1).msb)).store64 (s.ea m) (a - 1)
  | .cmpMi m n, s => (s.load64 (s.ea m)).map fun a => cmpFlags s a (n.signExtend 64)
  | .prefetcht0 _, s => some s
  | .movupsLoad d m, s => (s.load128 (s.ea m)).map fun v => s.setXmm d v
  | .movupsStore m n, s => s.store128 (s.ea m) (s.xmm n)
  | .movSym d x o, s => (s.load64 (s.syms x + BitVec.ofNat 64 o)).map fun a => s.setReg d a
  | .addSym d x o, s => (s.load64 (s.syms x + BitVec.ofNat 64 o)).map fun a => (s.setFlags none none none none).setReg d (s.gpr d + a)
  | .imulSym d x o, s => (s.load64 (s.syms x + BitVec.ofNat 64 o)).map fun a => (s.setFlags none none none none).setReg d (s.gpr d * a)
  | .cmpwi a n, s => some (cmpFlags s ((s.gpr a).setWidth 16) (n.signExtend 16))

/-- Verified Garbage's conditions, and two that it lacks: `JS` and `JNS`, "Jump short if sign (SF=1)" and "if not sign (SF=0)". -/
inductive VC | vg (c : X86_64.Cond) | s | ns
def veval : VC → State → Option Bool
  | .vg c, s => eval c s | .s, s => s.sf | .ns, s => s.sf.map (!·)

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
def ctrans : Asm.Cond → Option VC
  | .e => some (.vg .e) | .ne => some (.vg .ne) | .b => some (.vg .b) | .ae => some (.vg .ae) | .a => some (.vg .a) | .be => some (.vg .be)
  | .lt => some (.vg .l) | .ge => some (.vg .ge) | .gt => some (.vg .g) | .le => some (.vg .le) | .s => some .s | .ns => some .ns | .bit0 .. | .nz _ => none
/-- What the instruction is, in a function whose arguments are where `L` says. -/
def trans (L : Lay) : I → Option VI
  | .mov d (.i n) => do if n < 18446744073709551616 then some (.vg (.movImm64 (← reg d) (BitVec.ofNat 64 n))) else none
  | .mov d (.r n) => match slot d with
    | some i => do if i < L.slots then some (.vg (.store (slotOp L i) (← reg n))) else none
    | none => do some (.vg (.mov (← reg d) (← src L (.r n))))
  | .zero d => do some (.vg (.alu .xor (← reg d) (.reg (← reg d))))
  | .lea d a => do some (.vg (.lea (← reg d) (← adr a)))
  | .add d n x => if d = n then match slot d, x with
    | some i, .r q => do if i < L.slots then some (.addM (slotOp L i) (← reg q)) else none
    | _, x => do some (.vg (.alu .add (← reg d) (← src L x))) else none
  | .decs d => match slot d with
    | some i => if i < L.slots then some (.decM (slotOp L i)) else none
    | none => do some (.vg (.dec (← reg d)))
  | .neg d n => do if d = n then some (.vg (.neg (← reg d))) else none
  | .ubfx d n k w => do if k = 0 ∧ w = 8 then some (.vg (.movzx8r (← reg d) (← reg n))) else if k = 8 ∧ w = 8 ∧ n = .ax then some (.movzxAh (← reg d)) else none
  | .bextr d n m => do some (.bextr (← reg d) (← reg n) (← reg m))
  | .rolv d n m => do if d = n ∧ m = .cx then some (.rolCl (← reg d)) else none
  | .rol d n k => do if d = n ∧ 1 ≤ k ∧ k ≤ 63 then some (.vg (.shift .rol (← reg d) k)) else none
  | .glob d o => do some (.movSym (← reg d) (← L.glob) o)
  | .addg d o => do some (.addSym (← reg d) (← L.glob) o)
  | .mulg d o => do some (.imulSym (← reg d) (← L.glob) o)
  | .suba d i => do if i < L.args then some (.vg (.alu .sub (← reg d) (.mem (spOp (L.sp + 8 * i))))) else none
  | .ld8 d a => do some (.vg (.movLow8 (← reg d) (← adr a)))
  | .cmpm a n => do if n < 2147483648 then some (.cmpMi (← adr a) (BitVec.ofNat 32 n)) else none
  | .prefetch a => do some (.prefetcht0 (← adr a))
  | .addst a r => do some (.addM (← adr a) (← reg r))
  | .subst a r => do some (.subM (← adr a) (← reg r))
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
  | .bzhi d n m => do some (.bzhi (← reg d) (← reg n) (← reg m))
  | .csel c d n m => do match ← ctrans c with
    | .vg c => if d = m then some (.vg (.cmov c (← reg d) (.reg (← reg n)))) else none
    | _ => none
  | .bts d n => do some (.bts (← reg d) (← reg n))
  | .ctz d n => do some (.vg (.bitScan .tzcnt (← reg d) (← reg n)))
  | .bsr d n => do some (.vg (.bitScan .bsr (← reg d) (← reg n)))
  | .cmp a x => match slot a, x with
    | some i, .i n => if i < L.slots ∧ n < 2147483648 then some (.cmpMi (slotOp L i) (BitVec.ofNat 32 n)) else none
    | _, x => do some (.vg (.alu .cmp (← reg a) (← src L x)))
  | .cmpw a n => do if ((BitVec.ofNat 8 n).signExtend 16).toNat = n then some (.cmpwi (← reg a) (BitVec.ofNat 8 n)) else none
  | .tst a => do some (.vg (.alu .test (← reg a) (.reg (← reg a))))
  | .ld 1 d a => do some (.vg (.movzx8 (← reg d) (← adr a)))
  | .ld 2 d a => do some (.vg (.movzx16 (← reg d) (← adr a)))
  | .ld 4 d a => do some (.vg (.mov32 (← reg d) (.mem (← adr a))))
  | .ld 8 d a => do some (.vg (.mov (← reg d) (.mem (← adr a))))
  | .ld 16 d a => do some (.movupsLoad (← vreg d) (← adr a))
  | .ldsw d a => do some (.movsx16 (← reg d) (← adr a))
  | .st 1 a n => do some (.vg (.store8 (← adr a) (← reg n)))
  | .st 2 a n => do some (.vg (.store16 (← adr a) (← reg n)))
  | .st 4 a n => do some (.vg (.store32 (← adr a) (← reg n)))
  | .st 8 a n => do some (.vg (.store (← adr a) (← reg n)))
  | .st 16 a n => do some (.movupsStore (← adr a) (← vreg n))
  | .arg d i => do if i < L.args then some (.vg (.mov (← reg d) (.mem (spOp (L.sp + 8 * i))))) else none
  | .ret (.i n) => if n < 2147483648 ∧ L.res = 8 then some (.vg (.storeImm (spOp (L.sp + 8 * L.args)) (BitVec.ofNat 32 n))) else none
  | .retb (.i n) => if n < 256 ∧ L.res = 1 then some (.vg (.storeImm8 (spOp (L.sp + 8 * L.args)) (BitVec.ofNat 8 n))) else none
  | .ret (.r n) => do if L.res = 8 then some (.vg (.store (spOp (L.sp + 8 * L.args)) (← reg n))) else none
  | _ => none

/-- Every step is one instruction. -/
def one (L : Lay) (i : I) : Option (List VI) := (trans L i).map ([·])
/-- A listing in Verified Garbage's instructions. -/
def vcode {Lab : Type} (L : Lay) (code : Lab → List (Ln Lab)) (l : Lab) : List (Vn VI VC Lab) := trs (one L) ctrans (code l)
end Zstd.AMD64
