import Zstd.Link
import VerifiedGarbage.TCB.AArch64.Isa
/-! Verified Garbage's arm64 machine: its `State`, `exec` and `CondCode.holds`, unmodified. Trusted here: the instructions it does
not have (`VI`), from the Arm Architecture Reference Manual (DDI 0487, C6.2), and `trans`, which names the instructions of the steps of
`Zstd.Machine`. That the names are right is checked again by check/check.py, which compares them with the machine code. -/
namespace Zstd.ARM64
open Zstd.Asm
open VG hiding Byte
open VG.AArch64 hiding Cond

/-- Verified Garbage's instructions, and the ones it lacks. Each is written as GNU as has it. -/
inductive VI
  | vg (i : Instr)
  /-- `eor xd, xn, #imm`: EOR (immediate), 64-bit, of the bitmask that the fields encode, as for AND. -/
  | eorImm (d n : Reg) (bitN immr imms : Nat)
  /-- `ldrsh xt, [xn, xm, lsl #1]`: LDRSH (register), 64-bit. "Load register signed halfword (register) calculates an address from a base
  register value and an offset register value, loads a halfword from memory, sign-extends it, and writes it to a register." -/
  | ldrshR (t n m : Reg)
  /-- `ldrsh xt, [xn, #o]`: LDRSH (immediate), 64-bit, unsigned offset, which is a multiple of 2, below 8192. "Load register signed halfword
  (immediate) loads a halfword from memory, sign-extends it to 32 bits or 64 bits, and writes the result to a register. The address that is used
  for the load is calculated from a base register and an immediate offset." -/
  | ldrshU (t n : Reg) (o : Nat)
  /-- `prfm pldl1keep, [xn, #o]`: PRFM (immediate), an offset that is a multiple of 8, below 32768. "Prefetch memory (immediate) signals the memory
  system that data memory accesses from a specified address are likely to occur in the near future." It changes no register and no memory, and an
  address that cannot be read is no fault. -/
  | prfm (n : Reg) (o : Nat)
  /-- `neg xd, xm`: NEG (shifted register), "negates an optionally-shifted register value", which is SUB from the zero register. -/
  | neg (d m : Reg)
  /-- `strb wt, [sp, #o]`: STRB (immediate), unsigned offset, below 4096, from the stack pointer. "Store register byte (immediate) stores the least
  significant byte of a 32-bit register to memory." It faults if the stack pointer is no multiple of 16. As in Verified Garbage's model, we take it to be one, as
  the calling convention says. -/
  | strbSp (t : Reg) (o : Nat)
  /-- `ldp xt1, xt2, [xn], #o`: LDP, 64-bit, post-index: the load of Verified Garbage's `ldp` at `n`, then `n := n + o`. The three registers differ. -/
  | ldpPost (t1 t2 n : Reg) (o : Nat)
  /-- `ldp xt1, xt2, [sp, #o]`: Verified Garbage's `ldp` from the stack pointer, which is a multiple of 16, as for `strbSp`. -/
  | ldpSp (t1 t2 : Reg) (o : Nat)
  /-- `csel xd, xn, xzr, c`: CSEL with the zero register as the second source. -/
  | cselz (d n : Reg) (c : CondCode)
  /-- `adrp x27, a; add x27, x27, :lo12:a`, where `a` is `o` bytes into the variable `name`, whose address is `State.syms name`, as for Verified Garbage's
  `adrSym`; and `adrp x27, a; ldr xt, [x27, :lo12:a]`, which leaves the first address of a's page of 4096 bytes in `x27`. -/
  | adrSym (name : String) (o : Nat) | ldrSym (t : Reg) (name : String) (o : Nat)
/-- The register that Go's assembler keeps for itself, REGTMP. No register of the proof's machine is this one. -/
abbrev tmp : Reg := .x27
def vexec : VI → State → Option State
  | .vg i, s => exec i s
  | .eorImm d n b r i, s => if decodeBitMaskValid b r i then some (s.write .x d (s.read .x n ^^^ decodeBitMask b r i)) else none
  | .ldrshR t n m, s => (s.load (addrR s .h n m true) 2).map fun a => s.write .x t (a.signExtend 64)
  | .ldrshU t n o, s => if o % 2 = 0 ∧ o < 8192 then (s.load (s.gpr n + BitVec.ofNat 64 o) 2).map fun a => s.write .x t (a.signExtend 64) else none
  | .neg d m, s => some (s.write .x d (0 - s.read .x m))
  | .strbSp t o, s => if o < 4096 then s.store (s.sp + BitVec.ofNat 64 o) 1 ((s.read .x t).setWidth 8) else none
  | .ldpPost t1 t2 n o, s => if t1 ≠ t2 ∧ t1 ≠ n ∧ t2 ≠ n ∧ o % 8 = 0 ∧ o ≤ 504 then
      (s.load (s.gpr n) 8).bind fun a => (s.load (s.gpr n + 8) 8).map fun b => ((s.write .x t1 (a.setWidth 64)).write .x t2 (b.setWidth 64)).write .x n (s.gpr n + BitVec.ofNat 64 o)
    else none
  | .ldpSp t1 t2 o, s => if t1 ≠ t2 ∧ o % 8 = 0 ∧ o ≤ 504 then
      (s.load (s.sp + BitVec.ofNat 64 o) 8).bind fun a => (s.load (s.sp + BitVec.ofNat 64 o + 8) 8).map fun b => (s.write .x t1 (a.setWidth 64)).write .x t2 (b.setWidth 64)
    else none
  | .cselz d n c, s => some (s.write .x d (if c.holds s then s.read .x n else 0))
  | .adrSym x o, s => some (s.write .x tmp (s.syms x + BitVec.ofNat 64 o))
  | .ldrSym t x o, s => (s.load (s.syms x + BitVec.ofNat 64 o) 8).map fun a => (s.write .x tmp ((s.syms x + BitVec.ofNat 64 o) &&& ~~~4095)).write .x t (a.setWidth 64)
  | .prfm _ o, s => if o % 8 = 0 ∧ o < 32768 then some s else none

/-- A condition of `B.cond`, or that bit `k` of a register is zero, for `tbz xt, #k`: "Test bit and branch if zero"; or that a register is not, for `cbnz xt`:
"Compare and branch on nonzero". -/
inductive VC | c (c : CondCode) | tbz (r : Reg) (k : Nat) | cbnz (r : Reg)
def veval : VC → State → Option Bool
  | .c c, s => some (c.holds s) | .tbz r k, s => if k < 64 then some (!(s.gpr r).getLsbD k) else none | .cbnz r, s => some (decide (s.gpr r ≠ 0))

/-- `f8` to `f11` are slots, `v0` and `v1` vector registers, and `bp` is only amd64's. -/
def reg : R → Option Reg
  | .ax => some .x0 | .cx => some .x1 | .dx => some .x2 | .bx => some .x3 | .si => some .x5 | .di => some .x6 | .r8 => some .x7
  | .r9 => some .x8 | .r10 => some .x9 | .r11 => some .x10 | .r12 => some .x11 | .r13 => some .x12 | .r14 => some .x13
  | .r15 => some .x14 | .t1 => some .x15 | .t2 => some .x16 | .t3 => some .x4 | .t4 => some .x17
  | .f0 => some .x19 | .f1 => some .x20 | .f2 => some .x21 | .f3 => some .x22 | .f4 => some .x23 | .f5 => some .x24 | .f6 => some .x25 | .f7 => some .x26
  | .f8 | .f9 | .f10 | .f11 | .bp | .v0 | .v1 => none
/-- The vector registers. -/
def vreg : R → Option VReg | .v0 => some .v0 | .v1 => some .v1 | _ => none
/-- The slots, of which avo uses those at 24, 32 and 96 bytes above the stack pointer: where they are among the words from byte 24 on. -/
def slot : R → Option Nat | .f8 => some 0 | .f9 => some 1 | .f10 => some 9 | _ => none
/-- The offset of slot `i` from the stack pointer. -/
abbrev slotO (L : Lay) (i : Nat) : Nat := L.low + 8 * i

/-- How an access has its address: with an offset that is a multiple of its size, a second register, shifted, a small offset
below, or a small one above that is no multiple. -/
inductive Acc | u (o : Nat) | r (m : Reg) (k : Nat) | neg (o : Nat) | pos (o : Nat)
def Sc.log : Sc → Nat | .x1 => 0 | .x2 => 1 | .x4 => 2 | .x8 => 3
def acc (w : Nat) (a : Adr) : Option Acc := match a.x with
  | some x => if a.d = 0 ∧ a.n = 0 then (reg x).map (.r · (Sc.log a.s)) else none
  | none => if a.n = 0 ∧ a.d % w = 0 ∧ a.d < 4096 * w then some (.u a.d) else if a.d = 0 ∧ 1 ≤ a.n ∧ a.n ≤ 256 then some (.neg a.n) else if a.n = 0 ∧ a.d < 256 then some (.pos a.d) else none
/-- The sizes of a load or a store. -/
def msize : Nat → Option MemSize | 1 => some .b | 2 => some .h | 4 => some .w | 8 => some .x | _ => none
def ldI (w : Nat) (d n : Reg) : Acc → Option VI
  | .u o => match w with | 1 => some (.vg (.ldrb d n o)) | 2 => some (.vg (.ldrh d n o)) | 4 => some (.vg (.ldr .w d n o)) | 8 => some (.vg (.ldr .x d n o)) | _ => none
  | .r m k => (msize w).bind fun z => if k = 0 then some (.vg (.ldrR z d n m false)) else if k = z.log then some (.vg (.ldrR z d n m true)) else none
  | .neg o => (msize w).bind fun z => some (.vg (.ldur z d n (BitVec.ofInt 9 (-(o : Int)))))
  | .pos _ => none
def stI (w : Nat) (d n : Reg) : Acc → Option VI
  | .u o => match w with | 1 => some (.vg (.strb d n o)) | 2 => some (.vg (.strh d n o)) | 4 => some (.vg (.str .w d n o)) | 8 => some (.vg (.str .x d n o)) | _ => none
  | .r m k => (msize w).bind fun z => if k = 0 then some (.vg (.strR z d n m false)) else if k = z.log then some (.vg (.strR z d n m true)) else none
  | .neg o => (msize w).bind fun z => some (.vg (.stur z d n (BitVec.ofInt 9 (-(o : Int)))))
  | .pos _ => none
/-- The same for the vector registers, of 16 bytes. -/
def ldV (d : VReg) (n : Reg) : Acc → Option VI
  | .u o => some (.vg (.ldrq d n o)) | .neg o => some (.vg (.ldurq d n (BitVec.ofInt 9 (-(o : Int))))) | .pos o => some (.vg (.ldurq d n (BitVec.ofInt 9 o))) | .r .. => none
def stV (d : VReg) (n : Reg) : Acc → Option VI
  | .u o => some (.vg (.strq d n o)) | .neg o => some (.vg (.sturq d n (BitVec.ofInt 9 (-(o : Int))))) | .pos o => some (.vg (.sturq d n (BitVec.ofInt 9 o))) | .r .. => none

/-- The fields of a bitmask whose bits are in a row, and whether they encode it. -/
def rot (n : Nat) : Nat := (64 - (List.range 64).findIdx fun i => n.testBit i) % 64
def top (n : Nat) : Nat := (n / 2 ^ (List.range 64).findIdx fun i => n.testBit i).log2
def mask (n : Nat) : Bool := n < 18446744073709551616 ∧ decodeBitMaskValid 1 (rot n) (top n) = true ∧ decodeBitMask 1 (rot n) (top n) = BitVec.ofNat 64 n
/-- `d := n`, as Go's assembler does it: from the zero register; with ORR if the bits of `n` that are set are in a row; with MOVZ if `n` is small;
or, if it is negative and small, with MOVN. -/
def const (d : Reg) (n : Nat) : Option VI :=
  if n = 0 then some (.vg (.movZr d))
  else if mask n then some (.vg (.movBitmask d 1 (rot n) (top n)))
  else if n < 65536 then some (.vg (.movz .x d (BitVec.ofNat 16 n) 0))
  else if 18446744073709486080 ≤ n ∧ n < 18446744073709551616 then some (.vg (.movn .x d (BitVec.ofNat 16 (18446744073709551615 - n)) 0))
  else none

def cond : Asm.Cond → Option CondCode
  | .e => some .eq | .ne => some .ne | .b => some .lo | .ae => some .hs | .a => some .hi | .be => some .ls
  | .lt => some .lt | .ge => some .ge | .gt => some .gt | .le => some .le | .s => some .mi | .ns => some .pl | .bit0 .. | .nz _ => none
/-- The conditions of branches. -/
def ctrans : Asm.Cond → Option VC
  | .bit0 r k => do if k < 64 then some (.tbz (← reg r) k) else none
  | .nz r => do some (.cbnz (← reg r))
  | c => (cond c).map .c

/-- What the instruction is, in a function whose arguments are where `L` says. -/
def trans (L : Lay) : I → Option VI
  | .mov d (.r n) => match slot d, slot n with
    | some i, _ => do if i < L.slots ∧ slotO L i % 8 = 0 ∧ slotO L i < 32768 then some (.vg (.strSp (← reg n) (slotO L i))) else none
    | none, some i => do if i < L.slots ∧ slotO L i % 8 = 0 ∧ slotO L i < 32768 then some (.vg (.ldrSp (← reg d) (slotO L i))) else none
    | none, none => do some (.vg (.mov (← reg d) (← reg n)))
  | .neg d n => do some (.neg (← reg d) (← reg n))
  | .ubfx d n k w => do if 1 ≤ w ∧ k + w ≤ 64 then some (.vg (.ubfx (← reg d) (← reg n) k w)) else none
  | .mov8 d n => do some (.vg (.bfxil (← reg d) (← reg n) 0 8))
  | .prefetch a => do match ← acc 8 a with | .u o => some (.prfm (← reg a.b) o) | _ => none
  | .ldp d e a => do match ← acc 16 a with | .u o => if o ≤ 1008 ∧ d ≠ e then some (.vg (.ldpq (← vreg d) (← vreg e) (← reg a.b) o)) else none | _ => none
  | .stp a d e => do match ← acc 16 a with | .u o => if o ≤ 1008 then some (.vg (.stpq (← vreg d) (← vreg e) (← reg a.b) o)) else none | _ => none
  | .retb (.r n) => do if L.res = 1 ∧ L.sp + 8 * L.args < 4096 then some (.strbSp (← reg n) (L.sp + 8 * L.args)) else none
  | .mov d (.i n) => do const (← reg d) n
  | .add d n (.r m) => do some (.vg (.add .x (← reg d) (← reg n) (← reg m)))
  | .add d n (.i k) => do if k < 4096 then some (.vg (.addImm .x (← reg d) (← reg n) k)) else none
  | .adds d n m k => do if k < 64 then some (.vg (.addShift .lsl .x (← reg d) (← reg n) (← reg m) k)) else none
  | .sub d n (.r m) => do some (.vg (.sub .x (← reg d) (← reg n) (← reg m)))
  | .sub d n (.i k) => do if k < 4096 then some (.vg (.subImm .x (← reg d) (← reg n) k)) else none
  | .and d n (.r m) => do some (.vg (.logic .and .x (← reg d) (← reg n) (← reg m)))
  | .and d n (.i k) => do if mask k then some (.vg (.andImm (← reg d) (← reg n) 1 (rot k) (top k))) else none
  | .or d n (.r m) => do some (.vg (.logic .orr .x (← reg d) (← reg n) (← reg m)))
  | .or d n (.i k) => do if mask k then some (.vg (.orrImm (← reg d) (← reg n) 1 (rot k) (top k))) else none
  | .xor d n (.r m) => do some (.vg (.logic .eor .x (← reg d) (← reg n) (← reg m)))
  | .xor d n (.i k) => do if mask k then some (.eorImm (← reg d) (← reg n) 1 (rot k) (top k)) else none
  | .shl d n k => do if k < 64 then some (.vg (.lsl .x (← reg d) (← reg n) k)) else none
  | .shr d n k => do if k < 64 then some (.vg (.lsr .x (← reg d) (← reg n) k)) else none
  | .shlv d n m => do some (.vg (.shiftv .lsl .x (← reg d) (← reg n) (← reg m)))
  | .shrv d n m => do some (.vg (.shiftv .lsr .x (← reg d) (← reg n) (← reg m)))
  | .subs d n (.r m) => do some (.vg (.subs .x (← reg d) (← reg n) (← reg m)))
  | .subs d n (.i k) => do if k < 4096 then some (.vg (.subsImm (← reg d) (← reg n) k)) else none
  | .mul d n (.r m) => do some (.vg (.mul .x (← reg d) (← reg n) (← reg m)))
  | .add32 d n m => do some (.vg (.add .w (← reg d) (← reg n) (← reg m)))
  | .shr32 d n k => do if k < 32 then some (.vg (.lsr .w (← reg d) (← reg n) k)) else none
  | .bic d n m => do some (.vg (.bic .x (← reg d) (← reg n) (← reg m)))
  | .csel c d n m => do some (.vg (.cselc .x (← reg d) (← reg n) (← reg m) (← cond c)))
  | .selz c d n => do some (.cselz (← reg d) (← reg n) (← cond c))
  | .rol d n k => do if 1 ≤ k ∧ k < 64 then some (.vg (.ror .x (← reg d) (← reg n) (64 - k))) else none
  | .xrol d n m k => do if 1 ≤ k ∧ k < 64 then some (.vg (.logicRor .eor .x (← reg d) (← reg n) (← reg m) (64 - k))) else none
  | .xshr d n m k => do if k < 64 then some (.vg (.logicShift .eor .lsr .x (← reg d) (← reg n) (← reg m) k)) else none
  | .madd d n m a => do some (.vg (.madd .x (← reg d) (← reg n) (← reg m) (← reg a)))
  | .ldp8 d e a => do match ← acc 8 a with | .u o => if o ≤ 504 ∧ d ≠ e then some (.vg (.ldp (← reg d) (← reg e) (← reg a.b) o)) else none | _ => none
  | .stp8 a d e => do match ← acc 8 a with | .u o => if o ≤ 504 then some (.vg (.stp (← reg d) (← reg e) (← reg a.b) o)) else none | _ => none
  | .ldpp d e _ b => do if d ≠ e ∧ d ≠ b ∧ e ≠ b then some (.ldpPost (← reg d) (← reg e) (← reg b) 16) else none
  | .ldi w d _ b => do if d ≠ b then some (.vg (.ldrPost (← msize w) (← reg d) (← reg b) w)) else none
  | .glob d o => do some (.ldrSym (← reg d) (← L.glob) o)
  | .argp d e i => do if d ≠ e ∧ i + 1 < L.args ∧ L.sp + 8 * i ≤ 504 then some (.ldpSp (← reg d) (← reg e) (L.sp + 8 * i)) else none
  | .clz d n => do some (.vg (.clz .x (← reg d) (← reg n)))
  | .cmp a (.r b) => do some (.vg (.cmp (← reg a) (← reg b)))
  | .cmp a (.i k) => do if k < 4096 then some (.vg (.cmpImm (← reg a) k)) else none
  | .tst a => do some (.vg (.tst .x (← reg a) (← reg a)))
  | .ld 16 d a => do ldV (← vreg d) (← reg a.b) (← acc 16 a)
  | .st 16 a n => do stV (← vreg n) (← reg a.b) (← acc 16 a)
  | .ld w d a => do ldI w (← reg d) (← reg a.b) (← acc w a)
  | .st w a n => do stI w (← reg n) (← reg a.b) (← acc w a)
  | .ldsw d a => do match ← acc 2 a with | .r m 1 => some (.ldrshR (← reg d) (← reg a.b) m) | .u o => some (.ldrshU (← reg d) (← reg a.b) o) | _ => none
  | .arg d i => do if i < L.args then some (.vg (.ldrSp (← reg d) (L.sp + 8 * i))) else none
  | .ret (.r n) => do if L.res = 8 then some (.vg (.strSp (← reg n) (L.sp + 8 * L.args))) else none
  | _ => none
/-- An offset that a load or a store cannot hold, of which Go's assembler adds a small part first. -/
def far (w : Nat) (a : Adr) : Bool := 1 ≤ w ∧ a.x.isNone ∧ a.n = 0 ∧ 4096 * w ≤ a.d ∧ a.d < 4095 * w + 4096
/-- What the instructions of a step are: one, but for an offset that no instruction holds. -/
def multi (L : Lay) : I → Option (List VI)
  | .ld w d a => if far w a then do some [.vg (.addImm .x tmp (← reg a.b) (a.d - 4095 * w)), ← ldI w (← reg d) tmp (.u (4095 * w))]
    else (trans L (.ld w d a)).map ([·])
  | .cmp a (.i n) => if n < 4096 then (trans L (.cmp a (.i n))).map ([·]) else do
      if n < 4294967296 ∧ 65536 ≤ n then some [.vg (.movz .x tmp (BitVec.ofNat 16 n) 0), .vg (.movk .x tmp (BitVec.ofNat 16 (n / 65536)) 1), .vg (.cmp (← reg a) tmp)] else none
  | .ctz d n => (reg d).bind fun q => do some [.vg (.rbit .x q (← reg n)), .vg (.clz .x q q)]
  | .globp d e o => do if d ≠ e then some [.adrSym (← L.glob) o, .vg (.ldp (← reg d) (← reg e) tmp 0)] else none
  | i => (trans L i).map ([·])
/-- A listing in Verified Garbage's instructions. -/
def vcode {Lab : Type} (L : Lay) (code : Lab → List (Ln Lab)) (l : Lab) : List (Vn VI VC Lab) := trs (multi L) ctrans (code l)
end Zstd.ARM64
