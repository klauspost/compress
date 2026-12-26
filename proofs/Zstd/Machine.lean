/-! A small machine that runs the amd64 and the arm64 code of zstd's assembly functions. A means of proof only: the `Sim.lean` of each
architecture proves that every step here is what Verified Garbage's model of its instructions does.

A step is one instruction of either architecture, so it has the operands of both: amd64's `ADDQ` is an `add` whose first two registers are
the same. Registers have amd64's names and hold numbers below 2^64. `t1` to `t4` are only arm64's, and `bp` is only amd64's. `f0` to `f11` are the
slots of a function's stack frame on amd64. On arm64, where avo keeps most slots in registers, `f0` to `f7` are registers and `f8` to `f10` slots.
`v0` and `v1` are the vector registers that copy 16 bytes at a time, and hold numbers below 2^128.

Memory is in regions, one for each thing that a function gets a pointer to. Each has its own bytes, by address, and every load and store
says which region it is for: it has no step if its address is not inside, and a store to one region leaves the others as they are. That
is true of the real machine because the regions do not overlap, which `Link.lean` uses once, for all functions. check/gen.py works out the
regions. If it is wrong about one, there is no proof. The arguments and the result are apart from memory too.

A flag is `none` where the architectures leave it different, or where nothing reads it, and a branch on it has no step.

The layout follows the small machine of the proofs of lz4 (pierrec/lz4#353). -/
namespace Zstd.Asm

abbrev Byte := BitVec 8
notation "W32" => 4294967296
notation "W64" => 18446744073709551616

inductive Arch | amd64 | arm64

inductive R | ax | bx | cx | dx | si | di | r8 | r9 | r10 | r11 | r12 | r13 | r14 | r15 | t1 | t2 | t3 | t4
  | f0 | f1 | f2 | f3 | f4 | f5 | f6 | f7 | f8 | f9 | f10 | f11
  | bp | v0 | v1
  deriving DecidableEq
/-- The regions. What each is depends on the function. -/
inductive K | k0 | k1 | k2 | k3 | k4 | k5 | k6 | k7 | k8 | k9
  deriving DecidableEq
/-- A register or an immediate. -/
inductive Src | r (r : R) | i (n : Nat)
/-- What an index is multiplied by. -/
inductive Sc | x1 | x2 | x4 | x8
/-- `(d-n)(b)(x*s)`, in region `k`: of `d`, what is added, and `n`, what is subtracted, at least one is 0. -/
structure Adr where
  k : K
  b : R
  x : Option R
  (d n : Nat)
  s : Sc
/-- Conditions on the flags. `lt`, `ge`, `gt` and `le` take numbers as signed. `s` is that the result was negative, taken as signed. Two are only
arm64's, for branches, and no flags: that bit `k` of a register is 0, and that a register is not 0. -/
inductive Cond | e | ne | b | ae | a | be | lt | ge | gt | le | s | ns | bit0 (r : R) (k : Nat) | nz (r : R)

inductive I
  | mov (d : R) (s : Src)
  /-- `d := 0`, by `XORQ d, d`. -/
  | zero (d : R)
  | lea (d : R) (a : Adr)
  /-- Unless it says so, arithmetic leaves the flags undefined here. -/
  | add (d n : R) (s : Src) | sub (d n : R) (s : Src) | inc (d : R) | dec (d : R)
  /-- `d := n + m * 2^k` -/
  | adds (d n m : R) (k : Nat)
  | and (d n : R) (s : Src) | or (d n : R) (s : Src) | xor (d n : R) (s : Src)
  /-- `d := n - s`, which sets the flags as `cmp n s` does, and `d := d - [a]`, 8 bytes, which is only amd64's. -/
  | subs (d n : R) (s : Src) | subm (d : R) (a : Adr)
  /-- `d := d - 1`, which sets the flags of the result, and only amd64's: `d := d + [a]`, `[a] := [a] + s`, and `[a] := [a] - s`, which sets the
  sign flag. All are of 8 bytes. -/
  | decs (d : R) | addm (d : R) (a : Adr) | addst (a : Adr) (s : R) | subst (a : Adr) (s : R)
  | neg (d n : R)
  /-- `d := n * s` -/
  | mul (d n : R) (s : Src)
  /-- `d := n * 2^k` and `d := n / 2^k`. In `shlv` and `shrv`, `k` is `m` modulo 64. `shlx` and `shrx` are the same, and are only amd64's:
  they leave the flags as they are. -/
  | shl (d n : R) (k : Nat) | shr (d n : R) (k : Nat) | shlv (d n m : R) | shrv (d n m : R) | shlx (d n m : R) | shrx (d n m : R)
  /-- The sum of the low 32 bits, modulo 2^32, and the low 32 bits of `n` divided by `2^k`. -/
  | add32 (d n m : R) | shr32 (d n : R) (k : Nat)
  /-- `d := n`, without the bits that are set in `m`, which is only arm64's. -/
  | bic (d n m : R)
  /-- The low `m % 256` bits of `n`, which is only amd64's. -/
  | bzhi (d n m : R)
  /-- `w` bits of `n` from bit `k` on. In `bextr`, which is only amd64's, they are the low two bytes of `m`, `k` first. -/
  | ubfx (d n : R) (k w : Nat) | bextr (d n m : R)
  /-- `n`, with its bits moved up in a circle by `m % 64`, which is only amd64's. -/
  | rolv (d n m : R)
  /-- The same by a number `k`, and the exclusive or of `n` and `m`, which is first moved like that, or divided by `2^k`. Those are only arm64's. -/
  | rol (d n : R) (k : Nat) | xrol (d n m : R) (k : Nat) | xshr (d n m : R) (k : Nat)
  /-- `d := a + n * m`, which is only arm64's. -/
  | madd (d n m a : R)
  /-- `d` with the low byte of `n`, or with a byte of memory, as its low byte. -/
  | mov8 (d n : R) | ld8 (d : R) (a : Adr)
  /-- `d := n` if the condition holds, and else `d := m`. -/
  | csel (c : Cond) (d n m : R)
  /-- `d := n` if the condition holds, and else 0, which is only arm64's. -/
  | selz (c : Cond) (d n : R)
  /-- `d` with bit `n % 64` set. -/
  | bts (d n : R)
  /-- The place of the highest one bit of a number that is not 0, and how many zero bits are above it. -/
  | bsr (d n : R) | clz (d n : R)
  /-- How many zero bits are below the lowest one bit, or 64. On arm64 this is two instructions, `RBIT` and `CLZ`. -/
  | ctz (d n : R)
  /-- `cmp a s` sets the flags of `a - s`, `cmpw` those of the low 16 bits, and `tst a` those of `a - 0`. -/
  | cmp (a : R) (s : Src) | cmpw (a : R) (n : Nat) | tst (a : R)
  /-- The flags of `[a] - n`, 8 bytes, which is only amd64's. -/
  | cmpm (a : Adr) (n : Nat)
  /-- `w` bytes, little-endian, zero-extended. `ldsw` is 2 bytes, sign-extended. -/
  | ld (w : Nat) (d : R) (a : Adr) | ldsw (d : R) (a : Adr) | st (w : Nat) (a : Adr) (s : R)
  /-- Two loads or stores of 16 bytes, one behind the other, which are one instruction on arm64 and only used there. -/
  | ldp (d e : R) (a : Adr) | stp (a : Adr) (d e : R)
  /-- The same with 8 bytes each. `ldpp` and `ldi` load from `[b]`, 8 bytes twice and `w` bytes, and then add to `b` how many bytes that was. All are only arm64's. -/
  | ldp8 (d e : R) (a : Adr) | stp8 (a : Adr) (d e : R) | ldpp (d e : R) (k : K) (b : R) | ldi (w : Nat) (d : R) (k : K) (b : R)
  /-- 8 bytes at `o` in the variable of Go's that the function names, which is region `k9`: a load; two, one behind the other, which are only arm64's; and
  `d := d + [o]` and `d := d * [o]`, which are only amd64's. -/
  | glob (d : R) (o : Nat) | globp (d e : R) (o : Nat) | addg (d : R) (o : Nat) | mulg (d : R) (o : Nat)
  /-- A hint, which does nothing. -/
  | prefetch (a : Adr)
  /-- Loads the argument at `8 * i` bytes, and stores the result, of 8 bytes or 1. -/
  | arg (d : R) (i : Nat) | ret (s : Src) | retb (s : Src)
  /-- Loads that argument and the next, which is only arm64's, and `d := d - ` that argument, which is only amd64's. -/
  | argp (d e : R) (i : Nat) | suba (d : R) (i : Nat)

inductive Ln (Lab : Type) | i (i : I) | jcc (c : Cond) (l : Lab) | jmp (l : Lab) | ret

/-- What does not change: where each region begins and how many bytes it has, whether it may be written, and the arguments. -/
structure World where
  base : K → Nat
  len : K → Nat
  wr : K → Bool
  arg : Nat → Nat

structure St where
  (ax bx cx dx si di r8 r9 r10 r11 r12 r13 r14 r15 t1 t2 t3 t4 f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 bp v0 v1 : Nat)
  (zf cf : Option Bool)
  /-- Whether the first operand of a compare was less, both taken as signed. -/
  lf : Option Bool
  /-- Whether the result was negative, taken as signed. -/
  sf : Option Bool
  /-- The bytes of each region, by address. -/
  (m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 : Nat → Byte)
  /-- The result's slot. -/
  rt : Nat

namespace St
@[reducible] def get (s : St) : R → Nat
  | .ax => s.ax | .bx => s.bx | .cx => s.cx | .dx => s.dx | .si => s.si | .di => s.di
  | .r8 => s.r8 | .r9 => s.r9 | .r10 => s.r10 | .r11 => s.r11 | .r12 => s.r12 | .r13 => s.r13
  | .r14 => s.r14 | .r15 => s.r15 | .t1 => s.t1 | .t2 => s.t2 | .t3 => s.t3 | .t4 => s.t4
  | .f0 => s.f0 | .f1 => s.f1 | .f2 => s.f2 | .f3 => s.f3 | .f4 => s.f4 | .f5 => s.f5
  | .f6 => s.f6 | .f7 => s.f7 | .f8 => s.f8 | .f9 => s.f9 | .f10 => s.f10 | .f11 => s.f11
  | .bp => s.bp | .v0 => s.v0 | .v1 => s.v1
@[reducible] def set (s : St) (r : R) (v : Nat) : St := match r with
  | .ax => { s with ax := v } | .bx => { s with bx := v } | .cx => { s with cx := v } | .dx => { s with dx := v } | .si => { s with si := v } | .di => { s with di := v }
  | .r8 => { s with r8 := v } | .r9 => { s with r9 := v } | .r10 => { s with r10 := v } | .r11 => { s with r11 := v } | .r12 => { s with r12 := v } | .r13 => { s with r13 := v }
  | .r14 => { s with r14 := v } | .r15 => { s with r15 := v } | .t1 => { s with t1 := v } | .t2 => { s with t2 := v } | .t3 => { s with t3 := v } | .t4 => { s with t4 := v }
  | .f0 => { s with f0 := v } | .f1 => { s with f1 := v } | .f2 => { s with f2 := v } | .f3 => { s with f3 := v } | .f4 => { s with f4 := v } | .f5 => { s with f5 := v }
  | .f6 => { s with f6 := v } | .f7 => { s with f7 := v } | .f8 => { s with f8 := v } | .f9 => { s with f9 := v } | .f10 => { s with f10 := v } | .f11 => { s with f11 := v }
  | .bp => { s with bp := v } | .v0 => { s with v0 := v } | .v1 => { s with v1 := v }
@[reducible] def mem (s : St) : K → Nat → Byte
  | .k0 => s.m0 | .k1 => s.m1 | .k2 => s.m2 | .k3 => s.m3 | .k4 => s.m4 | .k5 => s.m5 | .k6 => s.m6 | .k7 => s.m7
  | .k8 => s.m8 | .k9 => s.m9
@[reducible] def setm (s : St) (k : K) (m : Nat → Byte) : St := match k with
  | .k0 => { s with m0 := m } | .k1 => { s with m1 := m } | .k2 => { s with m2 := m } | .k3 => { s with m3 := m }
  | .k4 => { s with m4 := m } | .k5 => { s with m5 := m } | .k6 => { s with m6 := m } | .k7 => { s with m7 := m }
  | .k8 => { s with m8 := m } | .k9 => { s with m9 := m }
@[reducible] def src (s : St) : Src → Nat | .r r => s.get r | .i n => n
@[reducible] def fls (s : St) (z c l n : Option Bool) : St := { s with zf := z, cf := c, lf := l, sf := n }
@[reducible] def fl (s : St) (z c l : Option Bool) : St := s.fls z c l none
@[reducible] def idx (s : St) : Option R → Nat | some r => s.get r | none => 0
@[reducible] def _root_.Zstd.Asm.Sc.mul : Sc → Nat → Nat | .x1, v => v | .x2, v => v * 2 | .x4, v => v * 4 | .x8, v => v * 8
/-- Effective address, modulo 2^64. -/
@[reducible] def ea (s : St) (a : Adr) : Nat := ((((s.get a.b + a.s.mul (s.idx a.x) + a.d : Nat) : Int) - (a.n : Nat)) % W64).toNat
end St

/-- Whether `a` is less than `b`, both signed. -/
@[irreducible] def slt (a b : Nat) : Bool := decide ((a + 9223372036854775808) % W64 < (b + 9223372036854775808) % W64)
/-- Whether a number of 64 bits is negative, taken as signed. -/
@[irreducible] def isNeg (v : Nat) : Bool := decide (9223372036854775808 ≤ v)
/-- The little-endian number in `w` bytes at `a`. -/
def le (m : Nat → Byte) (a : Nat) : Nat → Nat
  | 0 => 0
  | w + 1 => (m a).toNat + 256 * le m (a + 1) w
theorem le_zero (m : Nat → Byte) (a : Nat) : le m a 0 = 0 := rfl
theorem le_succ (m : Nat → Byte) (a w : Nat) : le m a (w + 1) = (m a).toNat + 256 * le m (a + 1) w := rfl
-- Otherwise Lean takes the bytes of each load apart whenever it compares two numbers.
attribute [irreducible] le
def byteOf (v j : Nat) : Byte := BitVec.ofNat 8 (v / 256 ^ j)
/-- Memory after storing bytes `0 … w-1` of `v` at `a`. -/
@[irreducible] def put (m : Nat → Byte) (a w : Nat) (v : Nat → Byte) : Nat → Byte :=
  fun i => if a ≤ i ∧ i < a + w then v (i - a) else m i
/-- A number of 16 bits, sign-extended to 64. -/
@[irreducible] def sx16 (v : Nat) : Nat := if v < 32768 then v else v + 18446744073709486080
/-- `v`, a number of 64 bits, with its bits moved up in a circle by `k`, which is below 64. -/
@[irreducible] def rol (v k : Nat) : Nat := ((BitVec.ofNat 64 v).rotateLeft k).toNat
@[irreducible] def clz (v : Nat) : Nat := if v = 0 then 64 else 63 - v.log2
@[irreducible] def ctz (v : Nat) : Nat := (BitVec.ofNat 64 v).ctz.toNat

/-- Whether a condition holds, if the flags say so. -/
@[reducible] def holds (s : St) : Cond → Option Bool
  | .e => s.zf | .ne => s.zf.map (!·) | .b => s.cf | .ae => s.cf.map (!·)
  | .be => s.cf.bind fun c => s.zf.map (c || ·) | .a => s.cf.bind fun c => s.zf.map fun z => !(c || z)
  | .lt => s.lf | .ge => s.lf.map (!·)
  | .le => s.lf.bind fun l => s.zf.map (l || ·) | .gt => s.lf.bind fun l => s.zf.map fun z => !(l || z)
  | .s => s.sf | .ns => s.sf.map (!·)
  | .bit0 r k => some (decide (s.get r / 2 ^ k % 2 = 0)) | .nz r => some (decide (s.get r ≠ 0))

/-- What an instruction does where it is allowed. -/
@[reducible] def next (W : World) (s : St) : I → St
  | .mov d x => s.set d (s.src x)
  | .zero d => (s.set d 0).fl none none none
  | .lea d a => s.set d (s.ea a)
  | .add d n x => (s.set d ((s.get n + s.src x) % W64)).fl none none none
  | .sub d n x => (s.set d ((((s.get n : Int) - s.src x) % W64).toNat)).fl none none none
  | .inc d => (s.set d ((s.get d + 1) % W64)).fl none none none
  | .dec d => (s.set d ((((s.get d : Int) - 1) % W64).toNat)).fl none none none
  | .adds d n m k => (s.set d ((s.get n + s.get m * 2 ^ k) % W64)).fl none none none
  | .and d n x => (s.set d (s.get n &&& s.src x)).fl none none none
  | .or d n x => (s.set d (s.get n ||| s.src x)).fl none none none
  | .xor d n x => (s.set d (s.get n ^^^ s.src x)).fl none none none
  | .shl d n k => (s.set d (s.get n * 2 ^ k % W64)).fl none none none
  | .shr d n k => (s.set d (s.get n / 2 ^ k)).fl none none none
  | .shlv d n m => (s.set d (s.get n * 2 ^ (s.get m % 64) % W64)).fl none none none
  | .shrv d n m => (s.set d (s.get n / 2 ^ (s.get m % 64))).fl none none none
  | .shlx d n m => s.set d (s.get n * 2 ^ (s.get m % 64) % W64)
  | .shrx d n m => s.set d (s.get n / 2 ^ (s.get m % 64))
  | .subs d n x => (s.set d ((((s.get n : Int) - s.src x) % W64).toNat)).fls (some (decide (s.get n = s.src x)))
      (some (decide (s.get n < s.src x))) (some (slt (s.get n) (s.src x))) (some (isNeg (((s.get n : Int) - s.src x) % W64).toNat))
  | .subm d a => (s.set d ((((s.get d : Int) - (le (s.mem a.k) (s.ea a) 8 : Nat)) % W64).toNat)).fl none none none
  | .decs d => (s.set d ((((s.get d : Int) - 1) % W64).toNat)).fls (some (decide ((((s.get d : Int) - 1) % W64).toNat = 0))) none none
      (some (isNeg (((s.get d : Int) - 1) % W64).toNat))
  | .addm d a => (s.set d ((s.get d + le (s.mem a.k) (s.ea a) 8) % W64)).fl none none none
  | .addst a r => (s.setm a.k (put (s.mem a.k) (s.ea a) 8 (byteOf ((le (s.mem a.k) (s.ea a) 8 + s.get r) % W64)))).fl none none none
  | .subst a r => (s.setm a.k (put (s.mem a.k) (s.ea a) 8 (byteOf (((le (s.mem a.k) (s.ea a) 8 : Nat) - (s.get r : Int)) % W64).toNat))).fls none none none
      (some (isNeg (((le (s.mem a.k) (s.ea a) 8 : Nat) - (s.get r : Int)) % W64).toNat))
  | .neg d n => (s.set d (((-(s.get n : Int)) % W64).toNat)).fl none none none
  | .mul d n x => (s.set d (s.get n * s.src x % W64)).fl none none none
  | .add32 d n m => (s.set d ((s.get n + s.get m) % W32)).fl none none none
  | .shr32 d n k => (s.set d (s.get n % W32 / 2 ^ k)).fl none none none
  | .bic d n m => (s.set d (s.get n &&& (18446744073709551615 - s.get m))).fl none none none
  | .bzhi d n m => (s.set d (if s.get m % 256 < 64 then s.get n % 2 ^ (s.get m % 256) else s.get n)).fl none none none
  | .ubfx d n k w => s.set d (s.get n / 2 ^ k % 2 ^ w)
  | .bextr d n m => (s.set d (s.get n / 2 ^ (s.get m % 256) % 2 ^ (s.get m / 256 % 256))).fl none none none
  | .rolv d n m => (s.set d (s.get n * 2 ^ (s.get m % 64) % W64 ||| s.get n / 2 ^ (64 - s.get m % 64))).fl none none none
  | .rol d n k => (s.set d (rol (s.get n) k)).fl none none none
  | .xrol d n m k => s.set d (s.get n ^^^ rol (s.get m) k)
  | .xshr d n m k => s.set d (s.get n ^^^ s.get m / 2 ^ k)
  | .madd d n m a => s.set d ((s.get a + s.get n * s.get m) % W64)
  | .selz c d n => s.set d (if holds s c = some true then s.get n else 0)
  | .mov8 d n => s.set d (s.get d / 256 * 256 + s.get n % 256)
  | .ld8 d a => s.set d (s.get d / 256 * 256 + le (s.mem a.k) (s.ea a) 1)
  | .csel c d n m => s.set d (if holds s c = some true then s.get n else s.get m)
  | .bts d n => (s.set d (s.get d ||| 2 ^ (s.get n % 64))).fl none none none
  | .bsr d n => (s.set d (s.get n).log2).fl none none none
  | .clz d n => s.set d (clz (s.get n))
  | .ctz d n => (s.set d (ctz (s.get n))).fl none none none
  | .cmp a x => s.fl (some (decide (s.get a = s.src x))) (some (decide (s.get a < s.src x))) (some (slt (s.get a) (s.src x)))
  | .cmpw a n => s.fl (some (decide (s.get a % 65536 = n))) none none
  | .tst a => s.fl (some (decide (s.get a = 0))) none (some (slt (s.get a) 0))
  | .cmpm a n => s.fl (some (decide (le (s.mem a.k) (s.ea a) 8 = n))) (some (decide (le (s.mem a.k) (s.ea a) 8 < n))) (some (slt (le (s.mem a.k) (s.ea a) 8) n))
  | .ld w d a => s.set d (le (s.mem a.k) (s.ea a) w)
  | .ldsw d a => s.set d (sx16 (le (s.mem a.k) (s.ea a) 2))
  | .st w a r => s.setm a.k (put (s.mem a.k) (s.ea a) w (byteOf (s.get r)))
  | .ldp d e a => (s.set d (le (s.mem a.k) (s.ea a) 16)).set e (le (s.mem a.k) (s.ea a + 16) 16)
  | .stp a d e => s.setm a.k (put (put (s.mem a.k) (s.ea a) 16 (byteOf (s.get d))) (s.ea a + 16) 16 (byteOf (s.get e)))
  | .ldp8 d e a => (s.set d (le (s.mem a.k) (s.ea a) 8)).set e (le (s.mem a.k) (s.ea a + 8) 8)
  | .stp8 a d e => s.setm a.k (put (put (s.mem a.k) (s.ea a) 8 (byteOf (s.get d))) (s.ea a + 8) 8 (byteOf (s.get e)))
  | .ldpp d e k b => ((s.set d (le (s.mem k) (s.get b) 8)).set e (le (s.mem k) (s.get b + 8) 8)).set b ((s.get b + 16) % W64)
  | .ldi w d k b => (s.set d (le (s.mem k) (s.get b) w)).set b ((s.get b + w) % W64)
  | .glob d o => s.set d (le s.m9 (W.base .k9 + o) 8)
  | .globp d e o => (s.set d (le s.m9 (W.base .k9 + o) 8)).set e (le s.m9 (W.base .k9 + o + 8) 8)
  | .addg d o => (s.set d ((s.get d + le s.m9 (W.base .k9 + o) 8) % W64)).fl none none none
  | .mulg d o => (s.set d (s.get d * le s.m9 (W.base .k9 + o) 8 % W64)).fl none none none
  | .prefetch _ => s
  | .arg d i => s.set d (W.arg i)
  | .argp d e i => (s.set d (W.arg i)).set e (W.arg (i + 1))
  | .suba d i => (s.set d ((((s.get d : Int) - W.arg i) % W64).toNat)).fl none none none
  | .ret x => { s with rt := s.src x }
  | .retb x => { s with rt := s.src x % 256 }

/-- `w` bytes at `a` are inside region `k`. -/
@[reducible] def Rd (W : World) (k : K) (a w : Nat) : Prop := W.base k ≤ a ∧ a + w ≤ W.base k + W.len k
@[reducible] def ok (W : World) (s : St) : I → Prop
  | .ld w _ a => Rd W a.k (s.ea a) w
  | .ldsw _ a => Rd W a.k (s.ea a) 2
  | .st w a _ => Rd W a.k (s.ea a) w ∧ W.wr a.k = true
  | .subm _ a | .addm _ a | .cmpm a _ => Rd W a.k (s.ea a) 8
  | .addst a _ | .subst a _ => Rd W a.k (s.ea a) 8 ∧ W.wr a.k = true
  | .ld8 _ a => Rd W a.k (s.ea a) 1
  | .ldp _ _ a => Rd W a.k (s.ea a) 32
  | .stp a _ _ => Rd W a.k (s.ea a) 32 ∧ W.wr a.k = true
  | .ldp8 _ _ a => Rd W a.k (s.ea a) 16
  | .stp8 a _ _ => Rd W a.k (s.ea a) 16 ∧ W.wr a.k = true
  | .ldpp _ _ k b => Rd W k (s.get b) 16
  | .ldi w _ k b => Rd W k (s.get b) w
  | .glob _ o | .addg _ o | .mulg _ o => Rd W .k9 (W.base .k9 + o) 8
  | .globp _ _ o => Rd W .k9 (W.base .k9 + o) 16
  | .csel c _ _ _ | .selz c _ _ => (holds s c).isSome = true
  | .bsr _ n => s.get n ≠ 0
  | _ => True

/-- Run from here, the code reaches `RET`, never having done what is not allowed, in a state for which `Q` holds. That
includes that it stops. -/
inductive Run {Lab : Type} (code : Lab → List (Ln Lab)) (W : World) (Q : St → Prop) : List (Ln Lab) → St → Prop
  | ret {s c} : Q s → Run code W Q (.ret :: c) s
  | i {s i c} : ok W s i → Run code W Q c (next W s i) → Run code W Q (.i i :: c) s
  | jmp {s l c} : Run code W Q (code l) s → Run code W Q (.jmp l :: c) s
  | taken {s k l c} : holds s k = some true → Run code W Q (code l) s → Run code W Q (.jcc k l :: c) s
  | not {s k l c} : holds s k = some false → Run code W Q c s → Run code W Q (.jcc k l :: c) s

end Zstd.Asm
