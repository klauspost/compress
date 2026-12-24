import Zstd.Spec.Huff
import Zstd.Huff.Fn
import Zstd.Spec.Call
/-! What the four-stream loops of huff0, `decompress4x_…main_loop_…(ctx *decompress4xContext)`, are given and what they promise, the same for all
nine. **Trusted**: the theorems, `Zstd.AMD64.decompress4x_vg` and `Zstd.ARM64.decompress4x_vg`, say that `Pre` leads to `Post`. -/
namespace Zstd.Huff4
open VG Zstd.Huff

/-- The argument, the pointers in it, the sizes of the input and of the output, how far apart the streams write, how much each may write, the table, and
for each stream: where Go's slice of it begins in the input, and where Go's bit reader is, at byte `o` of the input with `c` bits of the 8 bytes there
consumed. All four streams are in one input, and a window may reach below the start of its stream, but not below the input. -/
structure Given where
  (ctx br tbl out src : Addr)
  (n cap every limit : Nat)
  T : Table
  (st o c : S → Nat)
variable (g : Given)

/-- The amd64 functions keep five values in their stack frame, and the arm64 ones keep them in registers. -/
def frame : V → Nat × Nat | .arm64 => (72, 0) | _ => (56, 5)
/-- What a loop may read, with its argument at `P`. -/
def Given.rd (P : Addr) : List Region := [⟨P, 8⟩, ⟨g.tbl, 2 * 2 ^ g.T.L⟩, ⟨g.src, g.n⟩]
/-- What it may write, and read. `Post` says which of these bytes it leaves as they were. -/
def Given.wr (v : V) (P : Addr) : List Region := [⟨g.ctx, 96⟩, ⟨g.br, 192⟩, ⟨g.out, g.cap⟩] ++ stack (frame v) P
/-- The input as a number, and the bit of it that Go's reader of a stream is at. -/
def Given.N (mem : Mem) : Nat := (mem.read g.src g.n).toNat
def Given.p (i : S) : Nat := 8 * g.o i + 64 - g.c i
/-- A place in the bit reader of stream `i`, in the array of four, and in the output of stream `i`. -/
def Given.rdr (i : S) (d : Nat) : Addr := g.br + BitVec.ofNat 64 (48 * i.n + d)
def Given.dst (i : S) (d : Nat) : Addr := g.out + BitVec.ofNat 64 (g.every * i.n + d)

structure Pre (z : Z) (v : V) (P : Addr) (mem : Mem) : Prop where
  /-- Go's `ReadTable` makes such a table. -/
  valid : g.T.Valid
  /-- Go picks the loop by the length of the longest code. -/
  log : g.T.L ≤ z.log
  arg : mem.readW P 64 = g.ctx
  ptrs : mem.readW g.ctx 64 = g.br ∧ mem.readW (g.ctx + 16) 64 = g.out ∧ mem.readW (g.ctx + 32) 64 = g.tbl ∧
    mem.readW (g.ctx + 48) 64 = g.out + BitVec.ofNat 64 g.limit ∧ mem.readW (g.ctx + 56) 64 = g.src
  peekBits : (mem (g.ctx + 8)).toNat = 64 - g.T.L
  dstEvery : (mem.readW (g.ctx + 24) 64).toNat = g.every
  ip : ∀ i : S, mem.readW (g.ctx + BitVec.ofNat 64 (64 + 8 * i.n)) 64 = g.src + BitVec.ofNat 64 (g.o i)
  inp : ∀ i, mem.readW (g.rdr i 0) 64 = g.src + BitVec.ofNat 64 (g.st i)
  /-- Go's bit readers: `value` is the 8 bytes at the place, shifted by the bits consumed, of which `prepareForAsm` leaves at most 7. -/
  value : ∀ i, mem.readW (g.rdr i 32) 64 = mem.readW (g.src + BitVec.ofNat 64 (g.o i)) 64 <<< g.c i
  bitsRead : ∀ i, (mem (g.rdr i 40)).toNat = g.c i
  place : ∀ i, g.o i + 8 ≤ g.n ∧ g.c i ≤ 7 ∧ g.st i ≤ g.n
  /-- The streams do not write over each other, and the last one has room. Go's limit is less than this allows. -/
  room : g.limit ≤ g.every ∧ 3 * g.every + g.limit ≤ g.cap
  table : ∀ x, x < 2 ^ g.T.L → (mem.readW (g.tbl + BitVec.ofNat 64 (2 * x)) 16).toNat = g.T.entry x
  places : Places (g.rd P) (g.wr v P)

/-- What a loop leaves after `k` symbols of each stream, with the reader of stream `i` at byte `o i` and `c i` bits consumed there. `mem` is the memory
before, and `mem'` after. -/
structure Left (z : Z) (v : V) (P : Addr) (mem mem' : Mem) (k : Nat) (o c : S → Nat) : Prop where
  /-- The output of each stream is its next `k` symbols. -/
  out : k ≤ g.limit ∧ ∀ i j, j < k → mem' (g.dst i j) = BitVec.ofNat 8 (sym g.T (g.N mem) (g.p i) j)
  decoded : (mem'.readW (g.ctx + 40) 64).toNat = 4 * k
  /-- The bit readers are just behind them, so Go can decode the rest. -/
  at' : ∀ i, 8 * o i + 64 - c i = pos g.T (g.N mem) (g.p i) k ∧ o i + 8 ≤ g.n ∧ c i ≤ 7
  /-- They are in the form that Go's `restoreFromAsm` takes: the place counts from the start of the stream, and is negative below it, and `value` has a
  one bit, just below the bits that are left, that tells how many are consumed. -/
  off : ∀ i, mem'.readW (g.rdr i 24) 64 = BitVec.ofNat 64 (o i) - BitVec.ofNat 64 (g.st i)
  value : ∀ i, mem'.readW (g.rdr i 32) 64 = (mem.readW (g.src + BitVec.ofNat 64 (o i)) 64 ||| 1) <<< c i
  /-- It does not stop early: there is no room for another round, or fewer than 8 bytes are left below a reader. -/
  stop : g.limit - k < 2 ^ z.sh ∨ ∃ i, o i < 8
  /-- Nothing else changes. -/
  same : ∀ a, ¬ InRegions (⟨g.ctx + 40, 8⟩ :: stack (frame v) P ++ [S.s0, .s1, .s2, .s3].flatMap fun i => [⟨g.dst i 0, k⟩, ⟨g.rdr i 24, 16⟩]) a 1 → mem' a = mem a
def Post (z : Z) (v : V) (P : Addr) (mem mem' : Mem) : Prop := ∃ k o c, Left g z v P mem mem' k o c
end Zstd.Huff4
