import Zstd.Spec.Huff
import Zstd.Huff.Fn
import Zstd.Spec.Call
/-! What the single-stream loops of huff0, `decompress1x_…main_loop_…(ctx *decompress1xContext)`, are given and what they promise, the same for all
nine. **Trusted**: the theorems, `Zstd.AMD64.decompress1x_vg` and `Zstd.ARM64.decompress1x_vg`, say that `Pre` leads to `Post`. -/
namespace Zstd.Huff1
open VG Zstd.Huff

/-- The argument, the pointers in it, the sizes of the stream and of the output, the table, and where Go's bit reader is: at byte `o` of the stream,
with `c` bits of the 8 bytes there consumed. -/
structure Given where
  (ctx br tbl out src : Addr)
  (n cap : Nat)
  T : Table
  (o c : Nat)
variable (g : Given)

/-- What a loop may read, with its argument at `P`. -/
def Given.rd (P : Addr) : List Region := [⟨P, 8⟩, ⟨g.tbl, 2 * 2 ^ g.T.L⟩, ⟨g.src, g.n⟩]
/-- What it may write, and read. `Post` says which of these bytes it leaves as they were. -/
def Given.wr : List Region := [⟨g.ctx, 64⟩, ⟨g.br, 48⟩, ⟨g.out, g.cap⟩]
/-- The stream as a number, and the bit of it that Go's reader is at. -/
def Given.N (mem : Mem) : Nat := (mem.read g.src g.n).toNat
def Given.p : Nat := 8 * g.o + 64 - g.c

structure Pre (z : Z) (P : Addr) (mem : Mem) : Prop where
  /-- Go's `ReadTable` makes such a table. -/
  valid : g.T.Valid
  /-- Go picks the loop by the length of the longest code. -/
  log : g.T.L ≤ z.log
  arg : mem.readW P 64 = g.ctx
  ptrs : mem.readW g.ctx 64 = g.br ∧ mem.readW (g.ctx + 16) 64 = g.out ∧ mem.readW (g.ctx + 32) 64 = g.tbl ∧ mem.readW (g.ctx + 48) 64 = g.src ∧
    mem.readW (g.ctx + 56) 64 = g.src + BitVec.ofNat 64 g.o ∧ mem.readW g.br 64 = g.src
  peekBits : (mem (g.ctx + 8)).toNat = 64 - g.T.L
  outCap : (mem.readW (g.ctx + 24) 64).toNat = g.cap
  /-- Go's bit reader: `value` is the 8 bytes at its place, shifted by the bits consumed, of which `prepareForAsm` leaves at most 7. -/
  value : mem.readW (g.br + 32) 64 = mem.readW (g.src + BitVec.ofNat 64 g.o) 64 <<< g.c
  bitsRead : (mem (g.br + 40)).toNat = g.c
  place : g.o + 8 ≤ g.n ∧ g.c ≤ 7
  table : ∀ x, x < 2 ^ g.T.L → (mem.readW (g.tbl + BitVec.ofNat 64 (2 * x)) 16).toNat = g.T.entry x
  places : Places (g.rd P) g.wr

/-- What a loop leaves after `k` symbols, with the reader at byte `o` and `c` bits consumed there. `mem` is the memory before, and `mem'` after. -/
structure Left (z : Z) (mem mem' : Mem) (k o c : Nat) : Prop where
  /-- The output is the next `k` symbols of the stream. -/
  out : k ≤ g.cap ∧ ∀ i, i < k → mem' (g.out + BitVec.ofNat 64 i) = BitVec.ofNat 8 (sym g.T (g.N mem) g.p i)
  decoded : (mem'.readW (g.ctx + 40) 64).toNat = k
  /-- The bit reader is just behind them, in the form that `Pre` has, so Go can decode the rest. -/
  at' : 8 * o + 64 - c = pos g.T (g.N mem) g.p k ∧ o + 8 ≤ g.n ∧ c ≤ 7
  off : (mem'.readW (g.br + 24) 64).toNat = o
  value : mem'.readW (g.br + 32) 64 = mem.readW (g.src + BitVec.ofNat 64 o) 64 <<< c
  bitsRead : (mem' (g.br + 40)).toNat = c
  /-- It does not stop early: there is no room for another round, or fewer than 8 bytes are left below the reader. -/
  stop : g.cap - k < 2 ^ z.sh ∨ o < 8
  /-- Nothing else changes. -/
  same : ∀ a, ¬ InRegions [⟨g.out, k⟩, ⟨g.ctx + 40, 8⟩, ⟨g.br + 24, 17⟩] a 1 → mem' a = mem a
def Post (z : Z) (mem mem' : Mem) : Prop := ∃ k o c, Left g z mem mem' k o c
end Zstd.Huff1
