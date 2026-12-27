import Zstd.TCB.Call
import Zstd.TCB.Enc
import Zstd.TCB.Huff
import Zstd.TCB.Seq
import Zstd.TCB.Variants
set_option autoImplicit false
/-! Where the things are that each function is given, and what it may read and write: `rd` and `wr`, with its arguments at `P`. A function whose name begins with `buildDtable`
has them in `Zstd.Fse`, `decompress1x` in `Zstd.Huff1`, `decompress4x` in `Zstd.Huff4`, `encodeSeqs` in `Zstd.Enc`, `sequenceDecs_decode_` in `Zstd.Dec`,
`sequenceDecs_executeSimple` in `Zstd.Exe`, and `sequenceDecs_decodeSync` in `Zstd.Sync`. `Contract.lean` in the folder of that name says what each promises, which nobody has to trust. -/
open VG

namespace Zstd.Fse
/-- The arguments, the pointers in `ctx`, the table's size as a power of 2, and the probabilities. -/
structure Given where
  (s ctx stateTable norm dt ext : Addr)
  L : Nat
  c : List Int
variable (g : Given)
/-- What the function may read, with its arguments at `P`: these, the four pointers in `ctx`, `s.symbolLen` and `s.actualTableLog`, and one
entry for each symbol of `norm` and `ext`. -/
def Given.rd (P : Addr) : List Region :=
  [⟨P, 16⟩, ⟨g.ctx, 32⟩, ⟨g.s + 4096, 3⟩, ⟨g.norm, 2 * g.c.length⟩, ⟨g.ext, 8 * g.c.length⟩]
/-- What it may write, and read: one entry of `stateTable` for each symbol, one of `dt` for each cell, and the result. -/
def Given.wr (P : Addr) : List Region := [⟨g.stateTable, 2 * g.c.length⟩, ⟨g.dt, 8 * 2 ^ g.L⟩, ⟨P + 16, 8⟩]

end Zstd.Fse

namespace Zstd.Huff1
open Zstd.Huff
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
end Zstd.Huff1

namespace Zstd.Huff4
open Zstd.Huff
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
end Zstd.Huff4

namespace Zstd.Enc
/-- The argument, the output, and the first of the `cnt` sequences to write, which Go calls `seqs[stop+1]`. For each part of a sequence, the table by
code and the table of `en` next states. How many bytes of the output are written, of the `cap` it has, and how many bits are waiting. -/
structure Given where
  (ctx out seqs : Addr)
  (tt tb : Part → Addr)
  (cnt pos cap n : Nat)
  en : Part → Nat
variable (g : Given)
/-- What a loop may read, with its argument at `P`: a table by code has 256 entries of 8 bytes. -/
def Given.rd (P : Addr) : List Region := [⟨P, 8⟩, ⟨g.seqs, 16 * g.cnt⟩, ⟨g.tt .off, 2048⟩, ⟨g.tt .ml, 2048⟩, ⟨g.tt .ll, 2048⟩,
  ⟨g.tb .off, 2 * g.en .off⟩, ⟨g.tb .ml, 2 * g.en .ml⟩, ⟨g.tb .ll, 2 * g.en .ll⟩]
/-- The amd64 functions keep six values in their stack frame, and the arm64 one keeps them in registers. -/
def frame : Huff.V → Nat × Nat | .arm64 => (72, 0) | _ => (64, 6)
/-- What it may write, and read. `Post` says which of these bytes it leaves as they were. -/
def Given.wr (v : Huff.V) (P : Addr) : List Region := [⟨g.ctx, 120⟩, ⟨g.out, g.cap⟩] ++ stack (frame v) P

end Zstd.Enc

namespace Zstd.Dec
open Zstd.Seq
/-- Two of the arguments, `sequenceDecs` and `bitReader`; the context, whose first 104 bytes are the same for both functions; the stream and its length; how many
sequences there are; and the tables and how many cells they have. -/
structure Src where
  (s br ctx inp : Addr)
  (len cnt : Nat)
  dt : Part → Addr
  size : Part → Nat
/-- The order in which Go has the three parts in the context and in a sequence. -/
def _root_.Zstd.Seq.Part.n : Part → Nat | .ll => 0 | .ml => 1 | .off => 2

/-- What `Source.lean` has, and the output. -/
structure Given extends Src where
  seqs : Addr
variable (g : Given)
/-- What a decoder may read, with its arguments at `P`. Go gives it all 512 cells of each table. -/
def Given.rd (P : Addr) : List Region := [⟨P, 24⟩, ⟨g.dt .ll, 4096⟩, ⟨g.dt .ml, 4096⟩, ⟨g.dt .off, 4096⟩, ⟨g.inp, g.len⟩]
/-- The amd64 functions keep five values in their stack frame. -/
def frame : Huff.V → Nat × Nat | .arm64 => (72, 0) | _ => (56, 5)
/-- What it may write, and read. `Post` says which of these bytes it leaves as they were. -/
def Given.wr (v : Huff.V) (P : Addr) : List Region := [⟨g.s, 264⟩, ⟨g.br, 41⟩, ⟨g.ctx, 136⟩, ⟨g.seqs, 24 * g.cnt⟩] ++ (stack (frame v) P ++ [⟨P + 24, 8⟩])

end Zstd.Dec

namespace Zstd.Exe
open Zstd.Copy
/-- The argument, the `cnt` sequences, the output, the `hlen` bytes that come before it, and the `llen` literals. Of the output, `pos` bytes are there. It
has `room` bytes in all. -/
structure Given where
  (ctx seqs out his lit : Addr)
  (cnt pos room hlen llen : Nat)
variable (g : Given)
/-- What a function may read, with its argument at `P`. -/
def Given.rd (z : Slack) (P : Addr) : List Region := [⟨P, 8⟩, ⟨g.seqs, 24 * g.cnt⟩, ⟨g.his, g.hlen⟩, ⟨g.lit, g.llen + z.n⟩]
/-- The amd64 functions keep four values in their stack frame. -/
def frame : Asm.Arch → Nat × Nat | .amd64 => (48, 4) | .arm64 => (56, 0)
/-- What it may write, and read. The result is one byte. -/
def Given.wr (v : Asm.Arch) (P : Addr) : List Region := [⟨g.ctx, 136⟩, ⟨g.out, g.room⟩] ++ (stack (frame v) P ++ [⟨P + 8, 1⟩])

end Zstd.Exe

namespace Zstd.Sync
/-- What `Zstd.Dec.Given` has; the output, of which `pos` bytes are there, and which has `room` bytes in all; the `llen` literals; and the `hlen` bytes that come
before the output. -/
structure Given extends Dec.Src where
  (out lit his : Addr)
  (pos room llen hlen : Nat)
variable (g : Given)
/-- What a decoder may read, with its arguments at `P`. -/
def Given.rd (k : Kind) (P : Addr) : List Region :=
  [⟨P, 24⟩, ⟨g.dt .ll, 4096⟩, ⟨g.dt .ml, 4096⟩, ⟨g.dt .off, 4096⟩, ⟨g.inp, g.len⟩, ⟨g.lit, g.llen + (slk k).n⟩, ⟨g.his, g.hlen⟩]
/-- The functions keep twelve values in their stack frame, and those for arm64 ten. -/
def frame : Huff.V → Nat × Nat | .arm64 => (96, 10) | _ => (112, 12)
/-- What it may write, and read. `Post` says which of these bytes it leaves as they were. -/
def Given.wr (v : Huff.V) (P : Addr) : List Region := [⟨g.s, 264⟩, ⟨g.br, 41⟩, ⟨g.ctx, 232⟩, ⟨g.out, g.room⟩] ++ (stack (frame v) P ++ [⟨P + 24, 8⟩])

end Zstd.Sync
