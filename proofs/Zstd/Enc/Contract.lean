import Zstd.Spec.Enc
import Zstd.Spec.Call
/-! What the encoder's sequence loops, `encodeSeqs_…(ctx *seqEncCtx)`, are given and what they promise, the same for all three. **Trusted**: the
theorems, `Zstd.AMD64.encodeSeqs_vg` and `Zstd.ARM64.encodeSeqs_vg`, say that `Pre` leads to `Post`. -/
namespace Zstd.Enc
open VG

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

/-- The tables and the sequences, as Go's `symbolTransform` and `seq` have them in memory. -/
def Given.table (mem : Mem) (p : Part) : Table where
  bits c := (mem.readW (g.tt p + BitVec.ofNat 64 (c * 8)) 32).toNat
  find c := (mem.readW (g.tt p + BitVec.ofNat 64 (c * 8 + 4)) 16).toInt
  extra c := (mem (g.tt p + BitVec.ofNat 64 (c * 8 + 6))).toNat
  next i := (mem.readW (g.tb p + BitVec.ofNat 64 (i * 2)) 16).toNat
def Given.seq (mem : Mem) (j : Nat) : Seq where
  val p := (mem.readW (g.seqs + BitVec.ofNat 64 (16 * j + (8 - 4 * p.n))) 32).toNat
  code p := (mem (g.seqs + BitVec.ofNat 64 (16 * j + (14 - p.n)))).toNat
/-- The bits that are waiting and the states, in the context. -/
def Given.start (mem : Mem) : Bits × (Part → Nat) :=
  (⟨(mem.readW (g.ctx + 48) 64).toNat, g.n⟩, fun p => (mem.readW (g.ctx + BitVec.ofNat 64 (112 + 2 * p.n)) 16).toNat)

/-- The most bits that a state may shrink by, which is the largest table log, and the most extra bits. -/
def Part.log : Part → Nat | .off => 8 | _ => 9
def Part.max : Part → Nat | .off => 31 | _ => 16

structure Pre (v : Huff.V) (P : Addr) (mem : Mem) : Prop where
  arg : mem.readW P 64 = g.ctx
  /-- The pointer is to the last sequence. -/
  seqs : 0 < g.cnt → mem.readW g.ctx 64 = g.seqs + BitVec.ofNat 64 (16 * (g.cnt - 1))
  cnt : (mem.readW (g.ctx + 8) 64).toNat = g.cnt
  out : mem.readW (g.ctx + 16) 64 = g.out
  pos : (mem.readW (g.ctx + 40) 64).toNat = g.pos
  tt : ∀ p : Part, mem.readW (g.ctx + BitVec.ofNat 64 (64 + 8 * p.n)) 64 = g.tt p
  tb : ∀ p : Part, mem.readW (g.ctx + BitVec.ofNat 64 (88 + 8 * p.n)) 64 = g.tb p
  /-- There are few bits waiting, and the container has no others. -/
  n : (mem.readW (g.ctx + 56) 64).toNat = g.n ∧ g.n ≤ 37 ∧ (mem.readW (g.ctx + 48) 64).toNat < 2 ^ g.n
  /-- A sequence takes at most 89 bits, and a store of 8 bytes at the end must fit. Go has 12 bytes for each sequence and 16 more. -/
  room : g.pos + (g.n + 89 * g.cnt) / 8 + 8 ≤ g.cap
  /-- The tables are good for the sequences: there is a set `ok` of states that has the first ones, and from which a code of these sequences stays
  in the tables, leads to `ok` again, and has no more bits than the format allows. Go's `buildCTable` makes such tables. -/
  good : ∃ ok : Part → Nat → Prop, (∀ p, ok p ((g.start mem).2 p)) ∧ ∀ p s j, ok p s → j < g.cnt → let T := g.table mem p; let c := (g.seq mem j).code p
    T.out s c ≤ p.log ∧ 0 ≤ T.place s c ∧ (T.place s c).toNat < g.en p ∧ ok p (T.step s c) ∧ T.extra c ≤ p.max
  places : Places (g.rd P) (g.wr v P)

/-- What a loop leaves, with `k` more bytes of output and `n` bits waiting. `mem` is the memory before, and `mem'` after. -/
structure After (v : Huff.V) (P : Addr) (mem mem' : Mem) (k n : Nat) : Prop where
  /-- The waiting bits, those of the sequences from the last to the first, and nothing else: what is not in the output is waiting, less than a byte. -/
  len : (seqs (g.table mem) (g.seq mem) g.cnt (g.start mem)).1.len = 8 * k + n ∧ (n ≤ 7 ∨ g.cnt = 0)
  out : ∀ i, i < k → mem' (g.out + BitVec.ofNat 64 (g.pos + i)) = BitVec.ofNat 8 ((seqs (g.table mem) (g.seq mem) g.cnt (g.start mem)).1.val / 256 ^ i)
  bitCont : (mem'.readW (g.ctx + 48) 64).toNat = (seqs (g.table mem) (g.seq mem) g.cnt (g.start mem)).1.val / 2 ^ (8 * k)
  nBits : (mem'.readW (g.ctx + 56) 64).toNat = n
  outPos : (mem'.readW (g.ctx + 40) 64).toNat = g.pos + k
  states : ∀ p : Part, (mem'.readW (g.ctx + BitVec.ofNat 64 (112 + 2 * p.n)) 16).toNat = (seqs (g.table mem) (g.seq mem) g.cnt (g.start mem)).2 p
  /-- Nothing else changes, but for the 8 bytes behind the output. They are in it, by `room`. -/
  same : ∀ a, ¬ InRegions (⟨g.ctx + 40, 24⟩ :: ⟨g.ctx + 112, 6⟩ :: ⟨g.out + BitVec.ofNat 64 g.pos, k + 8⟩ :: stack (frame v) P) a 1 → mem' a = mem a
  fits : g.pos + k + 8 ≤ g.cap
def Post (v : Huff.V) (P : Addr) (mem mem' : Mem) : Prop := ∃ k n, After g v P mem mem' k n
end Zstd.Enc
