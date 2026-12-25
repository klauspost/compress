import Zstd.Spec.Enc
/-! What Go must give zstd's `encodeSeqs` functions, and what it gets back, in Go's terms. **Trusted.** -/
namespace Zstd.Enc
/-- What the encoder has. For each part of a sequence: by code, `deltaNbBits`, `deltaFindState` and `outBits` of its `symbolTT`; its `stateTable`; and by sequence, the number
and its code. -/
structure In where
  bits : Part → List Nat
  find : Part → List Int
  extra : Part → List Nat
  next : Part → List Nat
  vals : Part → List Nat
  codes : Part → List Nat
variable (g : In)
def In.table (p : Part) : Table := ⟨fun c => (g.bits p).getD c 0, fun c => (g.find p).getD c 0, fun c => (g.extra p).getD c 0, fun i => (g.next p).getD i 0⟩
/-- The sequences from number `a` on. -/
def In.seq (a j : Nat) : Seq := ⟨fun p => (g.vals p).getD (a + j) 0, fun p => (g.codes p).getD (a + j) 0⟩
/-- The most bits that a state may shrink by, which is the largest table log, and the most extra bits. -/
def most : Part → Nat × Nat | .off => (8, 31) | _ => (9, 16)
/-- The tables are good for the `n` sequences from `a` on, from the states `s`: there is a set `ok` of states that has these, and from which a code of these sequences stays in the
tables, leads to `ok` again, and has no more bits than the format allows. `buildCTable` sees to this. -/
def In.Fits (a n : Nat) (s : Part → Nat) : Prop := ∃ ok : Part → Nat → Prop, (∀ p, ok p (s p)) ∧ ∀ p s j, ok p s → j < n → let T := g.table p; let c := (g.seq a j).code p
  T.out s c ≤ (most p).1 ∧ 0 ≤ T.place s c ∧ (T.place s c).toNat < (g.next p).length ∧ ok p (T.step s c) ∧ T.extra c ≤ (most p).2
/-- Go's `bitState`: the bits that are waiting, how many they are, and how many bytes of the output are written. -/
structure Wait where
  (c nb pos : Nat)
/-- The `n` sequences from `a` on are written, the last one first, from the states `s` and the waiting bits `w`: the output `out` has become `out'`, `w'` are waiting, and `s'` are the
states. What is written is a number, whose lowest bytes are in the output behind the bytes that were there, and whose other bits are waiting. -/
structure In.Wrote (a n : Nat) (s : Part → Nat) (out : List Nat) (w : Wait) (s' : Part → Nat) (out' : List Nat) (w' : Wait) : Prop where
  states : s' = (seqs g.table (g.seq a) n (⟨w.c, w.nb⟩, s)).2
  pos : w.pos ≤ w'.pos ∧ w'.pos ≤ out'.length
  before : out'.take w.pos = out.take w.pos
  len : (seqs g.table (g.seq a) n (⟨w.c, w.nb⟩, s)).1.len = 8 * (w'.pos - w.pos) + w'.nb ∧ (w'.nb ≤ 7 ∨ n = 0)
  bytes : ∀ i, w.pos + i < w'.pos → out'.getD (w.pos + i) 0 = (seqs g.table (g.seq a) n (⟨w.c, w.nb⟩, s)).1.val / 256 ^ i % 256
  waiting : w'.c = (seqs g.table (g.seq a) n (⟨w.c, w.nb⟩, s)).1.val / 2 ^ (8 * (w'.pos - w.pos))
end Zstd.Enc
