import TCB.Literals
import TCB.Section
import Zstd.TCB.Exec
/-! A block: RFC 8878, 3.1.1.2 and 3.1.1.3. -/
namespace Zstd.Written
open Zstd.Seq Zstd.Dec Zstd.Input
/-- What a decoder keeps from one block to the next, but for the repeated offsets. -/
structure Keeps where
  tree : Tree
  tables : Part → Option Kept
/-- 3.1.1.2: "Last_Block", "Block_Type" and "Block_Size". -/
def top (last : Bool) (type size : Nat) : List Nat := le 3 (last.toNat + 2 * type + 8 * size)
/-- 3.1.1.3.2: `out` is the section of the sequences `l`. A decoder that had the tables `old` then has `new`. It ends the block, so nothing comes behind it. -/
def Section (l : List Num) (out : List Nat) (old new : Part → Option Kept) : Prop := l = [] ∧ out = [0] ∧ new = old ∨
  l ≠ [] ∧ ∃ k front stream, Front old l.length k front ∧ Says k l stream ∧ out = front ++ stream ∧ new = fun p => some (k p)
/-- `out` is a block of the sequences `l` and the literals `lits`, for a decoder that has `h`, and then has `h'`. Raw_Block and RLE_Block have no sequences: their bytes are here as literals
that no sequence takes. The limit of 2^17 for "Block_Size" is that of the largest frames: a frame must also ask for `Within`. The reference decoder refuses a Compressed_Block of exactly 2^17 bytes before version 1.5.4, though the RFC allows it. The encoder can write one: issue #1456. -/
inductive Block (last : Bool) (h : Keeps) : (h' : Keeps) → (out : List Nat) → (l : List Num) → (lits : List Nat) → Prop
  | raw {lits} : lits.length ≤ 2 ^ 17 → Block last h h (top last 0 lits.length ++ lits) [] lits
  | rle {v n} : 0 < n → n ≤ 2 ^ 17 → Block last h h (top last 1 n ++ [v]) [] (List.replicate n v)
  | compressed {h' a b l lits} : (a ++ b).length ≤ 2 ^ 17 → Literals h.tree h'.tree a lits → Section l b h.tables h'.tables → Block last h h' (top last 2 (a ++ b).length ++ (a ++ b)) l lits
/-- 3.1.1.2.4: `most` is "Block_Maximum_Size", the smaller of the frame's Window_Size and 2^17. Neither what the block makes nor its content is longer. -/
def Within (most : Nat) (out : List Nat) (l : List Num) (lits : List Nat) : Prop := lits.length + (l.map (·.ml)).sum ≤ most ∧ out.length ≤ most + 3
/-- `out` is a block of the literals `lits` alone, for each decoder that agrees with the encoder, and they agree afterwards. The tables for sequences stay. -/
def Alone (last : Bool) (d : Held) (dict : Option Held) (e : Held) (dict' : Option Held) (out lits : List Nat) : Prop :=
  ∀ h : Keeps, (d.standing dict).Agrees h.tree → ∃ h', Block last h h' out [] lits ∧ h'.tables = h.tables ∧ (e.standing dict').Agrees h'.tree
/-- While the table of a dictionary waits for the first block that uses it, the encoder can't ask for one of its own. zstd forgets the table of the dictionary behind each block, and `Alone` says nothing of
the encoder's own table until then. -/
def Held.Waits (d : Held) (dict : Option Held) : Prop := dict ≠ none → d.reuse = .none
/-- What the encoder takes a decoder to have: the Huffman table, and the table of each part, or `none` if it says nothing of it. -/
structure Thinks where
  lit : Held
  dict : Option Held
  tables : Part → Option Kept
/-- It is right about the decoder that has `h`. -/
def Thinks.Right (t : Thinks) (h : Keeps) : Prop := (t.lit.standing t.dict).Agrees h.tree ∧ ∀ p k, t.tables p = some k → h.tables p = some k
/-- `out` is a block of `l` and `lits` for each decoder that the encoder is right about, and it is right about that decoder afterwards. -/
def Carries (last : Bool) (d e : Thinks) (out : List Nat) (l : List Num) (lits : List Nat) : Prop := ∀ h, d.Right h → ∃ h', Block last h h' out l lits ∧ e.Right h'
/-- What `encodeBlock` writes: the sequences and their literals, or else the bytes `org` of the block. A decoder then keeps the repeated offsets that it had before the block. So the encoder goes
back to those too (`popped`), but not for an RLE_Block. -/
def Encoded (last : Bool) (d e : Thinks) (popped : Bool) (out : List Nat) (l : List Num) (lits org : List Nat) : Prop :=
  popped = false ∧ Carries last d e out l lits ∨ (popped = true ∨ ∃ v n, out = top last 1 n ++ [v]) ∧ Carries last d e out [] org
/-- Behind `hist`, and with the repeated offsets `prev`, the sequences and the literals make `org`, and `r` are the repeated offsets then. -/
def Makes (window : Nat) (hist : List Nat) (prev : Prev) (l : List Num) (lits org : List Nat) (r : Prev) : Prop :=
  let oct := List.map (BitVec.ofNat 8)
  ∃ seqs left rest o, resolve l prev lits.length = some (seqs, r, left) ∧ exec window seqs (oct lits) (oct hist) = some (rest, o) ∧ o ++ rest = oct hist ++ oct org
/-- What the sequences make, or else the bytes themselves, is `Within` each limit that the block is within, if the output is no more than 3 bytes longer than the block. -/
def Limits : Prop := ∀ (most window : Nat) (hist : List Nat) (prev r : Prev) (l : List Num) (lits org out : List Nat), Makes window hist prev l lits org r → org.length ≤ most → out.length ≤ org.length + 3 →
  Within most out l lits ∧ Within most out [] org
/-! ### What a decoder gets -/
/-- The tables that a decoder keeps are ones that it can use. It has none at first, a dictionary must give such ones, and each block leaves such ones. -/
def Tree.Good (t : Tree) : Prop := ∀ lens L, t = some (lens, L) → ∃ T, Reads T lens L
structure Keeps.Good (h : Keeps) : Prop where
  tree : h.tree.Good
  tables : ∀ p L c, h.tables p = some (.fse L c) → Fse.Valid L c
/-- They make the same sequences, repeated offsets and literals that are left. -/
def Same (l l' : List Num) : Prop := ∀ prev lits x y, resolve l prev lits = some x → resolve l' prev lits = some y → x = y
/-- A decoder can read a block in only one way, whatever comes behind it. -/
def OneBlock : Prop := ∀ (last last' : Bool) (h h1 h2 : Keeps) (out out' x y : List Nat) (l1 l2 : List Num) (lits1 lits2 : List Nat), h.Good → (∀ b ∈ out, b < 256) →
  Block last h h1 out l1 lits1 → Block last' h h2 out' l2 lits2 → out ++ x = out' ++ y → (out' = out ∧ y = x ∧ last' = last ∧ h2 = h1 ∧ lits2 = lits1 ∧ Same l1 l2) ∧ h1.Good
/-- What `Encoded` gives the caller of `encodeBlock`. Take a decoder that the encoder is right about, with the output `hist` and the repeated offsets `prev`, for which the sequences make `org`. It can read the
block. However it does, it stops at the right byte and gets `org`, and the encoder is right about it again. Its repeated offsets are those from before the block if the encoder has gone back to them, or if the
block is an RLE_Block, and else those of the sequences. -/
def Returned : Prop := ∀ (last popped : Bool) (d e : Thinks) (out lits org hist : List Nat) (l : List Num) (window : Nat) (prev r : Prev) (h : Keeps), Encoded last d e popped out l lits org →
  d.Right h → h.Good → (∀ b ∈ out, b < 256) → (∀ b ∈ org, b < 256) → Makes window hist prev l lits org r →
  (∃ h' l' lits' r', Block last h h' out l' lits' ∧ Makes window hist prev l' lits' org r') ∧
  ∀ (last' : Bool) (h' : Keeps) (a x y lits' org' : List Nat) (l' : List Num) (r' : Prev), Block last' h h' a l' lits' → Makes window hist prev l' lits' org' r' → (∀ b ∈ org', b < 256) → out ++ x = a ++ y →
    y = x ∧ last' = last ∧ org' = org ∧ e.Right h' ∧ h'.Good ∧ ((popped = true ∨ ∃ v n, n ≤ 2 ^ 17 ∧ out = top last 1 n ++ [v]) → r' = prev) ∧ (popped = false → (¬ ∃ v n, out = top last 1 n ++ [v]) → r' = r)
end Zstd.Written
