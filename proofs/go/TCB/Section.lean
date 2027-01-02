import TCB.Start
import TCB.Input
import TCB.Code
/-! The sequences section of a block: RFC 8878, 3.1.1.3.2. -/
namespace Zstd.Written
open Zstd.Seq Zstd.Dec Zstd.Input
/-- A table that a decoder keeps for a part: the one code of RLE_Mode, or a table log and probabilities. -/
inductive Kept | rle (code : Nat) | fse (L : Nat) (c : List Int)
def Kept.log : Kept → Nat | .rle _ => 0 | .fse L _ => L
/-- What the states of it say. `none` is a code that has no meaning. -/
def Kept.cell (p : Part) : Kept → Nat → Option Cell
  | .rle k, _ => (row p k).map fun r => ⟨0, 0, r.2, r.1⟩
  | .fse L c, u => let d := Fse.cell L c u; (row p d.sym).map fun r => ⟨d.bits, d.base, r.2, r.1⟩
/-- 3.1.1.3.2.1: the mode, the bytes that describe the table, and the table that a decoder then has, if it had `old` before. Go never repeats the table of RLE_Mode or Predefined_Mode,
which the RFC allows. A table for offsets has a log of at most 8, the others 9, and there are no more codes than have a meaning. -/
inductive Described (p : Part) (old : Option Kept) : (mode : Nat) → (bytes : List Nat) → Kept → Prop
  | predefined : Described p old 0 [] (.fse (default' p).1 (default' p).2)
  | rle {k} : k < codes p → Described p old 1 [k] (.rle k)
  | fse {L c bytes} : L ≤ (if p = .off then 8 else 9) → c.length ≤ codes p → 2 ≤ (c.filter (· ≠ 0)).length → Fse.Valid L c → Probabilities bytes L c bytes.length → Described p old 2 bytes (.fse L c)
  | again {L c} : old = some (.fse L c) → Described p old 3 [] (.fse L c)
/-- "Number_of_Sequences", 3.1.1.3.2.1. -/
def howMany (n : Nat) : List Nat := if n < 128 then [n] else if n < 0x7f00 then [128 + n / 256, n % 256] else [255, (n - 0x7f00) % 256, (n - 0x7f00) / 256]
/-- What stands in front of the bitstream of `n` sequences: how many they are, the modes, and the tables. A decoder that had the tables `old` then has `k`. -/
def Front (old : Part → Option Kept) (n : Nat) (k : Part → Kept) (front : List Nat) : Prop := ∃ (mode : Part → Nat) (bytes : Part → List Nat),
  (∀ p, Described p (old p) (mode p) (bytes p) (k p)) ∧ front = howMany n ++ (64 * mode .ll + 16 * mode .off + 4 * mode .ml) :: (bytes .ll ++ bytes .off ++ bytes .ml)
/-- To prove: that has one meaning, whatever comes behind it. A decoder can have tables that the encoder knows nothing of: `old p` is `none` then. -/
def OneFront : Prop := ∀ (old had : Part → Option Kept) (n n' : Nat) (k k' : Part → Kept) (a a' x y : List Nat), (∀ p t, old p = some t → had p = some t) → (∀ v ∈ a ++ x, v < 256) →
  Front old n k a → Front had n' k' a' → a ++ x = a' ++ y → n = n' ∧ k = k' ∧ a = a' ∧ x = y
/-- The three numbers of a sequence as they are written: how many literals, the length of the match, and Offset_Value, which can stand for a repeated offset. -/
structure Num where
  (ll ml off : Nat)
/-- What they mean behind `r`, for `lits` literals: the sequences, and the repeated offsets and the literals that are left. Nothing, if an offset is 0 or literals are missing. -/
def resolve : List Num → Prev → Nat → Option (List Seq × Prev × Nat)
  | [], r, lits => some ([], r, lits)
  | q :: l, r, lits => let (o, r') := offset q.off q.ll r
    if o = 0 ∨ lits < q.ll then none else (resolve l r' (lits - q.ll)).map fun x => (⟨q.ll, q.ml, o⟩ :: x.1, x.2)
/-- The codes that it has. -/
def Kept.Knows : Kept → Nat → Prop | .rle k, i => i = k | .fse _ c, i => i < c.length
/-- `T` is an encoder's table for the decoder's table `k`, and has the first `n` codes `f`. -/
inductive Suits (p : Part) (T : Enc.Table) (f : Nat → Nat) (n : Nat) : Kept → Prop
  | rle {i} : i < codes p → (∀ j, j < n → f j = i) → T.bits i = 0 → T.find i = 0 → Suits p T f n (.rle i)
  | fse {L c} : Fse.Valid L c → L ≤ (if p = .off then 8 else 9) → T.For L c → c.length ≤ codes p → (∀ j, j < n → f j < c.length ∧ c.getD (f j) 0 ≠ 0) → Suits p T f n (.fse L c)
/-- It has the right number of extra bits for each code. -/
def Explains (p : Part) (T : Enc.Table) (k : Kept) : Prop := ∀ i r, k.Knows i → row p i = some r → T.extra i = r.2
/-- For a decoder with the tables `k`, every state means something, and the bitstream `stream` says the sequences `l` and no more. -/
def Says (k : Part → Kept) (l : List Num) (stream : List Nat) : Prop := ∃ T : Part → Nat → Cell, (∀ p u, u < 2 ^ (k p).log → (k p).cell p u = some (T p u)) ∧
  ∀ prev lits q r left, resolve l prev lits = some (q, r, left) → ∃ s, sequences T (fun p => (k p).log) prev stream l.length lits = some (q, ⟨0, s, r, left⟩)
end Zstd.Written
