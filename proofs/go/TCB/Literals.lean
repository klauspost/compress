import TCB.Header
import TCB.Packed
/-! The literals section of a block: RFC 8878, 3.1.1.3.1. -/
namespace Zstd.Written
/-- The Huffman table that a decoder keeps, if it has one: the length of each symbol's code, and the longest. -/
abbrev Tree := Option (List Nat × Nat)
/-- `out` is the section of the literals `lits`, for a decoder that has the table `old`, and then has `new`. -/
inductive Literals (old : Tree) : (new : Tree) → (out lits : List Nat) → Prop
  | raw {h lits} : Sized 0 lits.length h → Literals old old (h ++ lits) lits
  | rle {h v n} : 0 < n → Sized 1 n h → Literals old old (h ++ [v]) (List.replicate n v)
  | packed {h four out lits lens L} : Sizes 2 four lits.length out.length h → Back four lits out lens L → Literals old (some (lens, L)) (h ++ out) lits
  | again {h four out lits lens L} : old = some (lens, L) → Sizes 3 four lits.length out.length h → Streams four [] out lits lens L → Literals old old (h ++ out) lits
/-- The table that the encoder can ask for again: that of the dictionary, as long as no block has used one, or its own if its policy allows it. `[]` is none. -/
def Held.standing (d : Held) : (dict : Option Held) → Tab
  | some s => s.prev
  | none => if d.reuse = .none then ⟨[], [], 0⟩ else d.prev
/-- That is none, or the one that the decoder has. -/
def Tab.Agrees (t : Tab) (h : Tree) : Prop := t.lens = [] ∨ h = some (t.lens, t.L)
/-- Whatever a decoder has if it agrees with the encoder: `sect` is the section of `lits` for it, and it agrees with the encoder then. -/
def Continues (d : Held) (dict : Option Held) (e : Held) (dict' : Option Held) (sect lits : List Nat) : Prop :=
  ∀ h, (d.standing dict).Agrees h → ∃ h', Literals h h' sect lits ∧ (e.standing dict').Agrees h'
/-- If the section is not used after all, the encoder still agrees with each decoder that it agreed with before. If it made a new table, `RestorePrevTable` comes first. -/
def Undoes (d : Held) (dict : Option Held) (e : Held) (fresh : Bool) : Prop := ∀ h, (d.standing dict).Agrees h → ((if fresh then e.restored else e).standing none).Agrees h
end Zstd.Written
