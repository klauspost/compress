import TCB.File
namespace Zstd.Written
open Zstd.Seq Zstd.Dec Zstd.Input
/-! ### What `EncodeAll` says -/
/-- What an encoder has from a dictionary: the tables that it takes a decoder to have, or none that it can ask for, the repeated offsets and the content. -/
structure FromDict where
  lit : Option Held
  tables : Part → Option Kept
  prev : Prev
  content : List Nat
/-- A decoder can begin at `a`: without a dictionary, or with one that the encoder is right about. -/
def Starts (g : Option FromDict) (a : At) : Prop := match g with
  | none => a = begins
  | some g => (∀ s, g.lit = some s → s.prev.Agrees a.keeps.tree) ∧ (∀ p k, g.tables p = some k → a.keeps.tables p = some k) ∧ a.prev = g.prev ∧ a.hist = g.content
/-- What the match finder promises for the block `org` behind `blocks`, wherever the decoder began. -/
def Found (g : Option FromDict) (window : Nat) (blocks : List Nat) (p : Prev) (l : List Num) (lits org : List Nat) : Prop := ∀ a, Starts g a → Finds window a.hist.length a blocks p l lits org
/-- Between two blocks, or behind the last one: `blocks` make `done`, and the encoder is right about each decoder that has read them. -/
def Between (g : Option FromDict) (window : Nat) (ended : Prop) (blocks done : List Nat) (t : Thinks) : Prop := ∀ a, Starts g a → ∃ b, (ended → Steps window a.hist.length true a blocks b) ∧
  (¬ ended → blocks = [] ∧ b = a ∨ Steps window a.hist.length false a blocks b) ∧ b.hist = a.hist ++ done ∧ t.Right b.keeps
/-- The number whose last 32 bits are the checksum of these bytes. RFC 8878 asks for XXH64. Nothing is said here of what zstd takes for it. -/
opaque sum64 : List Nat → Nat
/-- **What `EncodeAll` writes** for `org`: a frame with the header `h`, and behind it perhaps a skippable frame, unless `bare`. -/
def File (sum : List Nat → Nat) (bare : Prop) (h : Head) (g : Option FromDict) (org file : List Nat) : Prop := ∃ frame skip, file = frame ++ skip ∧ (skip = [] ∨ ¬ bare ∧ Skippable skip) ∧ ∀ a, Starts g a → Frame sum h a frame org
/-- **What a reader gets**: a decoder with what the encoder had from the dictionary, if there was one, that reads a frame from these bytes, whatever comes behind them, gets `org`. Then it stands in front of
what comes behind, or of a skippable frame before that. -/
def OneFile : Prop := ∀ (sum : List Nat → Nat) (bare : Prop) (h h' : Head) (g : Option FromDict) (a : At) (org org' file out x y : List Nat), File sum bare h g org file → Starts g a → a.keeps.Good →
  (∀ v ∈ file, v < 256) → (∀ v ∈ a.hist ++ org ++ org', v < 256) → Frame sum h' a out org' → file ++ x = out ++ y → h' = h ∧ org' = org ∧ ∃ skip, y = skip ++ x ∧ (skip = [] ∨ ¬ bare ∧ Skippable skip)
end Zstd.Written
