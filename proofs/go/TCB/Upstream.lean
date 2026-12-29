import TCB.Whole
import Zstd.Decode
/-! What our claims about `EncodeAll` mean for the decoder that upstream zstd publishes in Lean, `contrib/verified/spec`. That one is a program, not a description, and refuses more than Go does. -/
namespace Zstd.Upstream
open Zstd.Written Zstd.Input Zstd.Seq Zstd.Dec
/-- Bytes, as a list of numbers. -/
def nums (b : ByteArray) : List Nat := b.data.toList.map (·.toNat)
/-- What upstream asks of a frame beside the format. It takes no window of 4 GiB or more, unless it is that of a single segment, for which bit 5 of the byte behind the magic number stands, and no "Frame_Content_Size" of `2^64 - 2` or more. The checksum is
XXH64, which our claims leave open. -/
structure Asks (sum : List Nat → Nat) (h : Head) (org file : ByteArray) : Prop where
  window : h.window < 2 ^ 32 ∨ (nums file).getD 4 0 / 32 % 2 = 1
  size : org.size < 2 ^ 64 - 2
  sum : h.sum = true → sum (nums org) % 2 ^ 32 = (Xxhash64.xxh64 org 0).toNat % 2 ^ 32
/-- A `Dictionary` that upstream takes too: the table for the weights names none above 11, and each FSE table has two codes or more. `Header` is how the weights may be written, so this leaves out a few dictionaries
that upstream and `loadDict` both read: those with a spare half byte that isn't 0 behind the weights, or with a stream of weights that ends within the bits of a state. -/
def Strict (id : Nat) (bytes : List Nat) (a : At) : Prop := ∃ (ws huff : List Nat) (L : Nat) (table : Part → List Nat) (log : Part → Nat) (c : Part → List Int),
  let tail := table .off ++ table .ml ++ table .ll ++ le 4 a.prev.r1 ++ le 4 a.prev.r2 ++ le 4 a.prev.r3 ++ a.hist
  0 < id ∧ id < 2 ^ 32 ∧ Header huff ws.dropLast ∧ Huff.Codes ws ∧ Huff.Whole L ws ∧ a.keeps.tree = some (ws.map (length L), L) ∧
  (∀ p, log p ≤ (if p = .off then 8 else 9) ∧ (c p).length ≤ codes p ∧ 2 ≤ ((c p).filter (· ≠ 0)).length ∧ Probabilities (table p) (log p) (c p) (table p).length ∧ a.keeps.tables p = some (.fse (log p) (c p))) ∧
  (∀ r ∈ [a.prev.r1, a.prev.r2, a.prev.r3], 0 < r ∧ r < 2 ^ 32 ∧ r ≤ a.hist.length) ∧ bytes = le 4 0xEC30A437 ++ le 4 id ++ huff ++ tail
/-- Our decoder begins at `a` when upstream's gets the dictionary `d`: none, one that is only content, or one with tables. `id` is what the header of the frame says. -/
inductive Same (id : Nat) : (a : At) → (d : DecodeDictionary) → Prop
  | none : id = 0 → Same id begins (.parsed Zstd.Dictionary.empty)
  | raw {content : ByteArray} : id = 0 → Same id (beginsRaw (nums content)) (.parsed (Zstd.Dictionary.raw content))
  | tables {n a} {bytes : ByteArray} : id = 0 ∨ id = n → Strict n (nums bytes) a → Same id a (.bytes bytes)
/-- **Upstream's strictest decoder reads what `EncodeAll` writes**: from the file it gets the bytes that were compressed, and no error. -/
def Decoded : Prop := ∀ (sum : List Nat → Nat) (bare : Prop) (h : Head) (g : Option FromDict) (a : At) (d : DecodeDictionary) (org file : ByteArray),
  File sum bare h g (nums org) (nums file) → Starts g a → Same h.id a d → Asks sum h org file → decodeStrict file d = .ok org.data
end Zstd.Upstream
