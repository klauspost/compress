import TCB.Block
/-! Whole frames: RFC 8878, 3.1.1. -/
namespace Zstd.Written
open Zstd.Seq Zstd.Dec Zstd.Input
/-! ### The frame header, 3.1.1.1 -/
/-- What it says: "Window_Size", "Frame_Content_Size" if it is there, "Dictionary_ID" or 0, and "Content_Checksum_flag". -/
structure Head where
  window : Nat
  size : Option Nat
  id : Nat
  sum : Bool
/-- 3.1.1.1.4: "Frame_Content_Size" for each value of its flag. With a flag of 0 it is there only in a frame of a single segment. -/
inductive ContentSize (single : Bool) : (flag : Nat) → Option Nat → List Nat → Prop
  | none : single = false → ContentSize single 0 none []
  | one {n} : single = true → n < 2 ^ 8 → ContentSize single 0 (some n) (le 1 n)
  | two {n} : n < 2 ^ 16 → ContentSize single 1 (some (n + 256)) (le 2 n)
  | four {n} : n < 2 ^ 32 → ContentSize single 2 (some n) (le 4 n)
  | eight {n} : n < 2 ^ 64 → ContentSize single 3 (some n) (le 8 n)
/-- 3.1.1.1.3: "Dictionary_ID". -/
inductive DictId : (flag id : Nat) → List Nat → Prop
  | none : DictId 0 0 []
  | one {i} : 0 < i → i < 2 ^ 8 → DictId 1 i (le 1 i)
  | two {i} : 0 < i → i < 2 ^ 16 → DictId 2 i (le 2 i)
  | four {i} : 0 < i → i < 2 ^ 32 → DictId 3 i (le 4 i)
/-- 3.1.1.1.2: "Window_Descriptor", an exponent and a mantissa. A single segment has none, and its window is its content. -/
inductive WindowSize : (single : Bool) → (size : Option Nat) → (window : Nat) → List Nat → Prop
  | single {n} : WindowSize true (some n) n []
  | window {size e m} : e < 32 → m < 8 → WindowSize false size (2 ^ (10 + e) + 2 ^ (10 + e) / 8 * m) [8 * e + m]
/-- 3.1.1 and 3.1.1.1: "Magic_Number", "Frame_Header_Descriptor" and the three fields. The unused and the reserved bit are 0. -/
def Heads (h : Head) (out : List Nat) : Prop := ∃ (single : Bool) (f d : Nat) (w i s : List Nat), WindowSize single h.size h.window w ∧ DictId d h.id i ∧ ContentSize single f h.size s ∧
  out = le 4 0xFD2FB528 ++ [64 * f + 32 * single.toNat + 4 * h.sum.toNat + d] ++ w ++ i ++ s
/-! ### The blocks -/
/-- Where a decoder is between two blocks: its tables, its repeated offsets, and what it has made. The content of a dictionary stands in front of that. -/
structure At where
  keeps : Keeps
  prev : Prev
  hist : List Nat
/-- How far back an offset can go in a block after which `made` bytes of the frame are there. Section 5: into the dictionary, of `dict` bytes, as long as no more than Window_Size is there. -/
def reach (window dict made : Nat) : Nat := if made ≤ window then window + dict else window
/-- `out` is one block or more, from `a` to `b`. `last` is "Last_Block" of the last one, and the others are not last. -/
inductive Steps (window dict : Nat) : (last : Bool) → (a : At) → (out : List Nat) → (b : At) → Prop
  | one {last a k out l lits org r} : Block last a.keeps k out l lits → Within (min window (2 ^ 17)) out l lits →
      Makes (reach window dict (a.hist.length + org.length - dict)) a.hist a.prev l lits org r → Steps window dict last a out ⟨k, r, a.hist ++ org⟩
  | more {last a b c x y} : Steps window dict false a x b → Steps window dict last b y c → Steps window dict last a (x ++ y) c
/-- A frame with the header `h` of the bytes `org`, for a decoder that begins at `a`: with nothing, or with a dictionary. `sum` is the hash that zstd takes for the checksum. That it is XXH64 is not said. -/
def Frame (sum : List Nat → Nat) (h : Head) (a : At) (out org : List Nat) : Prop := ∃ (head blocks : List Nat) (b : At), Heads h head ∧ (∀ n, h.size = some n → n = org.length) ∧
  Steps h.window a.hist.length true a blocks b ∧ b.hist = a.hist ++ org ∧ out = head ++ blocks ++ if h.sum then le 4 (sum org) else []
/-- 3.1.1: how a decoder begins without a dictionary. -/
def begins : At := ⟨⟨none, fun _ => none⟩, ⟨1, 4, 8⟩, []⟩
/-- How it begins with a dictionary that is only content, if it is told so. C zstd gives such content the number 0, so it refuses a frame with another one, which `WithEncoderDictRaw` can write. And its
`ZSTD_decompress_usingDict` takes content of 8 bytes or more for a dictionary with tables if it begins like one. -/
def beginsRaw (content : List Nat) : At := { begins with hist := content }
/-- Section 5: `bytes` is a dictionary with tables, of the number `id`, and a decoder that has it begins at `a`. Its tables are those for the literals, for offsets, for match lengths and for literal lengths,
and behind these are three repeated offsets and the content. A table can have a single code, which `Described` doesn't allow for what zstd writes: `loadDict` and C zstd take it. -/
def Dictionary (id : Nat) (bytes : List Nat) (a : At) : Prop := ∃ (ws huff : List Nat) (L : Nat) (table : Part → List Nat) (log : Part → Nat) (c : Part → List Int),
  let tail := table .off ++ table .ml ++ table .ll ++ le 4 a.prev.r1 ++ le 4 a.prev.r2 ++ le 4 a.prev.r3 ++ a.hist
  0 < id ∧ id < 2 ^ 32 ∧ Huff.Taken (huff ++ tail) ws tail ∧ Huff.Whole L ws ∧ a.keeps.tree = some (ws.map (length L), L) ∧
  (∀ p, log p ≤ (if p = .off then 8 else 9) ∧ (c p).length ≤ codes p ∧ Probabilities (table p) (log p) (c p) (table p).length ∧ a.keeps.tables p = some (.fse (log p) (c p))) ∧
  (∀ r ∈ [a.prev.r1, a.prev.r2, a.prev.r3], 0 < r ∧ r < 2 ^ 32 ∧ r ≤ a.hist.length) ∧ bytes = le 4 0xEC30A437 ++ le 4 id ++ huff ++ tail
/-- 3.1.2: a skippable frame, which `WithEncoderPadding` puts behind the frame. -/
def Skippable (out : List Nat) : Prop := ∃ u : List Nat, u.length < 2 ^ 32 ∧ out = le 4 0x184D2A50 ++ le 4 u.length ++ u
/-! ### What `encode` and the match finders say -/
/-- The repeated offsets `p` are what an encoder takes the decoder to have: 0 is one that it doesn't know. -/
def Knows (p prev : Prev) : Prop := (p.r1 = 0 ∨ p.r1 = prev.r1) ∧ (p.r2 = 0 ∨ p.r2 = prev.r2) ∧ (p.r3 = 0 ∨ p.r3 = prev.r3)
/-- What `encodeBlock` needs of the sequences beside that: an offset number is not 0, and has a code. -/
def Small (l : List Num) : Prop := ∀ q ∈ l, 1 ≤ q.off ∧ q.off < 2 ^ 31
/-- **The one assumption about the match finders**, for the block `org`: whatever decoder has read what is written so far, and is at `a`, the sequences make `org` for it. `p` are the repeated offsets
that the match finder assumed. `resolve` refuses an offset that is 0, so it can't have used one that it didn't know. -/
def Finds (window dict : Nat) (start : At) (blocks : List Nat) (p : Prev) (l : List Num) (lits org : List Nat) : Prop := Small l ∧ ∀ a, (blocks = [] ∧ a = start ∨ Steps window dict false start blocks a) →
  Knows p a.prev ∧ ∃ r, Makes (reach window dict (a.hist.length + org.length - dict)) a.hist p l lits org r
/-- What `encode` promises, split or not: for each decoder at `a` that the encoder is right about, `out` is one block or more that make `org`, and it is right about the decoder afterwards. It is so too when `blk.reset` has
forgotten a dictionary that waits: `Waits`. -/
def Splits (window dict : Nat) (last : Bool) (d e : Thinks) (p : Prev) (l : List Num) (lits org out : List Nat) : Prop := Small l → d.lit.Waits d.dict → e.lit.Waits e.dict ∧ out.length ≤ org.length + 3 ∧ ∀ a, d.Right a.keeps → Knows p a.prev →
  (∃ r, Makes (reach window dict (a.hist.length + org.length - dict)) a.hist p l lits org r) → org.length ≤ min window (2 ^ 17) →
  ∃ b, Steps window dict last a out b ∧ b.hist = a.hist ++ org ∧ e.Right b.keeps
/-- What `EncodeAll` puts in the header. `most` is `WithWindowSize`, `id` the number of the dictionary or 0, and `sum` `WithEncoderCRC`. Without `WithSingleSegment`, `single` is that `n` bytes are
more than 1024 and no more than `most`. The size is left out only if it is below 256 and the frame isn't a single segment. -/
def asked (most id : Nat) (sum single : Bool) (n : Nat) : Head := ⟨if single then n else if n < most then max 1024 (2 ^ (Nat.log2 n + 1)) else most, if single = false ∧ n < 256 then none else some n, id, sum⟩
/-! ### What to prove of these alone -/
/-- A block that leaves the offsets to the decoder: what the match finder assumed is enough. -/
def Assumed : Prop := ∀ (window : Nat) (hist : List Nat) (p prev r : Prev) (l : List Num) (lits org : List Nat), Knows p prev → Makes window hist p l lits org r → ∃ r', Makes window hist prev l lits org r' ∧ Knows r r'
/-- A frame has one content: whatever is behind it, a decoder that reads a frame from these bytes stops where this one ends, and has `org`. -/
def OneFrame : Prop := ∀ (sum : List Nat → Nat) (h h' : Head) (a : At) (out out' org org' x y : List Nat), a.keeps.Good → (∀ v ∈ a.hist ++ org ++ org', v < 256) → (∀ v ∈ out, v < 256) →
  Frame sum h a out org → Frame sum h' a out' org' → out ++ x = out' ++ y → h' = h ∧ out' = out ∧ org' = org ∧ y = x
end Zstd.Written
