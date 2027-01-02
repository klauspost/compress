import TCB.Whole
import TCB.Sync
import TCB.Call.Sync
import Zstd.Decode
/-! What our claims about `EncodeAll`, and about the parts of Go's decoder, mean for the decoder that upstream zstd publishes in Lean, `contrib/verified/spec`. That one is a program, not a description, and refuses more than Go does. -/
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

/-! ### The decoders of sequences
`decode`, `executeSimple` and `decodeSyncSimple` have claims in `TCB/Dec.lean`, `Exe.lean` and `Sync.lean`. This says that upstream's decoder does the same with the same block. -/
/-- Upstream's own `buildTable` makes the table `t` of the probabilities of `k`. It wants two codes or more. -/
inductive Builds : Kept → Fse.Table → Prop
  | rle {k} : Builds (.rle k) (.rle k)
  | fse {L c t} : Fse.Valid L c → Fse.buildTable c L = .ok t → Builds (.fse L c) t
/-- What upstream's `decodeCompressedBlock` does with `n` sequences once it has the tables `t` and the literals: `bs` is the bitstream, and the block makes at most `most` bytes. -/
def run (t : Part → Fse.Table) (bs : ByteArray) (n window most : Nat) (h : History) (lits : ByteArray) (prev : Prev) : DecodeResult (Array UInt8 × Execution.Reps) := do
  let r ← Bits.BackwardBits.fromBytes .sequences bs
  let q ← Sequences.decodeSequences (t .ll) (t .off) (t .ml) r n
  Execution.executeSequences strictestConfig window most h lits q ⟨prev.r1, prev.r2, prev.r3⟩
/-- Go, with `g` and `b`, and upstream are in front of the same sequences. `g` is what `initialize` leaves for the bitstream `bs`, and has the tables of `k`. The frame has made `before`. The functions that
have claims get a dictionary only if the block ends within the window, and it is then added to the window: `canUseDictAsHist`. The loops in `execute` and `decodeSync` use one for longer, and have no claims. -/
structure Fronts (g : In) (b : Sync.Block) (most : Nat) (k : Part → Kept) (t : Part → Fse.Table) (bs lits dict : ByteArray) (before : Array UInt8) (w : Nat) : Prop where
  stream : g.inn = nums bs ∧ g.inn.getLastD 0 ≠ 0 ∧ g.Begun (Huff.start g.inn)
  tables : ∀ p, Builds (k p) (t p) ∧ (k p).log = g.log p ∧ ∀ u, u < 2 ^ g.log p → (k p).cell p u = some (g.table p u)
  lits : b.lits = nums lits
  hist : b.his ++ b.out = nums dict ++ nums ⟨before⟩
  window : b.window = w + dict.size
  near : dict.size = 0 ∨ ∀ l x, g.decoded b.n b.lits.length = some (l, x) → x.p = 0 → made l + x.lits ≤ most → before.size + (made l + x.lits) ≤ w
/-- Upstream adds to the output what `out` has more than `old`, and then has the repeated offsets `r`. -/
def Adds (up : DecodeResult (Array UInt8 × Execution.Reps)) (old out : List Nat) (r : Prev) : Prop :=
  ∃ new, up = .ok (new, ⟨r.r1, r.r2, r.r3⟩) ∧ Exe.by8 out = Exe.by8 old ++ new.toList.map (·.toBitVec)
def Fails (up : DecodeResult (Array UInt8 × Execution.Reps)) : Prop := ∃ e, up = .error e
/-- **Upstream decodes the sequences of a block as Go does, and refuses them when Go does**: in one step, and in two. -/
def Agrees : Prop := ∀ (g : In) (b : Sync.Block) (most : Nat) (k : Part → Kept) (t : Part → Fse.Table) (bs lits dict : ByteArray) (before : Array UInt8) (window : Nat), Fronts g b most k t bs lits dict before window →
  let up := run t bs b.n window most (History.forBlock dict before window) lits g.prev
  (∀ out left r size, b.Done g most out left r size → Adds up b.out out r) ∧ (b.Refused g most → Fails up) ∧
  (∀ seqs r size, g.Done b.n b.lits.length most seqs r size → (∀ out left, Exe.Whole b.window seqs b.his b.out b.lits out left → Adds up b.out out r) ∧
    (Exe.Fails b.window seqs b.his b.out b.lits b.out.length → Fails up)) ∧ (g.Refused b.n b.lits.length most → Fails up)
section
open Go2Lean decgo
/-- The block that `decodeSyncSimple`'s contract speaks of. -/
abbrev block (s : sequenceDecs) (hist : Slice UInt8) : Sync.Block :=
  ⟨if s.dict.data.size = 0 then hist.data.toList.map (·.toNat) else s.dict.data.toList.map (·.toNat), s.out.data.toList.map (·.toNat), s.literals.data.toList.map (·.toNat), s.nSeqs.toInt.toNat, s.windowSize.toInt.toNat + s.dict.data.size⟩
/-- **`decodeSyncSimple` is in front of the same sequences as upstream** after `bitReader.init` (`begins`) and `initialize` (`started`), if two things hold that isn't proved of zstd: Go's tables are those of `k`, for which upstream builds the
same, and a dictionary is only used without a history and if the block ends within the window, which `canUseDictAsHist` checks. -/
def Fronted : Prop := ∀ (b : bitReader) (inn : Slice UInt8) (s t : sequenceDecs) (prev : Slice Int64) (w : Int64) (out hist : Slice UInt8) (cap : Int64) (k : Part → Kept) (T : Part → Fse.Table) (most : Nat),
  begins b inn → started b s t prev w out cap →
  (∀ p, Builds (k p) (T p) ∧ (k p).log = (inp t).log p ∧ ∀ u, u < 2 ^ (inp t).log p → (k p).cell p u = some ((inp t).table p u)) →
  (t.dict.data.size ≠ 0 → hist.data = #[] ∧ t.out.data.size + most ≤ t.windowSize.toInt.toNat) →
  Fronts (inp t) (block t hist) most k T ⟨inn.data⟩ ⟨t.literals.data⟩ ⟨t.dict.data⟩ (hist.data ++ t.out.data) t.windowSize.toInt.toNat
end

/-! ### The decoders of Huffman streams -/
/-- Go's table `T` and upstream's `t` are made of the same weights. The last one isn't in the input. Upstream works it out. -/
def Weighed (T : Huff.Table) (t : Huffman.Table) : Prop :=
  ∃ ws, Huff.Whole T.L ws ∧ Huff.Codes ws ∧ ws.length ≤ 256 ∧ Huff.Entries T.L ws T.entry ∧ Huffman.buildFromWeights ws.dropLast Huffman.frameMaxCodeBits = .ok t
/-- What upstream's `decodeLiterals` does with one stream of `n` bytes. -/
def oneStream (t : Huffman.Table) (bs : ByteArray) (n : Nat) : DecodeResult (Array UInt8) := do
  let r ← Bits.BackwardBits.fromBytes .huffman bs
  let (a, _) ← t.decodeStream r n
  return a
/-- **Upstream decodes Huffman streams as our claims about `Decompress1X` and `Decompress4X` say**, and refuses all others. For less than 6 bytes there are no four streams. -/
def Decompresses : Prop := ∀ (T : Huff.Table) (t : Huffman.Table), Weighed T t → ∀ (bs : ByteArray) (n : Nat) (a : Array UInt8),
  (oneStream t bs n = .ok a ↔ a.size = n ∧ (nums bs).getLastD 0 ≠ 0 ∧ Huff.Decodes T (Huff.stream (nums bs)) (Huff.start (nums bs)) (nums ⟨a⟩)) ∧
  (Literals.decode4Streams t bs n = .ok a ↔ a.size = n ∧ 6 ≤ n ∧ Huff.Decodes4 T (nums bs) (nums ⟨a⟩))

/-! ### The descriptions of tables -/
/-- **Upstream reads the description of an FSE table as we say it is written**, and refuses all others. `top` is the largest table log, and `most` the largest code, that are allowed. `used` is how many bytes it takes. The table
must have two codes or more: `buildTable` says so. For offsets, `most` is 30 in Go and 31 in upstream's decoder, so Go refuses a table that names code 31. -/
def Describes : Prop := ∀ (k : StreamKind) (bs : ByteArray) (top most used : Nat) (t : Fse.Table), top ≤ 9 →
  ((∃ r, Fse.decodeTable ⟨bs, 0, k⟩ top most = .ok (t, r) ∧ r.bytesConsumed = used) ↔
    ∃ L c, Input.Probabilities (nums bs) L c used ∧ L ≤ top ∧ c.length ≤ most + 1 ∧ Fse.buildTable c L = .ok t)
/-- The description of a Huffman table begins with no FSE table that names a weight above 11. Such a name has no use, because no weight is that large. Go doesn't look for one, and upstream refuses the table. -/
def Narrow (inp : List Nat) : Prop := ∀ L c n, inp.headD 0 < 128 → Input.Probabilities ((inp.drop 1).take (inp.headD 0)) L c n → n < inp.headD 0 → c.length ≤ 12
/-- **Upstream reads the description of a Huffman table as we say it is written**, if it is `Narrow`, and refuses all others. `rest` is what comes behind it. -/
def Unpacks : Prop := ∀ (bs : ByteArray) (rest : List Nat) (t : Huffman.Table),
  (∃ c, Huffman.decodeHeader ⟨bs, 0⟩ Huffman.frameMaxCodeBits = .ok (t, c) ∧ nums c.rest = rest) ↔
    ∃ ws, Huff.Taken (nums bs) ws rest ∧ Narrow (nums bs) ∧ Huffman.buildFromWeights ws.dropLast Huffman.frameMaxCodeBits = .ok t
end Zstd.Upstream
