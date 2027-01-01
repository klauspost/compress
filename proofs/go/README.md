# From Go to the assembly

`proofs/` shows that zstd's assembly does what its contracts say, if the Go code around it
keeps its side. This directory shows that the Go code does, for seven of the callers:

- zstd's `buildDtable`, which builds a decoding table from the description in a block
- huff0's `Decompress1X` and `Decompress4X`, which decode one Huffman stream and four
- zstd's `decode`, which decodes the sequences of a block, `executeSimple`, which makes the
  block's output from them, and `decodeSyncSimple`, which does both at once
- the loop in zstd's `encodeBlock` that writes the sequences of a block

It also shows that the functions that make the tables for these make the right ones: huff0's
`ReadTable`, with fse's `Decompress` for compressed weights, zstd's `initialize`, `genCodes`, `chooseComp`, `normalizeCountMax`, `buildCTable`, `writeCount`, and the
code for the predefined tables and those of one symbol. And it shows that huff0 writes Huffman coded data as
the format wants it: `buildCTableLog` makes the code, `appendHeader`, with fse's `Compress`, writes its table, and `compress1xDo` and
`compress4X` write the streams. `Compress1X` and `Compress4X` call these, and choose between a new table and the one that the decoder has.
Zstd's `encodeBlock` puts all of this together: the block that it writes gives a decoder the same bytes back, if the sequences that it gets are right.
`encode` does so too, where it writes a block in several parts, and `EncodeAll` writes a whole file from such blocks. `loadDict` reads the dictionary for it.

`proofs/check/check.py`, which CI runs, checks this too. `./check.py` checks only this, once the
other has run. The first run takes about half an hour.
Lean then runs a process for each thread, and one can need 7 GB of memory: `LEAN_NUM_THREADS` limits
them. After that, only a change to what is proved here takes long.

## What is proved

**Table building.** If zstd's `readNCount` returns no error, its probabilities and table log are the ones
that RFC 8878, 4.1.1, writes as the bytes that the reader has moved over. `buildDtable` then
leaves the decoding table that the RFC defines for them. The table log is at most 9, and at most 8 for offsets.
If `readNCount` returns an error, the input does not begin with such a table that zstd supports: one for
at most 36 literal length codes, 31 offset codes or 53 match length codes. The RFC allows a decoder
that limit for offsets. This is for input of any length, **if at least one byte follows the table**. In a
valid block one always does. Without one, `readNCount` can refuse a table that is right, or read it wrong.

**Huffman decoding.** Given a valid table, and input and an output buffer below 2^45 bytes:

- If huff0's `Decompress1X` returns no error, the output fits in the buffer and is what the
  stream decodes to, with no bits left over and none missing.
- If it returns an error, the stream is empty, or has no start, or decodes to nothing that fits.
- If `Decompress4X` returns no error, it fills the buffer to its capacity, and each quarter is what
  its stream decodes to. If it returns an error, the four streams decode to nothing of that size.
  This is for a buffer of 800 bytes or more, or a table log above 8. A smaller block goes to
  `decompress4X8bit`, which has no assembly, and nothing is claimed for it.
- Both leave the table of the `Decoder` as it is, also when they return an error.

`ReadTable` makes such a table, or returns an error: its codes are a prefix code that leaves no bits
unused, and all entries that begin with the same code are equal, which `Decompress4X` needs. It is the
table that RFC 8878, 4.2.1, makes from the weights that `ReadTable` read: each entry has the right symbol
and length. This is for any input below 2^48 bytes. The weights are the ones that the input begins with,
with 4 bits each or compressed by FSE, and `remain` is what follows them. If `ReadTable` returns an error, the
input does not begin with weights that make a table, unless huff0's `prepare` refuses the `TableLog` that
the caller has set in the `Scratch`. It also leaves the same code for the next block that an encoder writes with it, as `prevTable`: `coded` in `huffgo/contracts.go` says this. For compressed weights this is about tables of at most 64 states and
256 codes: RFC 8878, 4.1.1 and 4.2.1.2, allows no more.

**Sequences.** Given the tables, states, bit reader and repeated offsets that `initialize` sets up,
fewer than 2^40 sequences and bytes of literals, a window that is not negative, and buffers below 2^45
bytes (the stream, the history or dictionary, and the capacities of the literals and the output):

- If zstd's `decode` returns no error, the sequences and the new repeated offsets are the ones that
  the format says, all bits are used, and the block is not above the maximum size. If it returns an
  error, the format has no such block of that many sequences.
- If `executeSimple` returns no error, the output is the old output, what the sequences make, and the
  literals left over. If it returns an error, an offset reaches back further than the format allows.
  It needs of the sequences what `decode` ensures, as `Executes` says.
- If `decodeSyncSimple` returns true and no error, all of this holds of its output and repeated
  offsets, and the output is not above its limit either. If it returns an error, the format has no
  such block that fits: in the maximum size, in the limit, and, if the frame gives its size, in the
  rest of that and in the output. If it returns false, it has changed nothing, and zstd uses
  `decode` and `executeSimple`.
- Without an error, all three functions change only what this says of the fields of `sequenceDecs`, and the
  reader, `seqSize` and the capacities.

`initialize` sets these up if it gets good tables, repeated offsets that are not 0, and the reader that
`bitReader.init` leaves, which is proved to begin where the stream does. The first states are the ones
that the stream has. These tables are good, and give each code the meaning that Tables 16 and 17 of the
RFC, or for offsets its text, give it:

- those from `readNCount` and `buildDtable`
- the predefined ones, which have the probabilities of the RFC
- those of one symbol (`RLE_Mode`), where zstd returns an error for a symbol that is none of the codes it supports

**The input.** These decoders, `ReadTable`, `readNCount` and fse's `Decompress` leave the caller's input as
it was, on success and on error. That is also so while the assembly runs, and for the literals, which can be a
part of the input. Nothing is claimed for Go code that the proofs don't cover, such as `decompress4X8bit`.

**Writing sequences.** Given tables that have a code for each sequence, fewer than 2^40 sequences and
an output below 2^45 bytes, the loop in `encodeBlock` writes all sequences, from the last to the first,
with the bits that the format gives each. What was in the output stays there. That decoding these bits
gives the sequences back is proved in `proofs/Zstd/Enc/Inverse.lean`.

**The bitstream of a block.** `encodeStream` is the part of `encodeBlock` that writes this bitstream, with the loop in its middle. It gets 1 to 65,535
sequences with the codes of their numbers, an output below 2^38 bytes, and three tables. Each of these has every code that the sequences use, or it is for
one code, which all of them have. It adds one bitstream to the output and changes nothing in front of it. A decoder with the
same tables gets these sequences from it, with no bits left over, wherever they make sense: for repeated offsets and
literals with which no offset is 0 and no literals are missing. The probabilities of the tables stay as they are.
`TCB/Section.lean` says what the decoder does, and `encgo/stream.lean` proves this.

**What stands in front of it.** `encodeTables` is the part of `encodeBlock` that writes how many sequences there are, the three modes, and the
descriptions of the three tables. It gets 1 to 65,535 sequences whose numbers have codes, an output below 2^37 bytes, and for each table an encoder for
a new one, the encoder of the block before, and the one with the predefined table. It returns no error, and adds only these bytes to the output. RFC 8878
gives them one meaning, whatever comes behind them (`Bridge/FrontFacts.lean`): that number, and the tables that `encodeTables` returns. Each of these has the codes of all sequences, as `encodeStream` needs. The
table of the block before is only asked for if it is one that a decoder can use again. `encgo/tables.lean` proves this.

**The literals of a block.** `encodeLiterals` is the part of `encodeBlock` that writes the literals section. It gets at most 2^17 literals, an output below 2^36 bytes, the
`Scratch` that zstd keeps for huff0, and that of a dictionary if no block has used its table yet. It returns no error, and adds at most 3 bytes more than there are literals.
Take any decoder that has the table that the encoder could use again, or any at all if there is none:

- What it adds is a section for these literals and that decoder, by RFC 8878, 3.1.1.3.1: raw, one byte for all, or streams with a new table or the one that the decoder has.
- After it, the decoder again has the table that the encoder could use again, if there is one.
- If zstd does not use the section after all, that is so for the decoder without it. If huff0 made a new table, `RestorePrevTable` must go back to the old one first.

It leaves the literals and the dictionary's `Scratch` as they are. `TCB/Literals.lean` says this. `encgo/lits.lean` proves it from the contracts of huff0's functions, and `encgo/huff0.lean`
proves these from what `packgo` proves. No assembly is involved.

**Blocks without sequences.** `encodeLits` writes a whole block of literals alone. It gets the same as `encodeLiterals`, returns no error, and adds at most 3 bytes more than there are literals.
What it adds is a block of RFC 8878, 3.1.1.2, for each decoder that has the table that the encoder could use again: raw, one byte for all, or compressed, with no sequences. After it, the decoder
again has the table that the encoder could use again. If the block doesn't use the table of the dictionary, the next one still can, and until then the encoder has none of its own. `encodeRawTo` adds a raw block, and `encodeRLE` one for a byte
that is repeated, both for less than 2^21 bytes. `TCB/Block.lean` says this, and `encgo/blocks.lean` proves it.

**A whole block.** `encodeBlock` gets a block of at most 2^17 bytes, the literals and sequences that make these bytes, an output below 2^35 bytes, the `Scratch`es as `encodeLiterals` does,
and the encoders as `encodeTables` does. It returns no error, and adds one block of at most 3 bytes more than it got. Take any decoder that has the tables that the encoder takes it to have, and
for which the sequences make these bytes:

- It can read the block, in only one way, whatever comes behind it, and gets these bytes. `Returned` and `OneBlock` in `TCB/Block.lean` say this.
- Afterwards it again has the tables that the encoder takes it to have, for the literals and for the sequences. `setPrev` keeps the ones that the block has used.
- Its repeated offsets are then those of the sequences. If zstd has written the bytes in the place of the sequences, they are those from before the block, and zstd goes back to them, but not after a
  block of one repeated byte.
- If the bytes are no longer than the largest block of the frame, the block is within that limit, before and after it is decoded: `Limits`.

`encgo/block.lean` proves this from the parts above, and `Bridge/OneBlock.lean` what a decoder gets.

**A block in parts.** `encode` gets what `encodeBlock` does, an output below 2^34 bytes, and, if it may split the block (`postSplit`), the repeated offsets that the match finder began with. A 0 there is
one that the match finder doesn't know. It returns no error, and adds one block or several, together at most 3 bytes more than it got. For any decoder that has the tables that the encoder takes it to have, and these offsets:

- It can read all of these blocks one after the other, and gets the bytes of the block. `Splits` in `TCB/File.lean` says this.
- Afterwards it again has the tables that the encoder takes it to have.

This is so wherever `splitParts` cuts: the estimates of the sizes can be any number. A part can be written without its sequences, and then a decoder doesn't have the repeated offsets that the match finder
counted on. `resolveReps` writes those offsets in full. If the parts are longer than one block can be, `restore` brings back the tables and offsets from before, and the block is written whole.
The contract doesn't say which repeated offsets `encode` leaves in `blockEnc`. `encgo/parts.lean`, `cuts.lean` and `whole.lean` prove this, with `Bridge/PartFacts.lean`.

**A whole file.** `EncodeAll` gets an input below 2^40 bytes, a `dst` below 2^33 bytes, and options as zstd allows them: a window of 2^10 to 2^29 bytes, blocks of at most 2^17 bytes that are no longer than the
window, and padding of at most 2^30. **If the match finder keeps its promise** (see "What is trusted"), then for an input of at least one byte:

- It adds one frame of RFC 8878, 3.1.1, to `dst`: a header, one block or many, and the checksum if it is on. `File` in `TCB/Whole.lean` says this.
- The header has the length of the input, the window, the number of the dictionary and whether there is a checksum, as `asked` in `TCB/File.lean` says. The length is left out only if it is below 256
  and the frame is not a single segment.
- A decoder that reads a frame from there, with the dictionary if there is one, gets the input, whatever comes behind the file. This is `OneFile`. A frame has only one content: `OneFrame`.
- With padding, the length of the result, with what was in `dst`, is a multiple of it. What is added for that is one skippable frame. Without padding there is none.
- It leaves the input and the dictionary as they are, and its encoder good for the next call.

For an empty input it adds a frame of no bytes, which every decoder can read, or with `WithZeroFrames(false)` returns `dst` as it is.

`src` and `dst` must not share memory, up to the capacity of `dst`, as the comment on `EncodeAll` says. The model has a copy of each, so the proof doesn't see it if they do. `EncodeAll(buf, buf[:0])` writes files that decode to other data.

The dictionary here is what the encoder has loaded: tables, repeated offsets and content. How long the result is, is not claimed.
`encgo/frame.lean` proves this of the header, `tail.lean` of the checksum and the padding, `loads.lean` of how a file begins, `files.lean` of the blocks and `file.lean` of the whole, with `Bridge/WholeFacts.lean` and `FileFacts.lean`.

**A dictionary.** `loadDict` gets fewer than 2^48 bytes. If it returns no error, they are a dictionary with tables, of RFC 8878, section 5, and `EncodeAll` can use what it returns. Any decoder that loads the same bytes has the tables,
the repeated offsets and the content that the encoder takes it to have. `Dictionary` in `TCB/File.lean` says what such a decoder has, and `dictionary` in `encgo/contracts.go` states the claim. Nothing is claimed if it returns an error,
so not that it takes every dictionary, and nothing of the tables that it makes for zstd's own decoder. `encgo/fresh.lean` proves this of `newDictSeqEncoder`, `reads.lean` of the byte reader and `dicts.lean` of `loadDict`, with `Bridge/DictRead.lean`.

**Upstream's specification agrees.** Upstream zstd describes the format in Lean as a decoder, in [`contrib/verified/spec`](https://github.com/facebook/zstd/tree/dev/contrib/verified/spec).
Its strictest form, `decodeStrict`, reads every file that `EncodeAll` may write, `File`, with a dictionary or without, and returns the input: `Zstd.Upstream.decoded`. So two
descriptions of the format, by different authors, agree on these files. This holds if:

- the window is below 4 GiB, or the frame is a single segment, and the input is below 2^64 - 2 bytes. The limits above ensure both
- the checksum, if there is one, is upstream's XXH64 of the input. Nothing here proves that of Go's
- a dictionary with tables also keeps two rules that `loadDict` doesn't check: the table for the Huffman weights names no weight above 11, even one that isn't used, and each FSE table has two codes or more. Upstream
  refuses a dictionary that breaks one. `Strict` also leaves out two kinds that both read: a spare half byte behind the weights that isn't 0, and a stream of weights that ends within the bits of a state
- a dictionary that is only content has the number 0. `WithEncoderDictRaw` takes others, and upstream then says that the number is wrong
- the decoder gets this file and nothing else, and the file isn't empty. With `WithZeroFrames(false)`, nothing is written for an empty input, and upstream refuses that

`Bridge/UpstreamTables.lean`, `UpstreamBlock.lean` and `UpstreamFile.lean` prove it.

The parts of the decoders agree too, as far as our claims go. For the same input, upstream's decoder does what the claims about these functions say, and it has an error where they say that nothing can be decoded:

- `decode`, `executeSimple` and `decodeSyncSimple`: the same bytes and repeated offsets for the sequences of a block, `Zstd.Upstream.agrees`. Each FSE table must have two codes or more, and with a dictionary the block must
  end within the window, because that is as long as these functions get one (`canUseDictAsHist`). The theorem starts from what `initialize` leaves, `Fronts`.
  For `decodeSyncSimple` that follows from the contracts of `bitReader.init` and `initialize`, `Zstd.Upstream.fronted`, except for two assumptions: Go's tables are those that the block describes, and upstream builds the same ones, and
  a dictionary is used only without a history, and only if the output so far and the longest block fit in the window. The code checks the second in `canUseDictAsHist`. For `decode` and `executeSimple` it isn't proved
- `Decompress1X` and `Decompress4X`: the same bytes for one stream and for four, `Zstd.Upstream.decompresses`. Upstream refuses four streams for fewer than 6 bytes
- `readNCount` and `ReadTable`: the same descriptions of tables, `Zstd.Upstream.describes` and `Zstd.Upstream.unpacks`, but for those that upstream refuses: an FSE table with one code, and a table for Huffman weights that names one above 11.
  This is for the same largest code. For offsets Go allows 30 and upstream 31, so Go refuses a table that names code 31, even if no sequence uses it

`Bridge/UpstreamDecode.lean` and `UpstreamRead.lean` prove this, and `TCB/Upstream.lean` states all of it. **Nothing compares whole blocks or frames that Go decodes**, because nothing here is claimed about the code that puts these parts together.
There Go refuses offset code 31, which upstream and C read. Otherwise Go accepts more: besides the tables above, a match that begins at or behind the end of the window and still reaches the dictionary, in a block that begins no later than that end, which the loops in
`execute` and `decodeSync` copy, a compressed block that is longer than a small frame of a single segment, a frame that says that it has 2^64 - 1 bytes, and a byte repeated 0 times in a frame of 0 bytes.

**A new encoder.** What a call of `EncodeAll` leaves is what the next one needs, and the first call finds it too. `initPredefined` makes the tables of RFC 8878, 3.1.1.3.2.2, for the encoder, with the
extra bits of their codes, and `blockEnc.init` makes encoders and a `Scratch` that `encodeAll` can start with. `encodeNew` calls `encodeAll` with these. Its contract asks only for the options, the match finder and
the dictionary, and promises the same file. `encgo/new.lean` proves this.

**Encoding tables.** Given probabilities that `readNCount` would accept, for at most 255 symbols,
`buildCTable` returns no error, and its tables fit the decoding table that RFC 8878 defines for the
same probabilities: from the state and bits that they give for a symbol, a decoder gets that symbol
and the state before it. The place that `cState.init` looks at for the last code of a block has a state for that
code. `encgo/ctable.lean` and `Bridge/CodeFacts.lean` prove this. No assembly is
involved. Such tables are what the loop in `encodeBlock` needs, for codes with a probability above 0, not too many
extra bits, and a first state that is in the table: `FitsOf` says this.

**Probabilities for a block.** `normalizeCountMax` gets how often each code comes in a block of 1 to 65,535 sequences,
for at most 53 codes, and a limit of 8 or 9 for the table log. It returns no error. If `maxCount` is the number of sequences,
it sets `useRLE`, and nothing is claimed of the probabilities, their log and the tables. If not, each code that comes has a
probability, no other code has one, they fill a table within the limit, and `buildCTable` has made its tables for them.
`writeCount` then leaves the encoder as it is, and adds to the output what says which table comes, and nothing more: the description of the probabilities as RFC 8878, 4.1.1, has it, one byte for a block with one
code, or nothing if the decoder has the table. For a description, the last probability must not be 0. `encgo/norm.lean`,
`share.lean` and `count.lean` prove this. How well the probabilities fit the counts is not claimed: this only changes how
short the output is.

**Codes and their counts.** `genCodes` gets 1 to 65,535 sequences, with literal lengths below 2^17, match lengths from 3 to 2^17 + 2 and offsets from 1 to 2^31 - 1:

- each sequence gets the three codes that RFC 8878, 3.1.1.3.2.1.1, gives its numbers, and nothing else of it changes
- each of the three encoders gets the histogram of its codes: how often each comes, where the last one is, and how often the most frequent one comes

`encgo/codes.lean` proves this, and that `chooseComp` can take each of these histograms, with the code of the first sequence as the one for a block with one code.

**Choosing a table for a block.** `chooseComp` gets the same counts, with the largest of them and a code `rle` of the block, the encoder `prev` of the block before and the
predefined one, which it leaves as they are. It returns no error, and one of these:

- the predefined table or the previous one, only if it has each code that comes
- the table for a block with one code, only if `rle` is the only one of the block
- a new table, as `normalizeCountMax` makes it, with a table log from 5 to the limit

`approxSize` returns 2^32 - 1 for a table that lacks a code. The proof shows that every other estimate stays below that, also where Go's
sums overflow. Which of the possible tables is the smallest is not claimed. `encgo/pick.lean` and `choose.lean` prove this.

**Extra bits.** `setBits` gives each symbol of a new table the number of extra bits from a list, or its own number without a list. It leaves a table
that is used again, and the predefined ones, as they are, never changes the list, and changes nothing else but `maxBits`. `encgo/bits.lean` proves this.

**Smaller steps.** `encodeBlock` rests on these too:

- `encgo/bits.lean`: the bit writer adds, flushes and closes the bits that it is told to, and `cState.init` and `cState.flush` begin and end the stream with the states of the tables
- `encgo/header.lean`: the headers of a block and of its literals have the bytes of RFC 8878, 3.1.1.2 and 3.1.1.3.1.1, which `TCB/Header.lean` writes down

**Making a Huffman code.** huff0's `buildCTableLog` chooses the code from how often each symbol comes. Given 2 to 256 symbols of which the last
and at least one other are used, counts that add up to at most 2^19 - 2, and a limit of 1 to 11 bits that is enough for that many used symbols:

- Exactly the symbols that are used have a code. The lengths are those of a complete code, and none is above the limit.
- `actualTableLog` is the length of the longest.
- The code of each symbol is the one that a decoder has for it, by RFC 8878, 4.2.1.
- It returns no error, and does not change the histogram.

`Chosen` in `Bridge/TreeSpec.lean` says this. Nothing is claimed of how short the codes are: a code that is right but compresses badly would pass. No assembly is
involved. `treego/tree.lean` proves it, with `sort.lean` for `huffSort` and `height.lean` for `setMaxHeight`.

**Writing a Huffman table.** huff0's `appendHeader` writes the lengths of a table's codes in front of a block, as
weights. Given 2 to 256 symbols, codes of at most 11 bits, and `dst` below 2^45 bytes:

- If it returns no error, it has added to `dst` a header that RFC 8878, 4.2.1, allows for the weights of
  that table, and nothing else.
- If it returns an error, the result is `dst`, and the table has more than 129 symbols.
- It does not change the table, or `dst`, or the histogram, table logs and tables in the `Scratch`.

`TCB/Written.lean` says what a header may be. It is stricter than what `ReadTable` takes, because other decoders
refuse more than Go does: compressed weights have at most 12 codes and 64 states, use at least two codes, and end exactly
where their stream does. A half byte that is left over is 0. If the lengths are those of a complete
code, and the last symbol has a code, then a decoder can take only one list of weights from the header, whatever
follows it, and gets the same lengths from them: `readBack` in `Bridge/WrittenFacts.lean`. `buildCTableLog`
makes such a code.

This is about fse's `Compress` only as `appendHeader` calls it: with at most 255 weights, their histogram,
and a `TableLog` of 6. Nothing is claimed for other callers. It leaves its input as it was. If it returns an error, nothing is said
of its output. No assembly is involved here.

**Writing Huffman streams.** `compress1xDo` writes one stream, and `compress4X` four with their sizes. Given a complete code of at most 11 bits, as
`buildCTableLog` makes it, input below 2^30 bytes in which each byte has a code, and output below 2^30 bytes:

- `compress1xDo` adds one stream to `dst`. With the table that a decoder makes from the lengths of the codes, it gets the input from that stream, and no bit
  is left over or missing. This is what `Decompress1X` is proved to do with such a stream.
- If `compress4X` returns no error, it has added three sizes and four streams, as RFC 8878, 4.2.2, wants them, to `s.Out`, and a decoder gets the input from them.
- If it returns an error, nothing is said of `s.Out`.
- They do not change their input or the table.

`TCB/Coded.lean` says this, and `streamgo/stream.lean` and `four.lean` prove it. No assembly is involved.

**Compressing with huff0.** `Compress1X` and `Compress4X` put this together. Given a `Scratch` that is new, or that such calls have used, and an input of at least one byte:

- If they return no error, the output is shorter than the input. With a new table, it is a header and streams: a decoder can take only one table from it, and gets
  the input back. If `reUsed` is true, it is streams alone, for the table that a decoder has from the last output with one. With `ReusePolicyNone` that never happens.
- `ErrUseRLE` means that all bytes of the input are the same. `ErrIncompressible` promises nothing of the input. Any other error means more than 2^18 - 1 bytes, or a
  `TableLog` that is neither 0 nor 5 to 11.
- Whatever they return, the `Scratch` is good for the next call. The table that it would use again, if there is one, is one that the decoder has, as long as the output with it was used.
  If it wasn't, `RestorePrevTable` goes back to the table from before. There is none with `ReusePolicyNone`, or after `ReusePolicyPrefer` has dropped it and the new one failed.
  `RestorePrevTable` also says whether there is a table, and `TransferCTable` takes that of another `Scratch`.
- They do not change their input.

`TCB/Packed.lean` says this, `packgo/call.lean` proves it of the calls, and `Bridge/PackedFacts.lean` proves what follows for a decoder. Nothing is claimed of how well they compress.
No assembly is involved.

None of these functions reads or writes outside its slices and arrays, and all of them end
(`decompress4X8bit` aside). The results hold on amd64 and arm64. There are four steps, and
`All.lean` puts them together:

| Step | Table building | Huffman decoding | Reading sequences | Writing sequences |
|---|---|---|---|---|
| The Go code before the call does its part | `zstdgo/main.lean`; `tables.lean`, the other tables | `huffgo/main.lean` and `main4.lean`, the bit reader; `readtable.lean`, the table; `fsego/main.lean`, compressed weights | `decgo/start.lean`, the reader and the states; `decode.lean`, `execute.lean`, `sync.lean` | `encgo/main.lean` |
| That is all that the assembly asks for, and what it promises gives the result | `zstdgo/join.lean` | `huffgo/dec.lean` and `dec4.lean` | `decode.lean`, `execute.lean`, `sync.lean` | the same |
| The assembly keeps that promise, on Verified Garbage's models of both processors | `Bridge/Fill.lean` | `Bridge/Huff1.lean` and `Huff4.lean` | `Bridge/Dec.lean`, `Exe.lean`, `Sync.lean` | `Bridge/Enc.lean` |
| So the contract that the Go proofs use holds | `Bridge/Contracts.lean` | the same | the same | the same |

The Go code is the library's own. `annotate.py` copies it from `zstd/`, `huff0/` and `fse/` each time,
and adds contracts and loop invariants as comments.
[go2lean](https://github.com/kitproj/go2lean) translates it.

## What is trusted

- go2lean's translation of Go into Lean, and Verified Garbage's models of the processors.
- That a Go call of an assembly function is a run of its machine code. go2lean sees only a contract for each of the
  11 functions. `Bridge/Contracts.lean` proves each contract, `X.contract`, from the theorems about the assembly and one
  assumption, `X.IsAsm` in `TCB/Asm.lean`: that the call begins with Go's values in memory, at the pointers and sizes that the
  `At…` and `Holds…` in `TCB/Call/` say, in objects that do not overlap, and that it returns what the
  code leaves there. It says this only if the input, the tables, the sequences, the history and the literals are in memory as they
  were, and all else that the result takes from before the call, such as the other fields of `sequenceDecs`. The proof of the
  contract shows that they are, from the machine code. So that no assembly function changes them is
  proved. The words of a contract need no such trust: a wrong one would have no proof.
- Nothing here proves an `IsAsm`. So it is trusted, and not proved, that the Go code that fills in the context
  passes the right pointers, that what they point to does not overlap, and that `decodeAsm`, `executeSimpleAsm`
  and `decodeSyncAsm`, which choose the function for the processor, take the one that their last arguments ask for.
  Each speaks only of arguments that a real call can have: slices that are not empty where Go takes the
  address of the first element, arrays of the length that Go's have, and sizes that fit in memory together.
- `annotate.py` has a hash of each of these: the functions that fill in a context or choose a function, the
  contexts, the loads of the next item, and the functions that the changes to `ReadTable` and fse's `Decompress` leave out
  (both `prepare`, `cleanup`, `allocDtable` and `unread`; those to fse's `Compress` leave out two of them), `Histogram`, which those to `genCodes` leave out, and the loads and the store of `internal/le`, with the `//go:build` line of its file. It stops when one changes, so that somebody reads it again.
- That the tables that are variables in Go, such as `llCodeTable`, never change. The model takes them as constants. `annotate.py` stops if anything in the package does more with one than read an entry of it.
- That `Load32` and `Load64` of `internal/le`, which use `unsafe`, and `Uint64` of `encoding/binary` in fse load what
  is at the index, and that `Store64` of `internal/le` writes its 8 bytes there, the lowest first, and nothing else. That the index is inside the slice is proved.
- That `ReadTable`'s call of `fse.Decompress` is a run of the function that is proved in `fsego/`: `IsCall` in
  `TCB/Call/Weights.lean`. It says that the call sets the limit of 255, gives `s.huffWeight` for the output, and finds
  up to 255 weights there. It speaks of any input, which is more than that call
  needs. `Scratch.fseWeights.possible` proves that some function is such a call, and `Scratch.fseWeights.contract` the rest.
- That three calls in huff0's `compress` are runs of functions that are proved in packages of their own: those of `buildCTableLog` (`treego/`), of `cTable.write`, which calls `appendHeader`
  (`fencgo/`), and of `compress1X` or `compress4X` (`streamgo/`). `TCB/Call/Pack.lean` has an `IsCall` for each. It says which fields of the `Scratch` the function gets, and that the call
  leaves the others: the `Scratch` of its package has only the fields that it uses, so its code could not be translated if it used another. `calls_possible` proves that some functions are
  such calls, and `X.contract` the rest.
- That zstd's calls of huff0's `Compress1X`, `Compress4X`, `RestorePrevTable` and `TransferCTable` are runs of the functions that are proved in `packgo/`: the `IsCall`s in `TCB/Call/Literals.lean`.
  They say that the `Scratch` there is the same, and so are the errors. `huff0_possible` proves that some functions are such calls, and `X.contract` in `encgo/huff0.lean` the rest.
- That `loadDict`'s call of huff0's `ReadTable` is a run of the function that is proved in `huffgo/`, with a new `Scratch`, and that its calls of `readNCount` are runs of `readAndBuild` in `zstdgo/`: the `IsCall`s in `TCB/Call/Dict.lean`.
  They say what a new `Scratch` has in the fields that `ReadTable` doesn't set, as `prepare` makes it. `dict_possible` proves that some functions are such calls, and `encgo/dictcall.lean` the contracts.
- That the output of a block, its literals, and the `Scratch` for huff0 with the output in it share no memory, and that of a dictionary shares none with them. `annotate.py` stops when a line of `encodeBlock` that names them changes.
- That `decompress4X8bit`, which decodes the small blocks of `Decompress4X`, leaves the input and the table of the `Decoder` as they are.
- That huff0's `estTableSize` and `minNewSize` return, and change nothing but the parts of the `Scratch` that `appendHeader` works in. They estimate sizes, to choose a table. Whatever they
  say, what is proved of the output holds. `annotate.py` has hashes of both and of what they call, and of `cTable.write` and `compress1X`.
- That zstd's `estLits` and `estSeqs` return, and change nothing but the fields of `blockSplit` that are for estimates. `annotate.py` has hashes of both, of huff0's `EstimateSizes`, of `newBlockSplit` and of `copyFrom`. And that
  a `blockSplit` shares no memory with the encoders, the sequences or the output: `annotate.py` stops when a line of `encode` or `splitParts` that names them changes.
- **What the match finders promise.** `parse` in `encgo/contracts.go` stands for them, and its contract is the one assumption about them: for whatever decoder has read the blocks so far, the literals and sequences
  that it returns make the next block, with offsets that stay inside the window or the dictionary. `Found` in `TCB/Whole.lean` and `Finds` in `TCB/File.lean` say this. If zstd may split the block, the repeated
  offsets that the match finder began with are those of the decoder, or 0. It also says that a match finder changes nothing else of the block and its encoders. A match finder that finds nothing keeps this promise: `Found.nothing`.
  A match finder also has to set `size` of the block to the number of bytes that it got. The model has that number itself, so `parse` doesn't say it.
- That each `Reset` of a match finder does to the block and its encoders what `resetBase` does, and nothing more. `annotate.py` has hashes of `resetBase`, `reset`, `initNewEncode` and `pushOffsets`. It stops when a `Reset` doesn't call
  `resetBase` once or does more to the block than to set `dictMargin`, and when a match finder has a `WindowSize`, `CRC`, `AppendCRC` or `Block` that is not in the model.
- That `initPredefined` has run before an encoder writes, and that nothing changes its tables later. `annotate.py` stops when `NewWriter` no longer calls it first, and when a line of zstd uses `fsePredefEnc` in a new way. It has a hash of `initPredefined`, as the model leaves out what is between the parts that it takes.
- That the options of an `Encoder` stay within the limits that the contract of `encodeAll` asks for. `annotate.py` has hashes of the functions that set them, and stops when the largest window or block changes.
- That the checksum is a number that depends only on the bytes of the input (`hashed`), and that `crypto/rand` gives as many bytes as it is asked for (`random`). If it fails, `EncodeAll` panics. `stale` stands for old memory with anything in it.
- That a function leaves its input as it was, where that is all a contract says: such a line is always true in Lean. It rests on go2lean, which
  refuses a function that writes to memory with a second name. It can't see the second name where `annotate.py` has put a copy in the place of shared
  memory. There are three such pairs in `appendHeader` and fse's `Compress`. For the input and the reader's copy of it, `Compress`'s contract says that the reader still has the
  input at the end. For the histogram, and for the output and that of the bit writer, `annotate.py` stops if there is anything new where the two are the same memory;
  and `compress` changes nothing in the `Scratch`. `compress1xDo` has two names for its output, and `compress4X` has them for its input: there too `annotate.py` stops at anything new.
  A contract speaks only of the start and the end, so a change that is undone in between would get past it. That is why `annotate.py` also has, for each function that uses
  shared memory where the model has a copy, the names of that memory and a hash of the lines that say them (`SHARED`). It stops when one of these lines changes or a new one
  comes, so that somebody reads them again. It also stops when a function that is not in `SHARED` would get such a copy for more than a loop
  that reads it or huff0's `estimateSize`, where go2lean refuses a write. That such a change is right is not proved.
- For the decoders it rests on go2lean alone, with no copy. A reader keeps the caller's memory, and its field has `//lean:reads`: go2lean refuses a write through that
  field, and one by another name while the reader can still be read. It takes a later write as a change of the parameter, and then the contract is false.
  For the calls of the assembly, the item on `Bridge/Contracts.lean` above is the proof.
- That the output of fse, and the `dst` of `appendHeader`, share no memory with the arrays in huff0's `Scratch`, and that its `cTable` and `nodes` share none with each other,
  and `nodes` has room for 513, as `prepare` gives it.
- That `cTable`, `prevTable` and `oldTable` share no memory with each other. `compress` can go back to `prevTable` after `buildCTableLog` has written `cTable`. In the model they are copies, so
  the proof does not see it. The code only swaps the three. `annotate.py` stops when a line of `Compress1X`, `Compress4X`, `compress`, `compressReused`, `RestorePrevTable` or `TransferCTable` that
  uses the `Scratch` changes, and when the code of any other function gives one table a second name.
- That the three encoders that zstd's `chooseComp` gets share no memory: neither the encoders nor the slices in their `ct`. That is also so for the three of `genCodes`: for literal lengths, offsets and match lengths. `chooseComp` makes its new table in the memory of `cur`, and can return `prev` or the
  predefined one after that. In the model each has its own, so the proof does not see it. zstd copies a table from one encoder to another, and never the slices.
- That the input of `compress1xDo` and `compress4X` shares no memory with the output or the room behind it, and that `cTable` has room for 256. A caller that
  compresses a part of the `Scratch`'s last output again breaks the first, and gets wrong data.

The words of what is proved are in `TCB/`, in the files `contracts.go`, and in what `annotate.py` puts in front of a function that this page makes a claim about:

| File | What it says |
|---|---|
| `TCB/Input`, `Weight`, `Fse`, `Start` | Which tables the input describes, and where the sequences begin |
| `TCB/Huff`, `Dec`, `Exe`, `Sync` | What it is to decode Huffman streams and sequences, in Go's terms |
| `TCB/Written`, `Coded`, `Packed` | What huff0 may write, and when a decoder gets the input back |
| `TCB/Enc`, `Code` | The same for sequences, and for their encoding tables |
| `TCB/Counts` | When probabilities are good for the counts of a block, and that they are written as the RFC says |
| `TCB/Header`, `Literals`, `Section`, `Block` | What a block is: its header, the literals, and the sequences with their tables |
| `TCB/File`, `Whole` | What a frame is, with a dictionary or without, what the match finders promise, and what `EncodeAll` writes |
| `TCB/Steps` | What one claim gives the next |
| `TCB/Upstream` | When upstream's decoder must read a file of `EncodeAll`, and how its parts agree with ours. Only the claims in `Zstd.Upstream` use it |
| `TCB/Asm`, `Call/`, `Values` | That a call is a run of the machine code, and where it finds Go's values |
| `contracts.go` in each package | The same words for go2lean, and the contracts of the functions that it takes as given |

`check.py` follows the claims to every definition that they use, and fails if one is in another file. `contracts.go` also has the few functions that a cut puts in the place of code. Their bodies must do what that code does, and `annotate.py` stops if one of
them is anywhere else. `helpers.go` has what only the proofs need.
The packages `fsego`, `fencgo`, `treego` and `streamgo` have no claims of their own in that check: what the proofs of `huffgo` and `packgo` take from them ends up in the claims
there. So what this page says of `buildCTableLog`, `appendHeader`, `compress1xDo` and `compress4X` alone is in the files that it names, and not all of these are in `TCB/`.

## What is left out or changed

go2lean cannot translate all of the code yet. `CUTS`, `HCUTS`, `DCUTS`, `ECUTS`, `FCUTS`, `WCUTS`, `APCUTS`, `TREECUTS`, `STREAMCUTS`, `PACKCUTS`, `SCUTS`, `ACUTS`, `DICTCUTS` and `NEWCUTS` in `annotate.py` list
every change with its reason, and `./annotate.py -v` prints the reasons.

In `readNCount`, the last line, `s.buildDtable(&symbolExtX[t])`, is taken out. `readAndBuild` in
`contracts.go` makes the call instead, for any table of 53 entries, which it has as a
parameter. `initPredefined` writes `symbolExtX` in a `sync.Once`, so a proof cannot take its values as
constants. Its code is here as functions that return what it writes: `literalLengthRows`,
`offsetRows`, `matchLengthRows`, `extRows` and `predefined`. They are right for each of the three
tables. So nothing here says that `readNCount` passes the right one of them, or that
`initPredefined` has run and nothing else writes to them. What it makes for encoding is in `encgo/`. Left out is
where it puts the decoding tables, with their `preDefined`.

In `Decompress1X`:

- The output is new memory, and its capacity is the parameter `room`. In huff0, both are those of `dst`.
- The code that fills in the context for the assembly is taken out, and the calls get slices.
- The `sync.Pool` of a `Decoder`, which this function does not use, is left out.
- One call of `close` whose result is not used is taken out, and the last `return` is two statements.

In `Decompress4X`:

- The four readers are in a slice, not an array.
- The length of `dst` stands for its capacity, and the result is a copy of `dst`.
- The rest of the output after the assembly is `dst` from an offset on, where huff0 has a second slice.
- The code that fills in the context is taken out here too.

In `ReadTable`:

- `prepare` is left out. So is the `Scratch` that it returns, which is the one that it gets.
- `cTable` is new memory, where huff0 uses that of `prevTable`. `prevTable` gets it behind the loop, not before. `room` and `keys` stand for this.
- The loops over the weights, and the two that write an entry, are functions of their own.
- The call of `fse.Decompress` is `fseWeights`, a function of its own.
- `*rank` is written out as `rankStats[w]`, and parts of the input are the results of two functions, `after` and `before`.

In fse's `Decompress`:

- `prepare` and `cleanup` are left out. They set what the size of the output and encoding need, and drop pointers.
- The byte reader and the bit reader are variables, not fields of the `Scratch`. The second gets its part of the parameter, which is the memory of the first.
- The table and the scratch memory are new, where fse can use old memory.
- The two decoders get the bit reader and the table as parameters, not as fields.
- The end of the last loop returns what stands behind the loop, where fse has a `break`.

In `initialize`, the reader, the output and each decoder's table are copies, and the text of an error that it
wraps is left out.

In `decode`, `executeSimple` and `decodeSyncSimple`:

- The assembly gets what the context has as parameters, and returns what it leaves there. The code
  that fills in the context is taken out, and so is the choice to prefetch, which changes no result.
- The fields `outCap` and `litCap` stand for the capacities of `out` and `literals`. After `append`,
  `outCap` is the least that Go guarantees.
- `executeSimple` puts the longer output in new memory, where zstd reslices the old. So does
  `decodeSyncSimple`.
- The debug output is left out.

Of `encodeBlock`, the loop that calls the assembly is here as a function `encodeSeqs`: its parameters
are the variables that `encodeBlock` has there. The copy of the loop in Go that the debug output uses is left
out. `grow` stands for `slices.Grow` and the reslice after it, and gives the least capacity that Go
guarantees, in new memory.

The lines around that loop, from the start of the bit writer to its end, are the function `encodeStream`:

- What it uses of `blockEnc` are its parameters, and it returns the output.
- `setBits` gets copies of its lists, and the loop copies of the tables. Nothing changes these from there on, and `annotate.py` stops if a line that names them changes.
- `full` stands for the output up to its capacity, with anything behind its length.
- What only runs with `debugSequences` is left out.

The lines in front of these, from the number of sequences on, are the method `encodeTables`:

- The output and the nine encoders are parameters, and it returns the output, the three encoders that are chosen and their modes.
- `chooseComp` gets an empty slice for the description that it only measures, where zstd gives it the room behind the output.
- What only runs with `debugEncoder`, or behind `if false`, is left out.

The lines in front of those, from `b.setLitOptions()` on, are the method `encodeLiterals`:

- The output, the literals and the two `Scratch`es are parameters. It returns the output, how long a compressed section is, and whether there is a new table.
- What it uses of huff0 is in this package, with `huff0` in front of its name. The `Scratch` has the fields that it has in `packgo/`.
- `out` is a copy of what huff0 returns, which is a part of the `Scratch`.
- `switch err` compares in each case, and what only runs with `debugEncoder` is left out.

The rest is `encodeBlock` itself, which calls these three:

- What it uses of `blockEnc` are its parameters. It returns the output, whether zstd sets `dictLitEnc` to nil, and `popped`, which stands for the calls of `popOffsets`.
- An encoder that is chosen is a copy, and so are the two that `setPrev` exchanges. `own` puts the copy back, and the mode says which encoder it is, where zstd compares pointers.
- The header with the size is written on its own and then put in its place.
- `org` is not nil. Only `SnappyConverter` gives nil, and nothing is claimed for that.
- `compareSwap`, a function inside `setPrev`, is a function of its own.

In `encode` and what it calls to split a block:

- What it uses of `blockEnc` are its parameters, as in `encodeBlock`. The loop over the parts is a function of its own, `encodeParts`.
- `estLits` and `estSeqs` stand for the functions of these names, which estimate sizes. The model has any number in their place.
- What `save` keeps is a struct of its own, `splitSaved`, and `put` stands for `copyFrom`.
- The sequences of a part are a copy, which goes back behind `encodeBlock`. `unused` stands for `dictLitEnc`, which is nil once a part has used that table. Loops go by the index.
- `testCuts`, which only tests set, is left out.

In `EncodeAll`, which is `encodeAll` here, and what it calls:

- What it uses of the `Encoder`, of the match finder and of its block are parameters. So nothing is said of `Encoder.initialize`, or of the pool that `EncodeAll` takes an encoder from. The jobs of a stream with `WithConcurrentBlocks` use the encoders of the same pool.
- `parse` stands for `Encode` and `EncodeNoHist` of the match finders, and `begin` for what `Reset` does to the block and its encoders. What an input of one block needs is a function of its own, `encodeOne`.
- The output of a block is new memory, and `src` and `dst` are copies in the loop over the blocks. Room that is only made in advance is left out.
- The checksum is that of the whole input at once, where zstd adds one block after the other.
- The four bytes of `frameMagic` are written out, and so are those of the dictionary's number. The numbers in the text of an error are left out.
- `seed`, a function inside `seedPrevFromDict`, is a function of its own, and `copy` is a loop there.

In `loadDict` and `newDictSeqEncoder`:

- The tables that only a decoder uses are left out. What `readNCount` reads goes to variables with the three fields that are needed, `decoded`.
- `readDec`, a function inside `loadDict`, is a function of its own. The reader gets a copy of the input.
- The three entries of `bitTables` are written out. The numbers in the text of an error are left out.

In `initPredefined` and `blockEnc.init`, for a new encoder:

- `predefProbs` and `predefinedEnc` are the parts of `initPredefined` that make a table of `fsePredefEnc`. Each returns what it makes. `norm` is copied whole.
- `newCoders` is the part of `init` that makes the six encoders and the `Scratch`. The room for literals, sequences and the output is left out.
- `encodeNew` is not in zstd. It stands for the first call: a new `blockEnc` and `blockSplit`, and the results of the functions above.

`encodeLits` and `encodeRLE` are changed in the same way as `encodeBlock`. `encodeLits` also returns whether zstd sets `dictLitEnc` to nil.

In `buildCTable`:

- `allocCtable` always makes new tables, where zstd reuses large enough ones. The proof uses only their
  sizes, not what is in them.
- The local names `tableSymbol`, `table` and `symbolTT` are written out as the fields they stand for, and
  the loops over the first probabilities go over a copy of them.
- `for range v` is `for r := range v`, because the loop's invariant needs the number of the round.

In fse's `Compress`:

- `prepare` and `cleanup` are left out here too. They fill in a `Scratch` that has no histogram or `TableLog`, and huff0 gives both.
  So `countSimple` is never called, and nothing is claimed for it.
- The bit writer is a variable, and the two states get it and the tables as parameters.
- The part of `compress` before its loops and its four loops over the symbols are functions of their own. They get where to begin as a number.
- The tables and the output are new memory, where fse can use old memory.
- Loops over a part of an array go over a copy of that part, and `buildCTable` is changed as zstd's is.

In `appendHeader`, which is in `fencgo/` with other names for huff0's types:

- The `Scratch` has only the fields that the proof speaks of.
- The histogram and the weights that fse gets are copies, which `SetHistogram` and `setWeights` put back. In huff0 they are the same memory.
- What it adds goes to a copy of `dst`.

In `normalizeCountMax`, `normalizeCount2` and `writeCount`:

- Loops over a part of the counts go over a copy of that part.
- What only runs with `debugAsserts` is left out, and so are the numbers in the text of an error.
- `writeCount` writes to a copy of the output that it gets, and `grow` stands for the lines that make room, as in `encodeBlock`.

In `genCodes`:

- The sequences and the three encoders are parameters, and not fields of `blockEnc`.
- It writes to `llEnc.count` and the like, where Go has `llH`, a pointer to that field. `clear` is a loop, and the results of `histMax` get names.
- What only runs with `debugAsserts` is left out.

In the bit writer, `cState` and `setBits`:

- `cState` does not hold the bit writer and the table: `init` and `flush` get them as parameters. `reset` keeps a copy of the output.
- A slice that is nil counts as an empty one. Go tells them apart in `setBits`, which panics for an empty list, so its callers must give it nil or a list for all codes. Loops over a part of a slice count to its length, and get the element there.

In the headers of blocks and of literals:

- What only runs with `debugEncoder` is left out, and so are the numbers in the text of a panic.

In `chooseComp`, `approxSize`, `bitCost` and `setRLE`:

- `blockEnc` has only the two fields that `chooseComp` reads, and `hist` is a copy of the counts.
- What only runs with `debugEncoder`, `debugAsserts` or `forcePreDef` is left out.

In `buildCTableLog`, `huffSort` and `setMaxHeight`, which are in `treego/`:

- `nodes`, `huffNode` and `huffNode0` are written out as `s.nodes`, which begins at its second element here. The first, which stands behind the index -1, is a variable.
- The nodes and the table are new memory, where huff0 can use old memory.
- Loops over a part of an array go over a copy of that part, and the last loop goes over a copy of the table.
- Some conditions of loops have what `count` and `nbBits` return in the place of the call, and the search for a rank in `setMaxHeight` is a function,
  `nearest`. Otherwise go2lean does not say how these loops ended.

In `compress1xDo` and `compress4X`, which are in `streamgo/`:

- `full` stands for `s.cTable[:256]`. It says nothing of the entries behind the table.
- `grow` stands for `slices.Grow` and for the reslices to the capacity, in new memory. It says that there is room for what was asked, and not how much more.
- The parts of the input that `compress4X` hands on are copies.

In `Compress1X`, `Compress4X` and what they call, which are in `packgo/`:

- `s` is not nil. With nil, huff0 makes a `Scratch` and forgets it.
- The function that `compress` gets is a bool that says which it is.
- The tables and the parts of the output are copies. `before` stands for `prevTable[:prevLen]`, which grows back over what a second try has dropped.
- What `prepare` does with fields that the proof does not speak of is left out.
- The input is an argument of some functions that do not have it in huff0, for their contracts alone.

## What is not proved

- That the Go code between these functions passes on what each needs: that `prepareSequences` chooses the
  table that the block asks for, or the one of the block before (`Repeat_Mode`), and that the repeated
  offsets are never 0. A dictionary can bring its own, which `loadDict` checks.
- The streaming `Encoder`, which also calls `encode`, and `encodeAll` if all of its input fits in one block.
- After a block of one repeated byte, zstd has other repeated offsets than a decoder. That does no harm if no later block uses an offset from before it. That is a part of what the match finders promise. Between the parts of a block that `encode` splits, it is.
- That `EncodeAll` gets the dictionary as `loadDict` returned it. Options and pools hold it in between. And what `loadDict` leaves for zstd's own decoder: if that were wrong, zstd could not read files that use the dictionary.
- That `BuildDict` and `estSeqs`, which call `genCodes` and `chooseComp` too, give them what they need. That `encode` splits a block where it saves the most.
- The match finders: `enc_fast.go`, `enc_dfast.go`, `enc_better.go`, `enc_best.go` and `enc_ultra.go`, about 5,000 lines,
  and what they use from `enc_base.go` and `matchlen.go`. They describe a block as literals and copies of earlier bytes.
  If one describes it wrongly, the encoder can write a file that decodes to other data, or one that can't be decoded,
  and no proof here would notice. The checksum, which is on by default, shows the first when the file is decoded.
  Their proofs are left for later.
- huff0's `EstimateSizes`, `BuildCTable` and `compress4Xp`.
- The Go code around the xxhash functions, and that these compute XXH64. If they didn't, other decoders would refuse files with a checksum.

## Mistakes

CI does not run these. `./check.py --mistakes` plants 249 mistakes in the Go code or its contracts, a few for each function and each contract of the assembly. Lean must reject each
one, and the condition that it cannot prove must be the one that the mistake breaks.
It also plants sixty-one in the code of zstd, huff0 and fse itself, in a copy. Where the translation does not see
them, `annotate.py` must stop: at forty-four. The other seventeen write to the input of a decoder, or to huff0's
histogram, zstd's state table or its lists of extra bits through a second name, and go2lean must refuse to translate them.
Four definitions that are not in the trusted files are put among the claims, eight things that could change what a trusted text means are put in another file, and
four are written into `helpers.go` or a new file beside it. The check must name each. It must also name a new contract that has no proof.
`--all-mistakes` adds nine in `readNCount` and one in fse's `Decompress`, which take a few minutes each.
