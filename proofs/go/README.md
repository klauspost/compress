# From Go to the assembly

`proofs/` shows that zstd's assembly does what its contracts say, if the Go code around it
keeps its side. This directory shows that the Go code does, for seven of the callers:

- zstd's `buildDtable`, which builds a decoding table from the description in a block
- huff0's `Decompress1X` and `Decompress4X`, which decode one Huffman stream and four
- zstd's `decode`, which decodes the sequences of a block, `executeSimple`, which makes the
  block's output from them, and `decodeSyncSimple`, which does both at once
- the loop in zstd's `encode` that writes the sequences of a block

It also shows that the functions that make the tables for these make the right ones: huff0's
`ReadTable`, with fse's `Decompress` for compressed weights, zstd's `initialize`, `buildCTable`, and the
code for the predefined tables and those of one symbol. And it shows that huff0 writes Huffman coded data as
the format wants it: `buildCTableLog` makes the code, `appendHeader`, with fse's `Compress`, writes its table, and `compress1xDo` and
`compress4X` write the streams.

`proofs/check/check.py`, which CI runs, checks this too. `./check.py` checks only this, once the
other has run. The first run takes about half an hour, much of it for `readNCount`.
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

`ReadTable` makes such a table, or returns an error: its codes are a prefix code that leaves no bits
unused, and all entries that begin with the same code are equal, which `Decompress4X` needs. It is the
table that RFC 8878, 4.2.1, makes from the weights that `ReadTable` read: each entry has the right symbol
and length. This is for any input below 2^48 bytes. The weights are the ones that the input begins with,
with 4 bits each or compressed by FSE, and `remain` is what follows them. If `ReadTable` returns an error, the
input does not begin with weights that make a table, unless huff0's `prepare` refuses the `TableLog` that
the caller has set in the `Scratch`. For compressed weights this is about tables of at most 64 states and
256 codes: RFC 8878, 4.1.1 and 4.2.1.2, allows no more.

**Sequences.** Given the tables, states, bit reader and repeated offsets that `initialize` sets up,
fewer than 2^40 sequences and bytes of literals, a window that is not negative, and buffers below 2^45
bytes (the stream, the history or dictionary, and the capacities of the literals and the output):

- If zstd's `decode` returns no error, the sequences and the new repeated offsets are the ones that
  the format says, all bits are used, and the block is not above the maximum size. If it returns an
  error, the format has no such block of that many sequences.
- If `executeSimple` returns no error, the output is the old output, what the sequences make, and the
  literals left over. If it returns an error, an offset reaches back further than the format allows.
  It needs of the sequences what `decode` ensures, which `executes` in `decgo/lemmasx.lean` proves.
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

**Writing sequences.** Given tables that have a code for each sequence, fewer than 2^40 sequences and
an output below 2^45 bytes, the loop in `encode` writes all sequences, from the last to the first,
with the bits that the format gives each. What was in the output stays there. That decoding these bits
gives the sequences back is proved in `proofs/Zstd/Enc/Inverse.lean`.

**Encoding tables.** Given probabilities that `readNCount` would accept, for at most 255 symbols,
`buildCTable` returns no error, and its tables fit the decoding table that RFC 8878 defines for the
same probabilities: from the state and bits that they give for a symbol, a decoder gets that symbol
and the state before it. `encgo/ctable.lean` and `Bridge/CodeFacts.lean` prove this. No assembly is
involved. Such tables are what the loop in `encode` needs, for codes with a probability above 0, not too many
extra bits, and a first state that is in the table: `fits_of` in `Bridge/FitFacts.lean`.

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

`Bridge/WrittenSpec.lean` says what a header may be. It is stricter than what `ReadTable` takes, because other decoders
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

`Bridge/CodedSpec.lean` says this, and `streamgo/stream.lean` and `four.lean` prove it. No assembly is involved.

None of these functions reads or writes outside its slices and arrays, and all of them end
(`decompress4X8bit` aside). The results hold on amd64 and arm64. There are four steps, and
`All.lean` puts them together:

| Step | Table building | Huffman decoding | Reading sequences | Writing sequences |
|---|---|---|---|---|
| The Go code before the call does its part | `zstdgo/main.lean`; `tables.lean`, the other tables | `huffgo/main.lean` and `main4.lean`, the bit reader; `readtable.lean`, the table; `fsego/main.lean`, compressed weights | `decgo/start.lean`, the reader and the states; `decode.lean`, `execute.lean`, `sync.lean` | `encgo/main.lean` |
| That is all that the assembly asks for, and what it promises gives the result | `zstdgo/join.lean` | `huffgo/dec.lean` and `dec4.lean` | `decode.lean`, `execute.lean`, `sync.lean` | the same |
| The assembly keeps that promise, on Verified Garbage's models of both processors | `Bridge/Fill.lean` | `Bridge/Huff1.lean` and `Huff4.lean` | `Bridge/Dec.lean`, `Exe.lean`, `Sync.lean` | `Bridge/Enc.lean` |
| So the contract that the Go proofs use holds | `Bridge/Trusted.lean` | the same | the same | the same |

The Go code is the library's own. `annotate.py` copies it from `zstd/`, `huff0/` and `fse/` each time,
and adds contracts and loop invariants as comments.
[go2lean](https://github.com/kitproj/go2lean) translates it.

## What is trusted

- go2lean's translation of Go into Lean, and Verified Garbage's models of the processors.
- That a Go call of an assembly function is a run of its machine code. go2lean sees only a contract for each of the
  11 functions. `Bridge/Trusted.lean` proves each contract, `X.contract`, from the theorems about the assembly and one
  assumption, `X.IsAsm`: that the call begins with Go's values in memory, at the pointers and sizes that the
  `At…` and `Holds…` in the files of `Bridge/` say, in objects that do not overlap, and that it returns what the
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
  (both `prepare`, `cleanup`, `allocDtable`, `init` and `unread`; those to fse's `Compress` leave out two of them), and the loads and the store of `internal/le`, with the `//go:build` line of its file. It stops when one changes, so that somebody reads it again.
- That `Load32` and `Load64` of `internal/le`, which use `unsafe`, and `Uint64` of `encoding/binary` in fse load what
  is at the index, and that `Store64` of `internal/le` writes its 8 bytes there, the lowest first, and nothing else. That the index is inside the slice is proved.
- That `ReadTable`'s call of `fse.Decompress` is a run of the function that is proved in `fsego/`: `IsCall` in
  `huffgo/weights.lean`. It says that the call sets the limit of 255, gives `s.huffWeight` for the output, and finds
  up to 255 weights there. It speaks of any input, which is more than that call
  needs. `Scratch.fseWeights.possible` proves that some function is such a call, and `Scratch.fseWeights.contract` the rest.
- That a function leaves its input as it was, where that is all a contract says: such a line is always true in Lean. It rests on go2lean, which
  refuses a function that writes to memory with a second name. It can't see the second name where `annotate.py` has put a copy in the place of shared
  memory. There are three such pairs in `appendHeader` and fse's `Compress`. For the input and the reader's copy of it, `Compress`'s contract says that the reader still has the
  input at the end. For the histogram, and for the output and that of the bit writer, `annotate.py` stops if there is anything new where the two are the same memory;
  and `compress` changes nothing in the `Scratch`. `compress1xDo` has two names for its output, and `compress4X` has them for its input: there too `annotate.py` stops at anything new.
  A contract speaks only of the start and the end, so a change that is undone in between would get past it. That is why `annotate.py` also has, for each function that uses
  shared memory where the model has a copy, the names of that memory and a hash of the lines that say them (`SHARED`). It stops when one of these lines changes or a new one
  comes, so that somebody reads them again. That such a change is right is not proved.
- That the decoders leave their input as it was. The bit readers have a copy of it in the model, and the contracts do not speak of the caller's. It is true of the code today, and
  `annotate.py` stops when a line of a bit reader's file that says `in` changes, or a new one comes.
- That the output of fse, and the `dst` of `appendHeader`, share no memory with the arrays in huff0's `Scratch`, and that its `cTable` and `nodes` share none with each other,
  and `nodes` has room for 513, as `prepare` gives it.
- That `cTable`, `prevTable` and `oldTable` share no memory with each other. `compress` can go back to `prevTable` after `buildCTableLog` has written `cTable`, and the proof of
  `buildCTableLog` does not speak of `prevTable`.
- That the input of `compress1xDo` and `compress4X` shares no memory with the output or the room behind it, and that `cTable` has room for 256. A caller that
  compresses a part of the `Scratch`'s last output again breaks the first, and gets wrong data.
- The words of what is proved: the contracts of the Go functions, and the definitions in `contracts.go` in `zstdgo/`, `huffgo/`, `fsego/`, `decgo/`, `encgo/`, `fencgo/`, `treego/` and `streamgo/`;
  `Spec.lean`, `InputSpec.lean`, `HuffSpec.lean`, `DecSpec.lean`, `ExeSpec.lean`, `SyncSpec.lean`, `EncSpec.lean`,
  `StartSpec.lean`, `CodeSpec.lean`, `WeightSpec.lean`, `WrittenSpec.lean`, `TreeSpec.lean`, `CodedSpec.lean`, `Asked` in `TreeState.lean`, `upto` in `WrittenShare.lean`, `bytes` in `WrittenBits.lean`, `hist` in `TreeNode.lean`, `Sole` in `WeightTake.lean`, and `Codes`, `Taken` and `Bad` in `WeightInput.lean`, in `Bridge/`; `proofs/Zstd/Dec/Cell.lean`; and `Fse.lean`, `Huff.lean`, `Seq.lean`, `Exec.lean` and
  `Enc.lean` in `proofs/Zstd/Spec/`.

## What is left out or changed

go2lean cannot translate all of the code yet. `CUTS`, `HCUTS`, `DCUTS`, `ECUTS`, `FCUTS`, `WCUTS` and `APCUTS` in `annotate.py` list
every change with its reason, and `./annotate.py -v` prints the reasons.

In `readNCount`, the last line, `s.buildDtable(&symbolExtX[t])`, is taken out. `readAndBuild` in
`contracts.go` makes the call instead, for any table of 53 entries, which it has as a
parameter. `initPredefined` writes `symbolExtX` in a `sync.Once`, so a proof cannot take its values as
constants. Its code is here as functions that return what it writes: `literalLengthRows`,
`offsetRows`, `matchLengthRows`, `extRows` and `predefined`. They are right for each of the three
tables. So nothing here says that `readNCount` passes the right one of them, or that
`initPredefined` has run and nothing else writes to them. What it makes for encoding is left out too, and so is
where it puts the decoding tables, with their `preDefined`.

In `Decompress1X`:

- The output is new memory, and its capacity is the parameter `room`. In huff0, both are those of `dst`.
- The bit reader has a copy of the stream, not the stream itself.
- The code that fills in the context for the assembly is taken out, and the calls get slices.
- The `sync.Pool` of a `Decoder`, which this function does not use, is left out.
- One call of `close` whose result is not used is taken out, and the last `return` is two statements.

In `Decompress4X`:

- The four readers are in a slice, not an array, and each has a copy of its stream.
- The length of `dst` stands for its capacity, and the result is a copy of `dst`.
- The rest of the output after the assembly is `dst` from an offset on, where huff0 has a second slice.
- The code that fills in the context is taken out here too.

In `ReadTable`:

- What it needs only for encoding is left out: `prepare`, and the table `cTable`. So is the `Scratch` that
  it returns, which is the one that it gets.
- The loops over the weights, and the two that write an entry, are functions of their own.
- The call of `fse.Decompress` is `fseWeights`, a function of its own.
- `*rank` is written out as `rankStats[w]`, and the part of the input that is left is a copy.

In fse's `Decompress`:

- `prepare` and `cleanup` are left out. They set what the size of the output and encoding need, and drop pointers.
- The byte reader and the bit reader are variables, not fields of the `Scratch`, and have copies of the input.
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

Of `encode`, only the loop that calls the assembly is here, as a function `encodeSeqs`: its parameters
are the variables that `encode` has there. The copy of the loop in Go that the debug output uses is left
out. `grow` stands for `slices.Grow` and the reslice after it, and gives the least capacity that Go
guarantees, in new memory.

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
- The tables and the output are new memory, where fse can use old memory.
- Loops over a part of an array go over a copy of that part, and `buildCTable` is changed as zstd's is.

In `appendHeader`, which is in `fencgo/` with other names for huff0's types:

- The `Scratch` has only the fields that the proof speaks of.
- The histogram and the weights that fse gets are copies, which `SetHistogram` and `setWeights` put back. In huff0 they are the same memory.
- What it adds goes to a copy of `dst`.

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

## What is not proved

- That `ReadTable`'s table for encoding is right.
- That the Go code between these functions passes on what each needs: that `prepareSequences` chooses the
  table that the block asks for, or the one of the block before (`Repeat_Mode`), and that the repeated
  offsets are never 0. A dictionary can bring its own, which `loadDict` checks.
- That `buildCTable` gets valid probabilities with one for each code that a block uses (`genCodes`, `chooseComp`
  and `normalizeCount`), that `setBits` adds the right number of extra bits to its tables, that `cState.init`
  finds a first state in them, `setRLE`, and the rest of `encode`.
- That huff0 calls `buildCTableLog` with the right histogram, and `appendHeader`, `compress1xDo` and `compress4X` with the table that it made, or an old one
  that has a code for each byte; the headers of blocks and frames; and that the
  matches that the encoder finds are right.
- The Go code around the xxhash functions.

## Mistakes

CI does not run these. `./check.py --mistakes` plants mistakes in the Go code or its contracts:
four around the call in `buildDtable`, seven in `Decompress1X` and its bit reader, eight in
`Decompress4X` and `restoreFromAsm`, thirteen in `decode` and `executeSimple`, fourteen in `decodeSyncSimple`, seven in the
loop of `encode`, seven in the contracts of the assembly, seven in `buildCTable`, five in the predefined tables and those of one symbol, ten in
`ReadTable`, seven in compressed weights, twelve in `appendHeader` and fse's `Compress`, six in `buildCTableLog`, six in `compress1xDo` and `compress4X`, and six in `initialize` and the reader. Lean must reject each
one, and the condition that it cannot prove must be the one that the mistake breaks.
It also plants eighteen in the code of zstd, huff0 and fse itself, in a copy, where the translation does not see
them: `annotate.py` must stop at each.
`--all-mistakes` adds nine in `readNCount`, which take much longer.
