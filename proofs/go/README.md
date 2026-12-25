# From Go to the assembly

`proofs/` shows that zstd's assembly does what its contracts say, if the Go code around it
keeps its side. This directory shows that the Go code does, for two of the callers: zstd's
`buildDtable`, which builds a decoding table from the description in a block, and huff0's
`Decompress1X`, which decodes a single Huffman stream.

`proofs/check/check.py`, which CI runs, checks this too. `./check.py` checks only this, once the
other has run. The first run takes most of an hour, nearly all of it for `readNCount`, and at
most 3 GB of memory. After that, only a change to what is proved here takes long.

## What is proved

**Table building.** If zstd's `readNCount` returns no error, `buildDtable` gets a valid
description, and leaves the decoding table that RFC 8878, 4.1.1, defines. This is for input of
any length.

**Decoding.** Given a valid table, and a stream and output buffer below 2^48 bytes:

- If huff0's `Decompress1X` returns no error, the output fits in the buffer and is what the
  stream decodes to, with no bits left over and none missing.
- If it returns an error, the stream is empty, or has no start, or decodes to nothing that fits.

None of these functions reads or writes outside its slices and arrays, and all of them end.
Both results hold on amd64 and arm64. There are three steps, and `All.lean` puts them together:

| Step | Table building | Decoding |
|---|---|---|
| The Go code before the call does its part | `zstdgo/main.lean` | `huffgo/main.lean`, the bit reader |
| That is all that the assembly asks for, and what it promises gives the result | `zstdgo/join.lean` | `huffgo/dec.lean` |
| The assembly keeps that promise, on Verified Garbage's models of both processors | `Bridge/Fill.lean` | `Bridge/Huff1.lean` |

The Go code is the library's own. `annotate.py` copies it from `zstd/` and `huff0/` each time,
and adds contracts and loop invariants as comments.
[go2lean](https://github.com/kitproj/go2lean) translates it.

## What is trusted

- go2lean's translation of Go into Lean, and Verified Garbage's models of the processors.
- The calls of the assembly. The first two steps see only a contract for each. The third shows
  that the assembly does what the contract says if Go passes it the right pointers and sizes,
  and if the objects they point to do not overlap in memory. Nothing here proves those two
  things. `At` in `Bridge/Call.lean` and in `Bridge/Huff1.lean` states them.
- That `Load32` and `Load64` of `internal/le`, which use `unsafe`, load what is at the index. That the
  index is inside the slice is proved.
- The words of the contracts: `zstdgo/contracts.go`, `huffgo/contracts.go`, `Bridge/Spec.lean`,
  `Bridge/HuffSpec.lean`, `proofs/Zstd/Spec/Fse.lean` and `proofs/Zstd/Spec/Huff.lean`.

## What is left out or changed

go2lean cannot translate all of the code yet. `CUTS` and `HCUTS` in `annotate.py` list every
change with its reason, and `check.py` prints the reasons.

In `readNCount`, the last line, `s.buildDtable(&symbolExtX[t])`, is taken out. `readAndBuild` in
`contracts.go` makes the call instead, for any table of 53 entries, which it has as a
parameter. So nothing here says that `readNCount` passes the right table, or that the values in
`symbolExtX` are right. `initPredefined` writes them in a `sync.Once`, so a proof cannot take
them as constants.

In `Decompress1X`:

- The output is new memory, and its capacity is the parameter `room`. In huff0, both are those of `dst`.
- The bit reader has a copy of the stream, not the stream itself.
- The code that fills in the context for the assembly is taken out, and the calls get slices.
- The `sync.Pool` of a `Decoder`, which this function does not use, is left out.
- One call of `close` whose result is not used is taken out, and the last `return` is two statements.

Nothing here says that `ReadTable` makes a valid table. The other callers of assembly in zstd and
huff0 have no proof like these.

## Mistakes

CI does not run these. `./check.py --mistakes` plants mistakes in the Go code or its contracts:
four around the call in `buildDtable`, and seven in `Decompress1X` and its bit reader. Lean must
reject each one, and the condition that it cannot prove must be the one that the mistake breaks.
`--all-mistakes` adds four in `readNCount`, which take much longer.
