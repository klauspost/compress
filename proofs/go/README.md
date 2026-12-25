# zstd's table building, from Go to the assembly

`proofs/` shows that zstd's assembly does what its contracts say, if the Go code around it
keeps its side. This directory shows that the Go code does, for one of the calls: the one
that builds a decoding table from the description in a block.

`proofs/check/check.py`, which CI runs, checks this too. `./check.py` checks only this, once the
other has run. The first run takes most of an hour, nearly all of it for `readNCount`, and at
most 3 GB of memory. After that, only a change to what is proved here takes long.

## What is proved

If zstd's `readNCount` returns no error, `buildDtable` gets a valid description, and leaves
the decoding table that RFC 8878, 4.1.1, defines. Neither function reads or writes outside
its slices and arrays, and both end. This is for input of any length, on amd64 and arm64.

There are three steps, and `All.lean` puts them together:

| Step | Where |
|---|---|
| `readNCount` accepts only valid descriptions, with at most 53 symbols | `zstdgo/main.lean` |
| That is all that the assembly asks for, and the table it promises is the right one | `zstdgo/join.lean` |
| The assembly keeps that promise, on Verified Garbage's models of both processors | `Bridge/Fill.lean`, from `proofs/` |

The Go code is zstd's own. `annotate.py` copies it from `zstd/` each time, and adds contracts
and loop invariants as comments. [go2lean](https://github.com/kitproj/go2lean) translates it.

## What is trusted

- go2lean's translation of Go into Lean, and Verified Garbage's models of the processors.
- `fillDtable`, the Go function that calls the assembly. The first two steps see its contract
  and not its body. The third shows that the assembly does what the contract says if
  `fillDtable` passes pointers to the fields it should, and if the decoder, the context,
  `ext` and the arguments do not overlap in memory. Nothing here proves those two things
  (`At` in `Bridge/Call.lean` states them).
- The words of the contracts: `zstdgo/contracts.go`, `Bridge/Spec.lean` and
  `proofs/Zstd/Spec/Fse.lean`.

## What is left out

One line of `readNCount`, its last: `s.buildDtable(&symbolExtX[t])`. go2lean cannot translate
it yet. `CUTS` in `annotate.py` takes it out, and `readAndBuild` in `contracts.go` makes the
call instead, for any table of 53 entries, which it has as a parameter. So nothing here says
that `readNCount` passes the right table, or that the values in `symbolExtX` are right.
`initPredefined` writes them in a `sync.Once`, so a proof cannot take them as constants.

The other calls of assembly in zstd have no proof like this one.

## Mistakes

CI does not run these. `./check.py --mistakes` plants four mistakes in the Go code or its contracts around the call.
Lean must reject each one, and the condition that it cannot prove must be the one that the
mistake breaks. `--all-mistakes` adds four in `readNCount`, which take much longer.
