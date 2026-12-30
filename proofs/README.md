# Proofs of zstd's assembly

These are machine-checked proofs, in [Lean](https://lean-lang.org), that the amd64 and arm64 assembly that `zstd` uses does what
the format needs of it, for every input and not only those that a test or a fuzzer tries. The directory has its own `go.mod` so that
`go get` does not download it.

| Assembly | What is proved | Statement |
|---|---|---|
| `buildDtable_asm` (`zstd/fse_decoder_*.s`) | For valid probabilities it returns 0, and the table is the one that RFC 8878 defines, with Go's entry for each symbol. | `buildDtable_vg` |
| `decompress1x_…main_loop_…` (`huff0/decompress_*.s`), 9 functions | The bytes written are the next symbols of the Huffman stream, and Go's bit reader is left just behind them. | `decompress1x_vg` |
| `decompress4x_…main_loop_…` (`huff0/decompress_*.s`), 9 | The same for each of four streams. | `decompress4x_vg` |
| `encodeSeqs_…` (`zstd/seqenc_*.s`), 3 | The bits written are those of the sequences, by the encoding tables that it is given. A decoder with tables that undo these reads the same sequences back (`read_seqs`). | `encodeSeqs_vg` |
| `sequenceDecs_decode_…` (`zstd/seqdec_*.s`), 6 | The list of sequences is the one that RFC 8878 reads from the stream, or it returns an error if there is none. | `decode_vg` |
| `sequenceDecs_executeSimple_…` (`zstd/seqdec_*.s`), 4 | The output is what the RFC says that a list of sequences makes, or it returns false if an offset is not valid. | `execute_vg` |
| `sequenceDecs_decodeSync_…` (`zstd/seqdec_*.s`), 9 | Both of these together, and an error if the output has no room. | `decodeSync_vg` |
| `Sum64`, `writeBlocks` (`zstd/internal/xxhash/xxhash_*.s`) | **Not that the hash is right.** Only what follows this table, and how many bytes `writeBlocks` says it has read. | `sum64_vg`, `writeBlocks_vg` |

Each theorem is there for both architectures, and for amd64 with and without BMI2 where Go has both. Each also says that the function returns, and reads and
writes nothing but the memory it is given.

**Two functions have no proof**: the 32-bit arm decoder `sequenceDecs_decodeSync_arm`, and `x86extensions`, which asks the processor what it can do.
`OTHERS`, in `check/check.py`, names them.

## What to trust

A proof is worth no more than the statement it proves. Lean checks everything else, so what a reader has to trust is in files of its own: the folder
`Zstd/TCB`, and for the Go code `go/TCB` and the files `contracts.go`. `go/check.py` follows the statements to every definition that they
use, and fails if one is somewhere else. It also fails if another file has something that can change what the text of a trusted one means: a second
name for a definition (`export`), a coercion, or a `notation` or `macro` for anything but tactics. It has a list of what such a file may have, and
stops at any other kind of thing that Lean keeps about a file. This finds mistakes. It is no defence against a tactic that is written to
change a trusted file or the check while Lean runs, so read a new `elab` or `run_cmd` before you run it. In `Zstd/TCB`:

| File | What it says |
|---|---|
| `Fse`, `Huff`, `Seq`, `Exec`, `Predefined` | What RFC 8878 says of the format |
| `Enc` | How the encoder writes sequences |
| `Cell`, `Variants` | How Go keeps the cells of its tables, and which variants the functions have |
| `Call`, `Memory` | Where each function finds what it is given, and what it may read and write |
| `Run`, `AMD64`, `ARM64` | What it is to run code, and the instructions that Verified Garbage lacks |
| `Xxh` | What is claimed of xxhash |
| `Short` | Three short forms that only proofs use |

`Zstd/Test` checks the format against the tables and examples that the RFC prints, and against Go's
encoding tables for the predefined distributions. The RFC contradicts itself in three places: in Tables 25 and 26, in the last rows of Table 18, and on whether an
FSE table may have only one symbol. `Test/Huff.lean`, `Test/Seq.lean` and `TCB/Fse.lean` say which reading we take.

Upstream zstd has its own [specification in Lean](https://github.com/facebook/zstd/tree/dev/contrib/verified/spec), as a decoder. `check.py` fetches it at a
fixed commit, and [go/](go/README.md) proves that it reads every file that `EncodeAll` may write, and gets the input back, and that it decodes sequences, Huffman
streams and tables as the claims about Go's decoder say. No other proof uses it, so it need not be trusted. It is a check, by other authors, of what is written here about the format.

What each function promises about memory is in its `Contract.lean`, the same for both architectures. Nobody has to trust those, except for xxhash's: the Go
proofs use them, and a wrong one would have broken them. Each `Test.lean` beside a contract has a memory for which its assumptions hold.

These have to be trusted too:

- What the contracts assume, which is not proved here: that the tables and the bit reader are valid (for most of them, [go/](go/README.md) proves it); that the memory that a function writes overlaps nothing else that
  it is given; and that addresses are below 2^48, as an operating system gives them to a program. They say nothing about what happens otherwise. Go code sees to
  most of this, but **callers of `DecodeAll` have to keep the input and the output apart**, up to the capacity of each, which Go does not check.
  `DecodeAll(buf[:n], buf[n:n])` does not: the fast copies may read 32 bytes behind literals that are still in the input, if its capacity has them. With `buf[:n:n]`
  they do not. The output must also be apart from the content given to `WithDecoderDictRaw`, which the decoder does not copy.
  `executeSimple` does not check that the output has room, or that there are enough literals: it relies on what `decode` found and on Go's check of
  `seqSize`.
- What the format does not allow, but only Go checks: a last sequence that is behind the end of the stream, for which `decode` and `decodeSync` may return no error,
  and bits that are left behind it (both `br.close`); a block that makes more than its limit (`seqSize`); bits that are left at the end of a Huffman stream (huff0's
  bit reader); and when an offset may reach into a dictionary from more than a window away (`canUseDictAsHist`).
- What the tables hold. The contracts allow more length codes than the RFC has, and `read_seqs` is about the codes that the encoder is given. So a wrong base, or a wrong
  code for a length, in Go's tables would not break a proof of the assembly. [go/](go/README.md) proves the bases and extra bits of the decoding tables.
- What the instructions do: the models of x86-64 and arm64 in
  [pyca/verified-garbage](https://github.com/pyca/verified-garbage), which `check.py` fetches at the commit that it names. The
  instructions that they lack are ours: prefetches, and reads of a Go variable (xxhash's `primes`). So are the rules for jumps.
- That the proved listings are the assembly: `check/`, which compares them byte for byte with the machine code that Go links for Linux,
  in Verified Garbage's encoding of each instruction. Go's assembler spells two x86-64 instructions in another way, which `spellings` in
  `check/match.py` has. Other systems build the same files, and `check.py` refuses conditions in them. The code that Go puts in front of `writeBlocks`, to grow the stack, is compared with
  what it should be, but no proof covers it.

Not covered: the Go code that calls the assembly (but [go/](go/README.md) covers most of it for `buildDtable_asm`, huff0's loops and the sequence functions), the 32-bit arm decoder, the time
that anything takes, Go's assembler for other versions of Go than the one that `check.py` ran with, and faults in Lean or in the processor.

## Checking

    proofs/check/check.py

needs [elan](https://github.com/leanprover/elan) (or the Lean of `lean-toolchain`) and Go. It
fetches Verified Garbage's models and upstream zstd's specification (the first time only), generates the listings from the assembly, has Lean check the proofs twice,
allowing only its three standard axioms, and compares the listings with the linked functions.
The second time is `leanchecker`, which
catches a proof that a compiler option let through. `check/gaps.py` fails if Lean warns of a gap, if any
declaration, not only a theorem of the table, uses another axiom, and if a theorem does not have the form that its contract asks for.
It asks Lean itself, and does not trust what a file prints. [go/check.py](go/README.md) fetches go2lean and does the same
for the Go code. That part allows more axioms: the contracts of the functions that go2lean cannot translate. It proves those of the
assembly functions from the theorems here (`go/Bridge/Contracts.lean`). It also fails if a contract in the Go code has no proof
and is not marked as trusted. Three short functions have no contract, and the proofs of their callers look at their code.

The first run takes about half an hour, most of it for the Go code. Later runs only repeat what a change touches. Run `check.py`
once before opening the proofs in an editor, and again after changing the assembly: the models and the listings are not in git.

## Changing the assembly

`check.py` fails if zstd uses an assembly function that is neither proved nor named in `OTHERS`: add a proof, or a line to that list,
which says in review that the function has none. It also fails when a change breaks a proof. Repair the proofs until Lean accepts them.
The files in `TCB` stay as they are, so a change that only makes the code faster needs no review of its correctness beyond a
passing `check.py`.

The proofs are of steps on one small machine, `Zstd/Machine.lean`, that all functions share on both architectures: a step is what one
instruction does, and memory is in separate regions. `gen.py` prints the assembly in those steps. `Vg.lean` says which instruction each
step is on an architecture, and `Sim.lean` proves that the step does what Verified Garbage's machine does. So nothing about the small
machine has to be trusted. A step that `asm.py` does not know needs a case there and in those three files.

| Part of `Zstd/` | About |
|---|---|
| `TCB`, `Test` | What has to be trusted, above, and what checks it against the RFC |
| `Machine`, `Tac`, `Any`, `Link`, `Call` | The small machine, the tactics that run code on it, and how a run on it becomes one on another machine |
| `Fse`, `Huff1`, `Huff4`, `Enc`, `Dec`, `Exe`, `Sync`, `Xxh` | One proof for each row of the table at the top, in its order, for all variants on both architectures |
| `Huff`, `Copy` | What `Huff1` and `Huff4`, and `Exe` and `Sync`, share: the bit container, and the copies. `Sync` also uses the bit reader of `Dec` |
| `Code.lean` in these, `Sum` and `Blocks` | The listings, which are not in git |
| `AMD64`, `ARM64` | `Vg.lean`, `Sim.lean`, and for each proof the theorem of the table at the top |
