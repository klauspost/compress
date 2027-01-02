// Package decgo is zstd's decode, executeSimple and decodeSyncSimple, with the contracts of the assembly that they call.
//
//lean:import TCB.Start
//lean:import TCB.Exe
//lean:import TCB.Sync
package decgo

import "slices"

// good says that the tables, the states, the reader and the repeated offsets are what initialize makes.
//
//lean:def (⟨(s.br.getD default).«in».data.toList.map (·.toNat), (s.br.getD default).value.toNat, (s.br.getD default).cursor.toBitVec.toNat, (s.br.getD default).bitsRead.toNat, fun | .ll => (s.litLengths.fse.getD default).dt.data.toList.map (·.toNat) | .ml => (s.matchLengths.fse.getD default).dt.data.toList.map (·.toNat) | .off => (s.offsets.fse.getD default).dt.data.toList.map (·.toNat), fun | .ll => (s.litLengths.fse.getD default).actualTableLog.toNat | .ml => (s.matchLengths.fse.getD default).actualTableLog.toNat | .off => (s.offsets.fse.getD default).actualTableLog.toNat, fun | .ll => (s.litLengths.fse.getD default).maxBits.toNat | .ml => (s.matchLengths.fse.getD default).maxBits.toNat | .off => (s.offsets.fse.getD default).maxBits.toNat, fun | .ll => s.litLengths.state.state.toNat | .ml => s.matchLengths.state.state.toNat | .off => s.offsets.state.state.toNat, ⟨(s.prevOffset.data[0]!).toBitVec.toNat, (s.prevOffset.data[1]!).toBitVec.toNat, (s.prevOffset.data[2]!).toBitVec.toNat⟩⟩ : Zstd.Dec.In).Good s.maxBits.toNat ∧ s.prevOffset.data.size = 3
func good(s sequenceDecs) bool { return true }

// done says that seqs and t are what the format says, and that nothing else of s has changed, but for its reader.
//
//lean:def (⟨(s.br.getD default).«in».data.toList.map (·.toNat), (s.br.getD default).value.toNat, (s.br.getD default).cursor.toBitVec.toNat, (s.br.getD default).bitsRead.toNat, fun | .ll => (s.litLengths.fse.getD default).dt.data.toList.map (·.toNat) | .ml => (s.matchLengths.fse.getD default).dt.data.toList.map (·.toNat) | .off => (s.offsets.fse.getD default).dt.data.toList.map (·.toNat), fun | .ll => (s.litLengths.fse.getD default).actualTableLog.toNat | .ml => (s.matchLengths.fse.getD default).actualTableLog.toNat | .off => (s.offsets.fse.getD default).actualTableLog.toNat, fun | .ll => (s.litLengths.fse.getD default).maxBits.toNat | .ml => (s.matchLengths.fse.getD default).maxBits.toNat | .off => (s.offsets.fse.getD default).maxBits.toNat, fun | .ll => s.litLengths.state.state.toNat | .ml => s.matchLengths.state.state.toNat | .off => s.offsets.state.state.toNat, ⟨(s.prevOffset.data[0]!).toBitVec.toNat, (s.prevOffset.data[1]!).toBitVec.toNat, (s.prevOffset.data[2]!).toBitVec.toNat⟩⟩ : Zstd.Dec.In).Done seqs.data.size s.literals.data.size (min s.windowSize.toInt.toNat 131072) (seqs.data.toList.map fun q => (⟨q.ll.toBitVec.toNat, q.ml.toBitVec.toNat, q.mo.toBitVec.toNat⟩ : Zstd.Seq.Seq)) ⟨(t.prevOffset.data[0]!).toBitVec.toNat, (t.prevOffset.data[1]!).toBitVec.toNat, (t.prevOffset.data[2]!).toBitVec.toNat⟩ t.seqSize.toInt ∧ t = { s with br := t.br, prevOffset := t.prevOffset, seqSize := t.seqSize }
func done(s, t sequenceDecs, seqs []seqVals) bool { return true }

// refused says that the format has no such block, of as many sequences as seqs has.
//
//lean:def (⟨(s.br.getD default).«in».data.toList.map (·.toNat), (s.br.getD default).value.toNat, (s.br.getD default).cursor.toBitVec.toNat, (s.br.getD default).bitsRead.toNat, fun | .ll => (s.litLengths.fse.getD default).dt.data.toList.map (·.toNat) | .ml => (s.matchLengths.fse.getD default).dt.data.toList.map (·.toNat) | .off => (s.offsets.fse.getD default).dt.data.toList.map (·.toNat), fun | .ll => (s.litLengths.fse.getD default).actualTableLog.toNat | .ml => (s.matchLengths.fse.getD default).actualTableLog.toNat | .off => (s.offsets.fse.getD default).actualTableLog.toNat, fun | .ll => (s.litLengths.fse.getD default).maxBits.toNat | .ml => (s.matchLengths.fse.getD default).maxBits.toNat | .off => (s.offsets.fse.getD default).maxBits.toNat, fun | .ll => s.litLengths.state.state.toNat | .ml => s.matchLengths.state.state.toNat | .off => s.offsets.state.state.toNat, ⟨(s.prevOffset.data[0]!).toBitVec.toNat, (s.prevOffset.data[1]!).toBitVec.toNat, (s.prevOffset.data[2]!).toBitVec.toNat⟩⟩ : Zstd.Dec.In).Refused seqs.data.size s.literals.data.size (min s.windowSize.toInt.toNat 131072)
func refused(s sequenceDecs, seqs []seqVals) bool { return true }

// able says that the sequences are ones that decode makes for these literals.
//
//lean:def Zstd.Exe.Able (seqs.data.toList.map fun q => (⟨q.ll.toBitVec.toNat, q.ml.toBitVec.toNat, q.mo.toBitVec.toNat⟩ : Zstd.Seq.Seq)) literals.data.size
func able(seqs []seqVals, literals []byte) bool { return true }

// sized says that n is the size that decode gives.
//
//lean:def n.toInt = Zstd.Exe.size (seqs.data.toList.map fun q => (⟨q.ll.toBitVec.toNat, q.ml.toBitVec.toNat, q.mo.toBitVec.toNat⟩ : Zstd.Seq.Seq)) + (literals.data.size - ((seqs.data.toList.map fun q => (⟨q.ll.toBitVec.toNat, q.ml.toBitVec.toNat, q.mo.toBitVec.toNat⟩ : Zstd.Seq.Seq)).map fun q => q.ll).sum : Nat)
func sized(seqs []seqVals, literals []byte, n int) bool { return true }

// start says that b begins with a.
//
//lean:def b.data.toList.take a.data.size = a.data.toList
func start(a, b []byte) bool { return true }

// nothing says it of all of out.
//
//lean:def Zstd.Exe.Fails w.toInt.toNat (seqs.data.toList.map fun q => (⟨q.ll.toBitVec.toNat, q.ml.toBitVec.toNat, q.mo.toBitVec.toNat⟩ : Zstd.Seq.Seq)) (hist.data.toList.map (·.toNat)) (out.data.toList.map (·.toNat)) (lits.data.toList.map (·.toNat)) out.data.size
func nothing(seqs []seqVals, out, hist, lits []byte, w int) bool { return true }

// whole says that out2 is out, what the sequences make, and the literals that they leave, which are lits2.
//
//lean:def Zstd.Exe.Whole w.toInt.toNat (seqs.data.toList.map fun q => (⟨q.ll.toBitVec.toNat, q.ml.toBitVec.toNat, q.mo.toBitVec.toNat⟩ : Zstd.Seq.Seq)) (hist.data.toList.map (·.toNat)) (out.data.toList.map (·.toNat)) (lits.data.toList.map (·.toNat)) (out2.data.toList.map (·.toNat)) (lits2.data.toList.map (·.toNat))
func whole(seqs []seqVals, out, hist, lits, out2, lits2 []byte, w int) bool { return true }

// kept says that t is s, but for its output and its literals.
//
//lean:def t = { s with out := t.out, outCap := t.outCap, literals := t.literals }
func kept(s, t sequenceDecs) bool { return true }

// same says that t is s.
//
//lean:def s = t
func same(s, t sequenceDecs) bool { return true }

// written says that t has the output of s, what the sequences make, and the literals that they leave, which are the literals of t. A dictionary stands before the output, and adds to the
// window. The block is not larger than allowed, and all bits are used. Nothing else of s has changed, but for its reader.
//
//lean:def (⟨if s.dict.data.size = 0 then (hist.data.toList.map (·.toNat)) else (s.dict.data.toList.map (·.toNat)), (s.out.data.toList.map (·.toNat)), (s.literals.data.toList.map (·.toNat)), s.nSeqs.toInt.toNat, s.windowSize.toInt.toNat + s.dict.data.size⟩ : Zstd.Sync.Block).Done (⟨(s.br.getD default).«in».data.toList.map (·.toNat), (s.br.getD default).value.toNat, (s.br.getD default).cursor.toBitVec.toNat, (s.br.getD default).bitsRead.toNat, fun | .ll => (s.litLengths.fse.getD default).dt.data.toList.map (·.toNat) | .ml => (s.matchLengths.fse.getD default).dt.data.toList.map (·.toNat) | .off => (s.offsets.fse.getD default).dt.data.toList.map (·.toNat), fun | .ll => (s.litLengths.fse.getD default).actualTableLog.toNat | .ml => (s.matchLengths.fse.getD default).actualTableLog.toNat | .off => (s.offsets.fse.getD default).actualTableLog.toNat, fun | .ll => (s.litLengths.fse.getD default).maxBits.toNat | .ml => (s.matchLengths.fse.getD default).maxBits.toNat | .off => (s.offsets.fse.getD default).maxBits.toNat, fun | .ll => s.litLengths.state.state.toNat | .ml => s.matchLengths.state.state.toNat | .off => s.offsets.state.state.toNat, ⟨(s.prevOffset.data[0]!).toBitVec.toNat, (s.prevOffset.data[1]!).toBitVec.toNat, (s.prevOffset.data[2]!).toBitVec.toNat⟩⟩ : Zstd.Dec.In) (if s.limitToCap then min (min s.windowSize.toInt.toNat 131072) s.outputLimit.toInt.toNat else min s.windowSize.toInt.toNat 131072) (t.out.data.toList.map (·.toNat)) (t.literals.data.toList.map (·.toNat)) ⟨(t.prevOffset.data[0]!).toBitVec.toNat, (t.prevOffset.data[1]!).toBitVec.toNat, (t.prevOffset.data[2]!).toBitVec.toNat⟩ t.seqSize.toInt ∧ t = { s with br := t.br, prevOffset := t.prevOffset, seqSize := t.seqSize, out := t.out, literals := t.literals }
func written(s sequenceDecs, hist []byte, t sequenceDecs) bool { return true }

// rejected says that the format has no such block that is not larger than allowed. If the rest of the frame has a known size, that and the room there is count too.
//
//lean:def (⟨if s.dict.data.size = 0 then (hist.data.toList.map (·.toNat)) else (s.dict.data.toList.map (·.toNat)), (s.out.data.toList.map (·.toNat)), (s.literals.data.toList.map (·.toNat)), s.nSeqs.toInt.toNat, s.windowSize.toInt.toNat + s.dict.data.size⟩ : Zstd.Sync.Block).Refused (⟨(s.br.getD default).«in».data.toList.map (·.toNat), (s.br.getD default).value.toNat, (s.br.getD default).cursor.toBitVec.toNat, (s.br.getD default).bitsRead.toNat, fun | .ll => (s.litLengths.fse.getD default).dt.data.toList.map (·.toNat) | .ml => (s.matchLengths.fse.getD default).dt.data.toList.map (·.toNat) | .off => (s.offsets.fse.getD default).dt.data.toList.map (·.toNat), fun | .ll => (s.litLengths.fse.getD default).actualTableLog.toNat | .ml => (s.matchLengths.fse.getD default).actualTableLog.toNat | .off => (s.offsets.fse.getD default).actualTableLog.toNat, fun | .ll => (s.litLengths.fse.getD default).maxBits.toNat | .ml => (s.matchLengths.fse.getD default).maxBits.toNat | .off => (s.offsets.fse.getD default).maxBits.toNat, fun | .ll => s.litLengths.state.state.toNat | .ml => s.matchLengths.state.state.toNat | .off => s.offsets.state.state.toNat, ⟨(s.prevOffset.data[0]!).toBitVec.toNat, (s.prevOffset.data[1]!).toBitVec.toNat, (s.prevOffset.data[2]!).toBitVec.toNat⟩⟩ : Zstd.Dec.In) (if s.maxSyncLen = 0 then (if s.limitToCap then min (min s.windowSize.toInt.toNat 131072) s.outputLimit.toInt.toNat else min s.windowSize.toInt.toNat 131072) else min (if s.limitToCap then min (min s.windowSize.toInt.toNat 131072) s.outputLimit.toInt.toNat else min s.windowSize.toInt.toNat 131072) (min s.maxSyncLen.toNat (s.outCap.toInt - s.out.data.size).toNat))
func rejected(s sequenceDecs, hist []byte) bool { return true }

// reads says that b is somewhere in its stream.
//
//lean:def (⟨b.value.toNat, b.cursor.toBitVec.toNat, b.bitsRead.toNat⟩ : Zstd.Dec.Bits).Ok (b.«in».data.toList.map (·.toNat))
func reads(b bitReader) bool { return true }

// begins says that b is at the start of the stream in.
//
//lean:def b.«in» = in_ ∧ (⟨b.value.toNat, b.cursor.toBitVec.toNat, b.bitsRead.toNat⟩ : Zstd.Dec.Bits).Ok (in_.data.toList.map (·.toNat)) ∧ (b.cursor.toBitVec.toNat = 0 ∨ b.cursor.toBitVec.toNat + 8 ≤ in_.data.size) ∧ b.bitsRead.toNat ≤ 64 ∧ (⟨b.value.toNat, b.cursor.toBitVec.toNat, b.bitsRead.toNat⟩ : Zstd.Dec.Bits).at = Zstd.Huff.start (in_.data.toList.map (·.toNat)) ∧ (in_.data.toList.map (·.toNat)).getLastD 0 ≠ 0
func begins(b bitReader, in_ []byte) bool { return true }

// empty says that in has no start: it is empty, or its last byte is 0.
//
//lean:def (in_.data.toList.map (·.toNat)).getLastD 0 = 0
func empty(in_ []byte) bool { return true }

// loaded32 says that v is the 4 bytes at i.
//
//lean:def v.toNat = Zstd.Huff.stream (b.data.toList.map (·.toNat)) / 2 ^ (8 * i.toBitVec.toNat) % 2 ^ 32
func loaded32(b []byte, i int, v uint32) bool { return true }

// loaded64 says that v is the 8 bytes at i.
//
//lean:def v.toNat = Zstd.Huff.stream (b.data.toList.map (·.toNat)) / 2 ^ (8 * i.toBitVec.toNat) % 2 ^ 64
func loaded64(b []byte, i int, v uint64) bool { return true }

// load32 stands for internal/le's Load32, which needs unsafe.
//
//lean:trusted
//lean:requires 0 <= i && i <= len(b)-4
//lean:ensures loaded32(b, i, result)
func load32(b []byte, i int) uint32 { return uint32(b[i]) }

// load64 stands for internal/le's Load64, which needs unsafe.
//
//lean:trusted
//lean:requires 0 <= i && i <= len(b)-8
//lean:ensures loaded64(b, i, result)
func load64(b []byte, i int) uint64 { return uint64(b[i]) }

// goodLL says that the table is one for literal lengths.
//
//lean:def Zstd.Dec.Usable .ll (d.dt.data.toList.map (·.toNat)) d.actualTableLog.toNat d.maxBits.toNat
func goodLL(d fseDecoder) bool { return true }

// goodOF says that the table is one for offsets.
//
//lean:def Zstd.Dec.Usable .off (d.dt.data.toList.map (·.toNat)) d.actualTableLog.toNat d.maxBits.toNat
func goodOF(d fseDecoder) bool { return true }

// goodML says that the table is one for match lengths.
//
//lean:def Zstd.Dec.Usable .ml (d.dt.data.toList.map (·.toNat)) d.actualTableLog.toNat d.maxBits.toNat
func goodML(d fseDecoder) bool { return true }

// offsets says that none of the repeated offsets is 0.
//
//lean:def p.data.size = 3 ∧ 1 ≤ (p.data[0]!).toInt ∧ 1 ≤ (p.data[1]!).toInt ∧ 1 ≤ (p.data[2]!).toInt
func offsets(p [3]int) bool { return true }

// far says that value has 8 bytes of the stream, or its first ones.
//
//lean:def b.cursor.toBitVec.toNat = 0 ∨ b.cursor.toBitVec.toNat + 8 ≤ b.«in».data.size
func far(b bitReader) bool { return true }

// started says that t has the first states that the stream of b says, and that the rest of it is s with what initialize gets.
//
//lean:def (⟨(t.br.getD default).«in».data.toList.map (·.toNat), (t.br.getD default).value.toNat, (t.br.getD default).cursor.toBitVec.toNat, (t.br.getD default).bitsRead.toNat, fun | .ll => (t.litLengths.fse.getD default).dt.data.toList.map (·.toNat) | .ml => (t.matchLengths.fse.getD default).dt.data.toList.map (·.toNat) | .off => (t.offsets.fse.getD default).dt.data.toList.map (·.toNat), fun | .ll => (t.litLengths.fse.getD default).actualTableLog.toNat | .ml => (t.matchLengths.fse.getD default).actualTableLog.toNat | .off => (t.offsets.fse.getD default).actualTableLog.toNat, fun | .ll => (t.litLengths.fse.getD default).maxBits.toNat | .ml => (t.matchLengths.fse.getD default).maxBits.toNat | .off => (t.offsets.fse.getD default).maxBits.toNat, fun | .ll => t.litLengths.state.state.toNat | .ml => t.matchLengths.state.state.toNat | .off => t.offsets.state.state.toNat, ⟨(t.prevOffset.data[0]!).toBitVec.toNat, (t.prevOffset.data[1]!).toBitVec.toNat, (t.prevOffset.data[2]!).toBitVec.toNat⟩⟩ : Zstd.Dec.In).Begun (⟨b.value.toNat, b.cursor.toBitVec.toNat, b.bitsRead.toNat⟩ : Zstd.Dec.Bits).at ∧ (t.br.getD default).«in» = b.«in» ∧ t = { s with litLengths := { s.litLengths with state := t.litLengths.state }, offsets := { s.offsets with state := t.offsets.state }, matchLengths := { s.matchLengths with state := t.matchLengths.state }, br := t.br, prevOffset := prev, maxBits := t.maxBits, windowSize := w, out := out, outCap := outCap }
func started(b bitReader, s, t sequenceDecs, prev [3]int, w int, out []byte, outCap int) bool {
	return true
}

// What follows stands in for code of the package: a cut in annotate.py puts it there. It must do what that code does.

// extend is b[:n], in new memory.
//
//lean:requires len(b) <= n && n <= c
//lean:ensures len(result) == n && start(b, result)
func extend(b []byte, n, c int) []byte {
	r := make([]byte, n)
	copy(r, b)
	return r
}

// clone is a copy of b.
//
//lean:requires b != nil
//lean:ensures result != nil && is(*b, *result)
func clone(b *bitReader) *bitReader {
	return &bitReader{in: slices.Clone(b.in), value: b.value, cursor: b.cursor, bitsRead: b.bitsRead}
}

// table is d.dt[:n], in new memory.
//
//lean:requires d != nil && 0 <= n && n <= 512 && holds(*d)
//lean:ensures len(result) == n && firsts(*d, n, result)
func table(d *fseDecoder, n int) []decSymbol { return slices.Clone(d.dt[:n]) }
