// Package decgo is zstd's decode, executeSimple and decodeSyncSimple, with the contracts of the assembly that they call.
//
//lean:import Bridge.DecFacts
//lean:import Bridge.ExeSpec
//lean:import Bridge.SyncSpec
//lean:import Bridge.StartSpec
package decgo

import "slices"

// good says that the tables, the states, the reader and the repeated offsets are what initialize makes.
//
//lean:def (⟨(s.br.getD default).«in».data.toList.map (·.toNat), (s.br.getD default).value.toNat, (s.br.getD default).cursor.toBitVec.toNat, (s.br.getD default).bitsRead.toNat, fun | .ll => (s.litLengths.fse.getD default).dt.data.toList.map (·.toNat) | .ml => (s.matchLengths.fse.getD default).dt.data.toList.map (·.toNat) | .off => (s.offsets.fse.getD default).dt.data.toList.map (·.toNat), fun | .ll => (s.litLengths.fse.getD default).actualTableLog.toNat | .ml => (s.matchLengths.fse.getD default).actualTableLog.toNat | .off => (s.offsets.fse.getD default).actualTableLog.toNat, fun | .ll => (s.litLengths.fse.getD default).maxBits.toNat | .ml => (s.matchLengths.fse.getD default).maxBits.toNat | .off => (s.offsets.fse.getD default).maxBits.toNat, fun | .ll => s.litLengths.state.state.toNat | .ml => s.matchLengths.state.state.toNat | .off => s.offsets.state.state.toNat, ⟨(s.prevOffset.data[0]!).toBitVec.toNat, (s.prevOffset.data[1]!).toBitVec.toNat, (s.prevOffset.data[2]!).toBitVec.toNat⟩⟩ : Zstd.Dec.In).Good s.maxBits.toNat ∧ s.prevOffset.data.size = 3
func good(s sequenceDecs) bool { return true }

// few is what the assembly that fills the reader once for a sequence needs.
//
//lean:def (⟨(s.br.getD default).«in».data.toList.map (·.toNat), (s.br.getD default).value.toNat, (s.br.getD default).cursor.toBitVec.toNat, (s.br.getD default).bitsRead.toNat, fun | .ll => (s.litLengths.fse.getD default).dt.data.toList.map (·.toNat) | .ml => (s.matchLengths.fse.getD default).dt.data.toList.map (·.toNat) | .off => (s.offsets.fse.getD default).dt.data.toList.map (·.toNat), fun | .ll => (s.litLengths.fse.getD default).actualTableLog.toNat | .ml => (s.matchLengths.fse.getD default).actualTableLog.toNat | .off => (s.offsets.fse.getD default).actualTableLog.toNat, fun | .ll => (s.litLengths.fse.getD default).maxBits.toNat | .ml => (s.matchLengths.fse.getD default).maxBits.toNat | .off => (s.offsets.fse.getD default).maxBits.toNat, fun | .ll => s.litLengths.state.state.toNat | .ml => s.matchLengths.state.state.toNat | .off => s.offsets.state.state.toNat, ⟨(s.prevOffset.data[0]!).toBitVec.toNat, (s.prevOffset.data[1]!).toBitVec.toNat, (s.prevOffset.data[2]!).toBitVec.toNat⟩⟩ : Zstd.Dec.In).Few
func few(s sequenceDecs) bool { return true }

// gives is what the assembly promises.
//
//lean:def (⟨(s.br.getD default).«in».data.toList.map (·.toNat), (s.br.getD default).value.toNat, (s.br.getD default).cursor.toBitVec.toNat, (s.br.getD default).bitsRead.toNat, fun | .ll => (s.litLengths.fse.getD default).dt.data.toList.map (·.toNat) | .ml => (s.matchLengths.fse.getD default).dt.data.toList.map (·.toNat) | .off => (s.offsets.fse.getD default).dt.data.toList.map (·.toNat), fun | .ll => (s.litLengths.fse.getD default).actualTableLog.toNat | .ml => (s.matchLengths.fse.getD default).actualTableLog.toNat | .off => (s.offsets.fse.getD default).actualTableLog.toNat, fun | .ll => (s.litLengths.fse.getD default).maxBits.toNat | .ml => (s.matchLengths.fse.getD default).maxBits.toNat | .off => (s.offsets.fse.getD default).maxBits.toNat, fun | .ll => s.litLengths.state.state.toNat | .ml => s.matchLengths.state.state.toNat | .off => s.offsets.state.state.toNat, ⟨(s.prevOffset.data[0]!).toBitVec.toNat, (s.prevOffset.data[1]!).toBitVec.toNat, (s.prevOffset.data[2]!).toBitVec.toNat⟩⟩ : Zstd.Dec.In).Gives seqs.data.size s.literals.data.size ⟨ret.toInt, (t.br.getD default).value.toNat, (t.br.getD default).cursor.toBitVec.toNat, (t.br.getD default).bitsRead.toNat, ⟨(t.prevOffset.data[0]!).toBitVec.toNat, (t.prevOffset.data[1]!).toBitVec.toNat, (t.prevOffset.data[2]!).toBitVec.toNat⟩, (seqs.data.toList.map fun q => (⟨q.ll.toBitVec.toNat, q.ml.toBitVec.toNat, q.mo.toBitVec.toNat⟩ : Zstd.Seq.Seq)), iteration.toInt, litRemain.toInt, t.seqSize.toInt⟩ ∧ t = { s with br := t.br, prevOffset := t.prevOffset, seqSize := t.seqSize }
func gives(s, t sequenceDecs, seqs []seqVals, ret, iteration, litRemain int) bool { return true }

// done says that seqs and t are what the format says, and that nothing else of s has changed, but for its reader.
//
//lean:def (⟨(s.br.getD default).«in».data.toList.map (·.toNat), (s.br.getD default).value.toNat, (s.br.getD default).cursor.toBitVec.toNat, (s.br.getD default).bitsRead.toNat, fun | .ll => (s.litLengths.fse.getD default).dt.data.toList.map (·.toNat) | .ml => (s.matchLengths.fse.getD default).dt.data.toList.map (·.toNat) | .off => (s.offsets.fse.getD default).dt.data.toList.map (·.toNat), fun | .ll => (s.litLengths.fse.getD default).actualTableLog.toNat | .ml => (s.matchLengths.fse.getD default).actualTableLog.toNat | .off => (s.offsets.fse.getD default).actualTableLog.toNat, fun | .ll => (s.litLengths.fse.getD default).maxBits.toNat | .ml => (s.matchLengths.fse.getD default).maxBits.toNat | .off => (s.offsets.fse.getD default).maxBits.toNat, fun | .ll => s.litLengths.state.state.toNat | .ml => s.matchLengths.state.state.toNat | .off => s.offsets.state.state.toNat, ⟨(s.prevOffset.data[0]!).toBitVec.toNat, (s.prevOffset.data[1]!).toBitVec.toNat, (s.prevOffset.data[2]!).toBitVec.toNat⟩⟩ : Zstd.Dec.In).Done seqs.data.size s.literals.data.size (min s.windowSize.toInt.toNat 131072) (seqs.data.toList.map fun q => (⟨q.ll.toBitVec.toNat, q.ml.toBitVec.toNat, q.mo.toBitVec.toNat⟩ : Zstd.Seq.Seq)) ⟨(t.prevOffset.data[0]!).toBitVec.toNat, (t.prevOffset.data[1]!).toBitVec.toNat, (t.prevOffset.data[2]!).toBitVec.toNat⟩ t.seqSize.toInt ∧ t = { s with br := t.br, prevOffset := t.prevOffset, seqSize := t.seqSize }
func done(s, t sequenceDecs, seqs []seqVals) bool { return true }

// refused says that the format has no such block, of as many sequences as seqs has.
//
//lean:def (⟨(s.br.getD default).«in».data.toList.map (·.toNat), (s.br.getD default).value.toNat, (s.br.getD default).cursor.toBitVec.toNat, (s.br.getD default).bitsRead.toNat, fun | .ll => (s.litLengths.fse.getD default).dt.data.toList.map (·.toNat) | .ml => (s.matchLengths.fse.getD default).dt.data.toList.map (·.toNat) | .off => (s.offsets.fse.getD default).dt.data.toList.map (·.toNat), fun | .ll => (s.litLengths.fse.getD default).actualTableLog.toNat | .ml => (s.matchLengths.fse.getD default).actualTableLog.toNat | .off => (s.offsets.fse.getD default).actualTableLog.toNat, fun | .ll => (s.litLengths.fse.getD default).maxBits.toNat | .ml => (s.matchLengths.fse.getD default).maxBits.toNat | .off => (s.offsets.fse.getD default).maxBits.toNat, fun | .ll => s.litLengths.state.state.toNat | .ml => s.matchLengths.state.state.toNat | .off => s.offsets.state.state.toNat, ⟨(s.prevOffset.data[0]!).toBitVec.toNat, (s.prevOffset.data[1]!).toBitVec.toNat, (s.prevOffset.data[2]!).toBitVec.toNat⟩⟩ : Zstd.Dec.In).Refused seqs.data.size s.literals.data.size (min s.windowSize.toInt.toNat 131072)
func refused(s sequenceDecs, seqs []seqVals) bool { return true }

// decodeAsm stands for the call of the assembly. Bridge/Trusted.lean proves the contract.
//
//lean:trusted
//lean:requires s != nil && s.br != nil && s.litLengths.fse != nil && s.matchLengths.fse != nil && s.offsets.fse != nil && good(*s) && s.seqSize == 0
//lean:requires 1 <= len(seqs) && len(seqs) < 1<<40 && len(s.literals) < 1<<40 && len(s.br.in) < 1<<45 && (lte56bits ==> few(*s))
//lean:ensures s != nil && s.br != nil && len(seqs) == len(old(seqs)) && gives(*old(s), *s, seqs, errCode, iteration, litRemain)
func (s *sequenceDecs) decodeAsm(seqs []seqVals, lte56bits bool) (errCode, iteration, litRemain int) {
	seqs[0] = seqVals{}
	s.seqSize = 1
	return 0, 0, 0
}

// able says that the sequences are ones that decode makes for these literals.
//
//lean:def Zstd.Exe.Able (seqs.data.toList.map fun q => (⟨q.ll.toBitVec.toNat, q.ml.toBitVec.toNat, q.mo.toBitVec.toNat⟩ : Zstd.Seq.Seq)) literals.data.size
func able(seqs []seqVals, literals []byte) bool { return true }

// sized says that n is the size that decode gives.
//
//lean:def n.toInt = Zstd.Exe.size (seqs.data.toList.map fun q => (⟨q.ll.toBitVec.toNat, q.ml.toBitVec.toNat, q.mo.toBitVec.toNat⟩ : Zstd.Seq.Seq)) + (literals.data.size - ((seqs.data.toList.map fun q => (⟨q.ll.toBitVec.toNat, q.ml.toBitVec.toNat, q.mo.toBitVec.toNat⟩ : Zstd.Seq.Seq)).map fun q => q.ll).sum : Nat)
func sized(seqs []seqVals, literals []byte, n int) bool { return true }

// inside says that what the sequences make fits in out behind the first t bytes.
//
//lean:def t.toInt + Zstd.Exe.size (seqs.data.toList.map fun q => (⟨q.ll.toBitVec.toNat, q.ml.toBitVec.toNat, q.mo.toBitVec.toNat⟩ : Zstd.Seq.Seq)) ≤ out.data.size
func inside(seqs []seqVals, t int, out []byte) bool { return true }

// slack says that c has 32 bytes more than they need.
//
//lean:def t.toInt + Zstd.Exe.size (seqs.data.toList.map fun q => (⟨q.ll.toBitVec.toNat, q.ml.toBitVec.toNat, q.mo.toBitVec.toNat⟩ : Zstd.Seq.Seq)) + 32 ≤ c.toInt
func slack(seqs []seqVals, t, c int) bool { return true }

// start says that b begins with a.
//
//lean:def b.data.toList.take a.data.size = a.data.toList
func start(a, b []byte) bool { return true }

// runs is what the assembly promises.
//
//lean:def Zstd.Exe.Runs w.toInt.toNat (seqs.data.toList.map fun q => (⟨q.ll.toBitVec.toNat, q.ml.toBitVec.toNat, q.mo.toBitVec.toNat⟩ : Zstd.Seq.Seq)) (hist.data.toList.map (·.toNat)) (out.data.toList.map (·.toNat)) (lits.data.toList.map (·.toNat)) (out2.data.toList.map (·.toNat)) t.toInt.toNat pos.toInt.toNat lpos.toInt.toNat
func runs(seqs []seqVals, out, hist, lits, out2 []byte, t, w, pos, lpos int) bool { return true }

// fails says that the format has no such block.
//
//lean:def Zstd.Exe.Fails w.toInt.toNat (seqs.data.toList.map fun q => (⟨q.ll.toBitVec.toNat, q.ml.toBitVec.toNat, q.mo.toBitVec.toNat⟩ : Zstd.Seq.Seq)) (hist.data.toList.map (·.toNat)) (out.data.toList.map (·.toNat)) (lits.data.toList.map (·.toNat)) t.toInt.toNat
func fails(seqs []seqVals, out, hist, lits []byte, t, w int) bool { return true }

// nothing says it of all of out.
//
//lean:def Zstd.Exe.Fails w.toInt.toNat (seqs.data.toList.map fun q => (⟨q.ll.toBitVec.toNat, q.ml.toBitVec.toNat, q.mo.toBitVec.toNat⟩ : Zstd.Seq.Seq)) (hist.data.toList.map (·.toNat)) (out.data.toList.map (·.toNat)) (lits.data.toList.map (·.toNat)) out.data.size
func nothing(seqs []seqVals, out, hist, lits []byte, w int) bool { return true }

// whole says that out2 is out, what the sequences make, and the literals that they leave, which are lits2.
//
//lean:def Zstd.Exe.Whole w.toInt.toNat (seqs.data.toList.map fun q => (⟨q.ll.toBitVec.toNat, q.ml.toBitVec.toNat, q.mo.toBitVec.toNat⟩ : Zstd.Seq.Seq)) (hist.data.toList.map (·.toNat)) (out.data.toList.map (·.toNat)) (lits.data.toList.map (·.toNat)) (out2.data.toList.map (·.toNat)) (lits2.data.toList.map (·.toNat))
func whole(seqs []seqVals, out, hist, lits, out2, lits2 []byte, w int) bool { return true }

// extend is b[:n], in new memory.
//
//lean:requires len(b) <= n && n <= c
//lean:ensures len(result) == n && start(b, result)
func extend(b []byte, n, c int) []byte {
	r := make([]byte, n)
	copy(r, b)
	return r
}

// executeSimpleAsm stands for the call of the assembly. Bridge/Trusted.lean proves the contract.
//
//lean:trusted
//lean:requires able(seqs, literals) && 0 <= t && t <= len(out) && 0 <= windowSize && inside(seqs, t, out) && len(literals) <= litCap && len(out) <= outCap
//lean:requires !useSafe ==> len(literals)+32 <= litCap && slack(seqs, t, outCap)
//lean:requires len(seqs) < 1<<40 && len(hist) < 1<<45 && litCap < 1<<45 && outCap < 1<<47
//lean:ensures len(out) == len(old(out))
//lean:ensures ok ==> 0 <= outPosition && 0 <= litPosition && runs(seqs, old(out), hist, literals, out, t, windowSize, outPosition, litPosition)
//lean:ensures !ok ==> fails(seqs, old(out), hist, literals, t, windowSize) && 0 <= seqIndex && seqIndex < len(seqs)
func executeSimpleAsm(seqs []seqVals, out, hist, literals []byte, t, windowSize, outCap, litCap int, useSafe bool) (ok bool, seqIndex, outPosition, litPosition int) {
	out[0] = hist[0]
	return
}

// kept says that t is s, but for its output and its literals.
//
//lean:def t = { s with out := t.out, outCap := t.outCap, literals := t.literals }
func kept(s, t sequenceDecs) bool { return true }

// room says that n is how long the output of a block may get.
//
//lean:def n.toInt = (if s.limitToCap then min s.outCap.toInt (s.out.data.size + s.outputLimit.toInt) else s.outCap.toInt)
func room(s sequenceDecs, n int) bool { return true }

// spare says that a block of the largest size leaves 32 bytes of that, or one that is as long as the rest of the frame, and that there are as many behind the literals.
//
//lean:def s.literals.data.size + 32 ≤ s.litCap.toInt ∧ s.out.data.size + (if s.maxSyncLen = 0 then min s.windowSize.toInt.toNat 131072 else min s.maxSyncLen.toNat (min s.windowSize.toInt.toNat 131072) : Nat) + 32 ≤ (if s.limitToCap then min s.outCap.toInt (s.out.data.size + s.outputLimit.toInt) else s.outCap.toInt)
func spare(s sequenceDecs) bool { return true }

// syncs is what the assembly promises.
//
//lean:def (⟨(hist.data.toList.map (·.toNat)), (s.out.data.toList.map (·.toNat)), (s.literals.data.toList.map (·.toNat)), s.nSeqs.toInt.toNat, windowSize.toInt.toNat⟩ : Zstd.Sync.Block).Gives (⟨(s.br.getD default).«in».data.toList.map (·.toNat), (s.br.getD default).value.toNat, (s.br.getD default).cursor.toBitVec.toNat, (s.br.getD default).bitsRead.toNat, fun | .ll => (s.litLengths.fse.getD default).dt.data.toList.map (·.toNat) | .ml => (s.matchLengths.fse.getD default).dt.data.toList.map (·.toNat) | .off => (s.offsets.fse.getD default).dt.data.toList.map (·.toNat), fun | .ll => (s.litLengths.fse.getD default).actualTableLog.toNat | .ml => (s.matchLengths.fse.getD default).actualTableLog.toNat | .off => (s.offsets.fse.getD default).actualTableLog.toNat, fun | .ll => (s.litLengths.fse.getD default).maxBits.toNat | .ml => (s.matchLengths.fse.getD default).maxBits.toNat | .off => (s.offsets.fse.getD default).maxBits.toNat, fun | .ll => s.litLengths.state.state.toNat | .ml => s.matchLengths.state.state.toNat | .off => s.offsets.state.state.toNat, ⟨(s.prevOffset.data[0]!).toBitVec.toNat, (s.prevOffset.data[1]!).toBitVec.toNat, (s.prevOffset.data[2]!).toBitVec.toNat⟩⟩ : Zstd.Dec.In) out.data.size (if useSafe then 0 else 32) ⟨errCode.toInt, (t.br.getD default).value.toNat, (t.br.getD default).cursor.toBitVec.toNat, (t.br.getD default).bitsRead.toNat, ⟨(t.prevOffset.data[0]!).toBitVec.toNat, (t.prevOffset.data[1]!).toBitVec.toNat, (t.prevOffset.data[2]!).toBitVec.toNat⟩, (out.data.toList.map (·.toNat)), outPosition.toInt, litPosition.toInt, litRemain.toInt, t.seqSize.toInt⟩ ∧ t = { s with br := t.br, prevOffset := t.prevOffset, seqSize := t.seqSize }
func syncs(s, t sequenceDecs, hist, out []byte, windowSize int, useSafe bool, errCode, outPosition, litPosition, litRemain int) bool {
	return true
}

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

// decodeSyncAsm stands for the call of the assembly. out is the output with all of its room, and begins with s.out. Bridge/Trusted.lean proves the contract.
//
//lean:trusted
//lean:requires s != nil && s.br != nil && s.litLengths.fse != nil && s.matchLengths.fse != nil && s.offsets.fse != nil && good(*s) && s.seqSize == 0
//lean:requires 1 <= s.nSeqs && s.nSeqs < 1<<40 && len(s.literals) < 1<<40 && 0 <= windowSize && (lte56bits ==> few(*s))
//lean:requires len(hist) < 1<<45 && len(s.br.in) < 1<<45 && s.litCap < 1<<45 && s.outCap < 1<<45 && start(s.out, out)
//lean:requires len(s.out) <= len(out) && len(out) <= s.outCap && len(s.literals) <= s.litCap && (!useSafe ==> len(s.literals)+32 <= s.litCap)
//lean:ensures s != nil && s.br != nil && len(out) == len(old(out)) && syncs(*old(s), *s, hist, out, windowSize, useSafe, errCode, outPosition, litPosition, litRemain)
func (s *sequenceDecs) decodeSyncAsm(hist, out []byte, windowSize int, useSafe, lte56bits bool) (errCode, outPosition, litPosition, litRemain, ll, ml, mo int) {
	s.seqSize = 1
	out[0] = 0
	return
}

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

// log2 is n == log2(v).
//
//lean:def n.toNat = Nat.log2 v.toNat
func log2(v, n uint32) bool { return true }

// first64 says that c is b with the first 8 bytes in value.
//
//lean:def c.«in» = b.«in» ∧ (⟨c.value.toNat, c.cursor.toBitVec.toNat, c.bitsRead.toNat⟩ : Zstd.Dec.Bits).Ok (b.«in».data.toList.map (·.toNat)) ∧ c.cursor.toBitVec.toNat + 8 = b.cursor.toBitVec.toNat ∧ c.bitsRead = 0
func first64(b, c bitReader) bool { return true }

// filled says that c is b at the same bit, with at least 32 bits in value or the rest of the stream.
//
//lean:def c.«in» = b.«in» ∧ (⟨c.value.toNat, c.cursor.toBitVec.toNat, c.bitsRead.toNat⟩ : Zstd.Dec.Bits).Ok (b.«in».data.toList.map (·.toNat)) ∧ 8 * c.cursor.toBitVec.toNat + b.bitsRead.toNat = 8 * b.cursor.toBitVec.toNat + c.bitsRead.toNat ∧ (c.cursor.toBitVec.toNat = 0 ∨ c.bitsRead.toNat ≤ 32) ∧ (c = b ∧ b.bitsRead.toNat < 32 ∨ c.cursor.toBitVec.toNat = 0 ∨ c.cursor.toBitVec.toNat + 4 = b.cursor.toBitVec.toNat)
func filled(b, c bitReader) bool { return true }

// filling says that c is b with some of the last bytes of the stream in value, and all of them counted in bitsRead.
//
//lean:def c.«in» = b.«in» ∧ c.value.toNat = Zstd.Huff.stream (b.«in».data.toList.map (·.toNat)) / 2 ^ (8 * c.cursor.toBitVec.toNat) % 2 ^ 64 ∧ c.cursor.toBitVec.toNat ≤ b.cursor.toBitVec.toNat ∧ b.cursor.toBitVec.toNat ≤ 3 ∧ c.bitsRead.toNat + 8 * b.cursor.toBitVec.toNat = b.bitsRead.toNat
func filling(b, c bitReader) bool { return true }

// shifted says that r is the n bits of value behind the first bitsRead ones, and that c is b behind them.
//
//lean:def c = { b with bitsRead := b.bitsRead + n } ∧ r.toNat < 2 ^ n.toNat ∧ (b.bitsRead.toNat + n.toNat ≤ 64 → r.toNat = b.value.toNat / 2 ^ (64 - b.bitsRead.toNat - n.toNat) % 2 ^ n.toNat)
func shifted(b, c bitReader, n uint8, r uint32) bool { return true }

// got says that r is the next n bits, if value has as many, and that c is b behind them.
//
//lean:def c = { b with bitsRead := b.bitsRead + n } ∧ 0 ≤ r.toInt ∧ r.toInt < 2 ^ n.toNat ∧ (b.bitsRead.toNat + n.toNat ≤ 64 → Zstd.Seq.take (Zstd.Huff.stream (b.«in».data.toList.map (·.toNat))) (⟨b.value.toNat, b.cursor.toBitVec.toNat, b.bitsRead.toNat⟩ : Zstd.Dec.Bits).at n.toNat = some (r.toInt.toNat, (⟨c.value.toNat, c.cursor.toBitVec.toNat, c.bitsRead.toNat⟩ : Zstd.Dec.Bits).at))
func got(b, c bitReader, n uint8, r int) bool { return true }

// words says that dt has 1<<log words.
//
//lean:def log.toNat ≤ 9 ∧ dt.data.size = 2 ^ log.toNat
func words(dt []decSymbol, log uint8) bool { return true }

// began says that st is the state that the next log bits of b choose from dt, and that c is b behind them. If b has not as many, bitsRead is above 64.
//
//lean:def c.«in» = b.«in» ∧ (⟨c.value.toNat, c.cursor.toBitVec.toNat, c.bitsRead.toNat⟩ : Zstd.Dec.Bits).Ok (b.«in».data.toList.map (·.toNat)) ∧ (c.cursor.toBitVec.toNat = 0 ∨ c.cursor.toBitVec.toNat = b.cursor.toBitVec.toNat ∨ c.cursor.toBitVec.toNat + 4 = b.cursor.toBitVec.toNat) ∧ c.bitsRead.toNat ≤ b.bitsRead.toNat + log.toNat ∧ (64 < b.bitsRead.toNat → 64 < c.bitsRead.toNat) ∧ ∃ i, i < 2 ^ log.toNat ∧ st = dt.data[i]! ∧ (b.bitsRead.toNat ≤ 64 → Zstd.Seq.take (Zstd.Huff.stream (b.«in».data.toList.map (·.toNat))) (⟨b.value.toNat, b.cursor.toBitVec.toNat, b.bitsRead.toNat⟩ : Zstd.Dec.Bits).at log.toNat = if c.bitsRead.toNat ≤ 64 then some (i, (⟨c.value.toNat, c.cursor.toBitVec.toNat, c.bitsRead.toNat⟩ : Zstd.Dec.Bits).at) else none)
func began(b, c bitReader, log uint8, dt []decSymbol, st decSymbol) bool { return true }

// begun says the same of a sequenceDec, whose table stays.
//
//lean:def (∃ dt, dt.data.toList = (s.fse.getD default).dt.data.toList.take (2 ^ (s.fse.getD default).actualTableLog.toNat) ∧ began b c (s.fse.getD default).actualTableLog dt t.state.state) ∧ t = { s with state := t.state }
func begun(s, t sequenceDec, b, c bitReader) bool { return true }

// holds says that the table has the words that its log says.
//
//lean:def d.dt.data.size = 512 ∧ d.actualTableLog.toNat ≤ 9
func holds(d fseDecoder) bool { return true }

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

// is says that c is b.
//
//lean:def c = b
func is(b, c bitReader) bool { return true }

// clone is a copy of b.
//
//lean:requires b != nil
//lean:ensures result != nil && is(*b, *result)
func clone(b *bitReader) *bitReader {
	return &bitReader{in: slices.Clone(b.in), value: b.value, cursor: b.cursor, bitsRead: b.bitsRead}
}

// firsts says that dt is the first n words of the table.
//
//lean:def dt.data.toList = d.dt.data.toList.take n.toInt.toNat
func firsts(d fseDecoder, n int, dt []decSymbol) bool { return true }

// table is d.dt[:n], in new memory.
//
//lean:requires d != nil && 0 <= n && n <= 512 && holds(*d)
//lean:ensures len(result) == n && firsts(*d, n, result)
func table(d *fseDecoder, n int) []decSymbol { return slices.Clone(d.dt[:n]) }
