// Package decgo is zstd's decode and executeSimple, with the contracts of the assembly that they call.
//
//lean:import Bridge.DecFacts
//lean:import Bridge.ExeSpec
package decgo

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

// done says that seqs and t are what the format says, and that t has the literals and the output of s.
//
//lean:def (⟨(s.br.getD default).«in».data.toList.map (·.toNat), (s.br.getD default).value.toNat, (s.br.getD default).cursor.toBitVec.toNat, (s.br.getD default).bitsRead.toNat, fun | .ll => (s.litLengths.fse.getD default).dt.data.toList.map (·.toNat) | .ml => (s.matchLengths.fse.getD default).dt.data.toList.map (·.toNat) | .off => (s.offsets.fse.getD default).dt.data.toList.map (·.toNat), fun | .ll => (s.litLengths.fse.getD default).actualTableLog.toNat | .ml => (s.matchLengths.fse.getD default).actualTableLog.toNat | .off => (s.offsets.fse.getD default).actualTableLog.toNat, fun | .ll => (s.litLengths.fse.getD default).maxBits.toNat | .ml => (s.matchLengths.fse.getD default).maxBits.toNat | .off => (s.offsets.fse.getD default).maxBits.toNat, fun | .ll => s.litLengths.state.state.toNat | .ml => s.matchLengths.state.state.toNat | .off => s.offsets.state.state.toNat, ⟨(s.prevOffset.data[0]!).toBitVec.toNat, (s.prevOffset.data[1]!).toBitVec.toNat, (s.prevOffset.data[2]!).toBitVec.toNat⟩⟩ : Zstd.Dec.In).Done seqs.data.size s.literals.data.size (min s.windowSize.toInt.toNat 131072) (seqs.data.toList.map fun q => (⟨q.ll.toBitVec.toNat, q.ml.toBitVec.toNat, q.mo.toBitVec.toNat⟩ : Zstd.Seq.Seq)) ⟨(t.prevOffset.data[0]!).toBitVec.toNat, (t.prevOffset.data[1]!).toBitVec.toNat, (t.prevOffset.data[2]!).toBitVec.toNat⟩ t.seqSize.toInt ∧ t.literals = s.literals ∧ t.out = s.out
func done(s, t sequenceDecs, seqs []seqVals) bool { return true }

// refused says that the format has no such block, of as many sequences as seqs has.
//
//lean:def (⟨(s.br.getD default).«in».data.toList.map (·.toNat), (s.br.getD default).value.toNat, (s.br.getD default).cursor.toBitVec.toNat, (s.br.getD default).bitsRead.toNat, fun | .ll => (s.litLengths.fse.getD default).dt.data.toList.map (·.toNat) | .ml => (s.matchLengths.fse.getD default).dt.data.toList.map (·.toNat) | .off => (s.offsets.fse.getD default).dt.data.toList.map (·.toNat), fun | .ll => (s.litLengths.fse.getD default).actualTableLog.toNat | .ml => (s.matchLengths.fse.getD default).actualTableLog.toNat | .off => (s.offsets.fse.getD default).actualTableLog.toNat, fun | .ll => (s.litLengths.fse.getD default).maxBits.toNat | .ml => (s.matchLengths.fse.getD default).maxBits.toNat | .off => (s.offsets.fse.getD default).maxBits.toNat, fun | .ll => s.litLengths.state.state.toNat | .ml => s.matchLengths.state.state.toNat | .off => s.offsets.state.state.toNat, ⟨(s.prevOffset.data[0]!).toBitVec.toNat, (s.prevOffset.data[1]!).toBitVec.toNat, (s.prevOffset.data[2]!).toBitVec.toNat⟩⟩ : Zstd.Dec.In).Refused seqs.data.size s.literals.data.size (min s.windowSize.toInt.toNat 131072)
func refused(s sequenceDecs, seqs []seqVals) bool { return true }

// decodeAsm stands for the call of the assembly.
//
//lean:trusted
//lean:requires s != nil && s.br != nil && s.litLengths.fse != nil && s.matchLengths.fse != nil && s.offsets.fse != nil && good(*s) && s.seqSize == 0
//lean:requires 1 <= len(seqs) && len(seqs) < 1<<40 && len(s.literals) < 1<<40 && (lte56bits ==> few(*s))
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

// executeSimpleAsm stands for the call of the assembly.
//
//lean:trusted
//lean:requires able(seqs, literals) && 0 <= t && t <= len(out) && 0 <= windowSize && inside(seqs, t, out) && len(literals) <= litCap && len(out) <= outCap
//lean:requires !useSafe ==> len(literals)+32 <= litCap && slack(seqs, t, outCap)
//lean:requires len(seqs) < 1<<40
//lean:ensures len(out) == len(old(out))
//lean:ensures ok ==> 0 <= outPosition && 0 <= litPosition && runs(seqs, old(out), hist, literals, out, t, windowSize, outPosition, litPosition)
//lean:ensures !ok ==> fails(seqs, old(out), hist, literals, t, windowSize) && 0 <= seqIndex && seqIndex < len(seqs)
func executeSimpleAsm(seqs []seqVals, out, hist, literals []byte, t, windowSize, outCap, litCap int, useSafe bool) (ok bool, seqIndex, outPosition, litPosition int) {
	out[0] = hist[0]
	return
}
