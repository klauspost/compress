// Package encgo is the loop of zstd's encode that writes the sequences, with the contract of the assembly that it calls, and buildCTable, which makes its tables.
//
//lean:import TCB.Enc
//lean:import TCB.Code
//lean:import TCB.Counts
//lean:import TCB.Section
//lean:import TCB.Literals
//lean:import TCB.Block
//lean:import TCB.Whole
package encgo

import "slices"

// few says that no bits are waiting but those that w counts.
//
//lean:def w.c.toNat < 2 ^ w.nb.toNat
func few(w bitState) bool { return true }

// fits says that the tables are good for the sequences behind number stop up to number last, from these states.
//
//lean:def (⟨fun | .off => ofTT.data.toList.map (·.deltaNbBits.toNat) | .ml => mlTT.data.toList.map (·.deltaNbBits.toNat) | .ll => llTT.data.toList.map (·.deltaNbBits.toNat), fun | .off => ofTT.data.toList.map (·.deltaFindState.toInt) | .ml => mlTT.data.toList.map (·.deltaFindState.toInt) | .ll => llTT.data.toList.map (·.deltaFindState.toInt), fun | .off => ofTT.data.toList.map (·.outBits.toNat) | .ml => mlTT.data.toList.map (·.outBits.toNat) | .ll => llTT.data.toList.map (·.outBits.toNat), fun | .off => ofTab.data.toList.map (·.toNat) | .ml => mlTab.data.toList.map (·.toNat) | .ll => llTab.data.toList.map (·.toNat), fun | .off => seqs.data.toList.map (·.offset.toNat) | .ml => seqs.data.toList.map (·.matchLen.toNat) | .ll => seqs.data.toList.map (·.litLen.toNat), fun | .off => seqs.data.toList.map (·.ofCode.toNat) | .ml => seqs.data.toList.map (·.mlCode.toNat) | .ll => seqs.data.toList.map (·.llCode.toNat)⟩ : Zstd.Enc.In).Fits (stop.toInt + 1).toNat (last.toInt - stop.toInt).toNat (fun | .off => ofState.toNat | .ml => mlState.toNat | .ll => llState.toNat)
func fits(seqs []seq, stop, last int, ofTT, mlTT, llTT []symbolTransform, ofTab, mlTab, llTab []uint16, ofState, mlState, llState uint16) bool {
	return true
}

// wrote says that these sequences are written, from the output out, the bits of w and these states, and that out2, w2 and the other states are what that leaves.
//
//lean:def (⟨fun | .off => ofTT.data.toList.map (·.deltaNbBits.toNat) | .ml => mlTT.data.toList.map (·.deltaNbBits.toNat) | .ll => llTT.data.toList.map (·.deltaNbBits.toNat), fun | .off => ofTT.data.toList.map (·.deltaFindState.toInt) | .ml => mlTT.data.toList.map (·.deltaFindState.toInt) | .ll => llTT.data.toList.map (·.deltaFindState.toInt), fun | .off => ofTT.data.toList.map (·.outBits.toNat) | .ml => mlTT.data.toList.map (·.outBits.toNat) | .ll => llTT.data.toList.map (·.outBits.toNat), fun | .off => ofTab.data.toList.map (·.toNat) | .ml => mlTab.data.toList.map (·.toNat) | .ll => llTab.data.toList.map (·.toNat), fun | .off => seqs.data.toList.map (·.offset.toNat) | .ml => seqs.data.toList.map (·.matchLen.toNat) | .ll => seqs.data.toList.map (·.litLen.toNat), fun | .off => seqs.data.toList.map (·.ofCode.toNat) | .ml => seqs.data.toList.map (·.mlCode.toNat) | .ll => seqs.data.toList.map (·.llCode.toNat)⟩ : Zstd.Enc.In).Wrote (stop.toInt + 1).toNat (last.toInt - stop.toInt).toNat (fun | .off => ofState.toNat | .ml => mlState.toNat | .ll => llState.toNat) (out.data.toList.map (·.toNat)) ⟨w.c.toNat, w.nb.toNat, w.pos.toInt.toNat⟩ (fun | .off => ofState2.toNat | .ml => mlState2.toNat | .ll => llState2.toNat) (out2.data.toList.map (·.toNat)) ⟨w2.c.toNat, w2.nb.toNat, w2.pos.toInt.toNat⟩
func wrote(seqs []seq, stop, last int, ofTT, mlTT, llTT []symbolTransform, ofTab, mlTab, llTab []uint16, ofState, mlState, llState uint16, out []byte, w bitState, ofState2, mlState2, llState2 uint16, out2 []byte, w2 bitState) bool {
	return true
}

// valid says that d has probabilities as readNCount checks them: Zstd.Fse.Valid of the assembly proofs. There are at most 255 symbols.
//
//lean:def d.norm.data.size = 256 ∧ d.symbolLen.toNat ≤ 255 ∧ Zstd.Fse.Valid d.actualTableLog.toNat ((d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat)
func valid(d fseEncoder) bool { return true }

// same says that e has the probabilities of d.
//
//lean:def e.symbolLen = d.symbolLen ∧ e.actualTableLog = d.actualTableLog ∧ e.norm = d.norm
func same(d, e fseEncoder) bool { return true }

// sized says that the tables are as long as they must be.
//
//lean:def d.ct.tableSymbol.data.size = 2 ^ d.actualTableLog.toNat ∧ d.ct.stateTable.data.size = 2 ^ d.actualTableLog.toNat ∧ d.ct.symbolTT.data.size = 256
func sized(d fseEncoder) bool { return true }

// encodes says that the tables encode for the decoding table of RFC 8878, 4.1.1, for the probabilities in d.
//
//lean:def (⟨fun c => (d.ct.symbolTT.data.toList.map (·.deltaNbBits.toNat)).getD c 0, fun c => (d.ct.symbolTT.data.toList.map (·.deltaFindState.toInt)).getD c 0, fun c => (d.ct.symbolTT.data.toList.map (·.outBits.toNat)).getD c 0, fun i => (d.ct.stateTable.data.toList.map (·.toNat)).getD i 0⟩ : Zstd.Enc.Table).For d.actualTableLog.toNat ((d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat)
func encodes(d fseEncoder) bool { return true }

// aside says that d and e have the same fields, but for the tables, zeroBits, and those of same.
//
//lean:def e.count = d.count ∧ e.maxCount = d.maxCount ∧ e.clearCount = d.clearCount ∧ e.useRLE = d.useRLE ∧ e.preDefined = d.preDefined ∧ e.reUsed = d.reUsed ∧ e.rleVal = d.rleVal ∧ e.maxBits = d.maxBits
func aside(d, e fseEncoder) bool { return true }

// histogram says that d has the counts of length codes, all of them below symbolLen, which is at most 53.
//
//lean:def d.norm.data.size = 256 ∧ d.count.data.size = 256 ∧ 1 ≤ d.symbolLen.toNat ∧ d.symbolLen.toNat ≤ 53 ∧ 1 ≤ length.toInt ∧ length.toInt < 65536 ∧ Zstd.Written.upto (Bridge.Sharing.ct d.count) d.symbolLen.toNat = length.toInt.toNat
func histogram(d fseEncoder, length int) bool { return true }

// normalized says that d and e have the same fields, but for the probabilities, their log, the tables, zeroBits and useRLE.
//
//lean:def e = { d with norm := e.norm, actualTableLog := e.actualTableLog, ct := e.ct, zeroBits := e.zeroBits, useRLE := e.useRLE } ∧ e.norm.data.size = 256
func normalized(d, e fseEncoder) bool { return true }

// shared says that each symbol that is used has a probability, no other has one, and that they add up to the size of the table.
//
//lean:def Bridge.Sharing.Done d.count d.symbolLen d.actualTableLog d.norm
func shared(d fseEncoder) bool { return true }

// describable says that writeCount can write the probabilities: they fill a table of 32 to 512 cells, and the last of them is not 0.
//
//lean:def Bridge.Writing.Table d.norm d.symbolLen d.actualTableLog
func describable(d fseEncoder) bool { return true }

// equal says that d and e are the same.
//
//lean:def d = e
func equal(d, e fseEncoder) bool { return true }

// headed says that out is old and what says which table comes, and nothing more: the one code of the block, nothing if the decoder has the table, or the table as RFC 8878, 4.1.1, writes it.
//
//lean:def if d.useRLE = true then out.data.toList = old.data.toList ++ [d.rleVal] else if d.preDefined = true ∨ d.reUsed = true then out = old else Bridge.Writing.Tabled d.norm d.symbolLen d.actualTableLog old out
func headed(d fseEncoder, old, out []byte) bool { return true }

// The next words are for chooseComp.

// knows says that the table of d has each code that cur counts.
//
//lean:def d.useRLE = false ∧ cur.symbolLen.toNat ≤ d.symbolLen.toNat ∧ ∀ k : Nat, k < cur.symbolLen.toNat → cur.count.data[k]! ≠ 0 → d.norm.data[k]! ≠ 0
func knows(d, cur fseEncoder) bool { return true }

// usable says that d has room for all entries, or that approxSize refuses it: it has no symbols yet, or it is for blocks with one code.
//
//lean:def d.norm.data.size = 256 ∧ (d.useRLE = true ∨ d.symbolLen = 0 ∨ d.ct.symbolTT.data.size = 256)
func usable(d fseEncoder) bool { return true }

// topped says that the last code is counted.
//
//lean:def d.count.data[d.symbolLen.toNat - 1]! ≠ 0
func topped(d fseEncoder) bool { return true }

// peaked says that maxCount is the count of a code.
//
//lean:def 0 ≤ d.maxCount.toInt ∧ ∃ k : Nat, k < d.symbolLen.toNat ∧ (d.count.data[k]!).toNat = d.maxCount.toInt.toNat
func peaked(d fseEncoder) bool { return true }

// counts says that val is a code of the block.
//
//lean:def val.toNat < d.symbolLen.toNat ∧ d.count.data[val.toNat]! ≠ 0
func counts(d fseEncoder, val byte) bool { return true }

// only says that val is the only one.
//
//lean:def counts d val ∧ ∀ k : Nat, k < d.symbolLen.toNat → d.count.data[k]! ≠ 0 → k = val.toNat
func only(d fseEncoder, val byte) bool { return true }

// single says that d is the table for a block with the one code val: it has one state, and needs no bits.
//
//lean:def d.useRLE = true ∧ d.rleVal = val ∧ d.actualTableLog = 0 ∧ d.ct.stateTable.data.size = 1 ∧ d.ct.symbolTT.data.size = 256 ∧ (d.ct.symbolTT.data[val.toNat]!).deltaNbBits = 0 ∧ (d.ct.symbolTT.data[val.toNat]!).deltaFindState = 0
func single(d fseEncoder, val byte) bool { return true }

// remade says that d and e have the same fields, but for the probabilities, their log, the tables, zeroBits, useRLE and rleVal.
//
//lean:def e = { d with norm := e.norm, actualTableLog := e.actualTableLog, ct := e.ct, zeroBits := e.zeroBits, useRLE := e.useRLE, rleVal := e.rleVal } ∧ e.norm.data.size = 256
func remade(d, e fseEncoder) bool { return true }

// The next words are for genCodes.

// small says that each number has a code.
//
//lean:def ∀ k : Nat, k < seqs.data.size → (seqs.data[k]!).litLen.toNat < 2 ^ 17 ∧ (seqs.data[k]!).matchLen.toNat < 2 ^ 17 ∧ 1 ≤ (seqs.data[k]!).offset.toNat ∧ (seqs.data[k]!).offset.toNat < 2 ^ 31
func small(seqs []seq) bool { return true }

// allCoded says that the sequences have their codes, and that nothing else of them is changed.
//
//lean:def new.data.size = old.data.size ∧ (∀ k : Nat, k < old.data.size → new.data[k]! = { old.data[k]! with llCode := (new.data[k]!).llCode, mlCode := (new.data[k]!).mlCode, ofCode := (new.data[k]!).ofCode }) ∧ Zstd.Written.Named old.data.size (fun k => (old.data[k]!).litLen.toNat) (fun k => (old.data[k]!).matchLen.toNat + 3) (fun k => (old.data[k]!).offset.toNat) (fun k => (new.data[k]!).llCode.toNat) (fun k => (new.data[k]!).mlCode.toNat) (fun k => (new.data[k]!).ofCode.toNat)
func allCoded(old, new []seq) bool { return true }

// fresh says that d has room for 256 counts and probabilities.
//
//lean:def d.count.data.size = 256 ∧ d.norm.data.size = 256
func fresh(d fseEncoder) bool { return true }

// recounted says that d and e have the same fields, but for the counts, and what HistogramFinished sets.
//
//lean:def e = { d with count := e.count, symbolLen := e.symbolLen, maxCount := e.maxCount, clearCount := e.clearCount }
func recounted(d, e fseEncoder) bool { return true }

// histogramLL says that d has the histogram of the codes for literal lengths.
//
//lean:def Zstd.Written.Histogram .ll (fun k => (seqs.data[k]!).llCode.toNat) seqs.data.size d.count d.symbolLen d.maxCount
func histogramLL(d fseEncoder, seqs []seq) bool { return true }

// histogramOF says that d has the histogram of the codes for offsets.
//
//lean:def Zstd.Written.Histogram .off (fun k => (seqs.data[k]!).ofCode.toNat) seqs.data.size d.count d.symbolLen d.maxCount
func histogramOF(d fseEncoder, seqs []seq) bool { return true }

// histogramML says that d has the histogram of the codes for match lengths.
//
//lean:def Zstd.Written.Histogram .ml (fun k => (seqs.data[k]!).mlCode.toNat) seqs.data.size d.count d.symbolLen d.maxCount
func histogramML(d fseEncoder, seqs []seq) bool { return true }

// The next words are for setBits.

// otherwise says that d and e have the same fields but for symbolTT and maxBits, and that symbolTT has the same transforms, but for outBits.
//
//lean:def e = { d with ct := { d.ct with symbolTT := e.ct.symbolTT }, maxBits := e.maxBits } ∧ e.ct.symbolTT.data.size = d.ct.symbolTT.data.size ∧ ∀ k : Nat, e.ct.symbolTT.data[k]! = { d.ct.symbolTT.data[k]! with outBits := (e.ct.symbolTT.data[k]!).outBits }
func otherwise(d, e fseEncoder) bool { return true }

// extras says it of all symbols of the encoder, or of the one code of a table for one code.
//
//lean:def ∀ k : Nat, k < 256 → (e.ct.symbolTT.data[k]!).outBits.toNat = if d.useRLE = true ∧ k = d.rleVal.toNat ∨ d.useRLE = false ∧ k < d.symbolLen.toNat then (if bits.data.size = 0 then k else (bits.data[k]!).toNat) else (d.ct.symbolTT.data[k]!).outBits.toNat
func extras(d, e fseEncoder, bits []byte) bool { return true }

// eq says that a and b have the same bytes.
//
//lean:def a = b
func eq(a, b []byte) bool { return true }

// The next words are for encodeStream. t is the part of a sequence: 0 for literal lengths, 1 for offsets, and else match lengths.

// named says that each number has its code.
//
//lean:def Zstd.Written.Named seqs.data.size (fun k => (seqs.data[k]!).litLen.toNat) (fun k => (seqs.data[k]!).matchLen.toNat + 3) (fun k => (seqs.data[k]!).offset.toNat) (fun k => (seqs.data[k]!).llCode.toNat) (fun k => (seqs.data[k]!).mlCode.toNat) (fun k => (seqs.data[k]!).ofCode.toNat)
func named(seqs []seq) bool { return true }

// explained says that d has the right number of extra bits for each of its codes.
//
//lean:def Zstd.Written.Explains (Zstd.Dec.part t.toInt.toNat) (⟨fun c => (d.ct.symbolTT.data.toList.map (·.deltaNbBits.toNat)).getD c 0, fun c => (d.ct.symbolTT.data.toList.map (·.deltaFindState.toInt)).getD c 0, fun c => (d.ct.symbolTT.data.toList.map (·.outBits.toNat)).getD c 0, fun i => (d.ct.stateTable.data.toList.map (·.toNat)).getD i 0⟩ : Zstd.Enc.Table) (if d.useRLE then .rle d.rleVal.toNat else .fse d.actualTableLog.toNat ((d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat))
func explained(t int, d fseEncoder) bool { return true }

// suits says that the table of d has the codes of the sequences, or that they are its one code. A table that setBits leaves alone has its extra bits already.
//
//lean:def Zstd.Written.Suits (Zstd.Dec.part t.toInt.toNat) (⟨fun c => (d.ct.symbolTT.data.toList.map (·.deltaNbBits.toNat)).getD c 0, fun c => (d.ct.symbolTT.data.toList.map (·.deltaFindState.toInt)).getD c 0, fun c => (d.ct.symbolTT.data.toList.map (·.outBits.toNat)).getD c 0, fun i => (d.ct.stateTable.data.toList.map (·.toNat)).getD i 0⟩ : Zstd.Enc.Table) (fun k => match Zstd.Dec.part t.toInt.toNat with | .ll => (seqs.data[k]!).llCode.toNat | .ml => (seqs.data[k]!).mlCode.toNat | .off => (seqs.data[k]!).ofCode.toNat) seqs.data.size (if d.useRLE then .rle d.rleVal.toNat else .fse d.actualTableLog.toNat ((d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat)) ∧ d.norm.data.size = 256 ∧ 1 ≤ d.symbolLen.toNat ∧ d.symbolLen.toNat ≤ Zstd.Dec.codes (Zstd.Dec.part t.toInt.toNat) ∧ (d.useRLE = true → d.actualTableLog = 0) ∧ d.ct.stateTable.data.size = 2 ^ d.actualTableLog.toNat ∧ d.ct.symbolTT.data.size = 256 ∧ (d.reUsed = true ∨ d.preDefined = true → d.useRLE = false ∧ explained t d)
func suits(t int, d fseEncoder, seqs []seq) bool { return true }

// extended says that e is d with the extra bits of its codes. The one state of a table for one code is 0 then, and maxBits can change.
//
//lean:def explained t e ∧ (d.reUsed = true ∨ d.preDefined = true → e = d) ∧ e = { d with ct := { d.ct with symbolTT := e.ct.symbolTT, stateTable := e.ct.stateTable }, maxBits := e.maxBits } ∧ (d.useRLE = false → e.ct.stateTable = d.ct.stateTable) ∧ e.ct.stateTable.data.size = d.ct.stateTable.data.size ∧ e.ct.symbolTT.data.size = d.ct.symbolTT.data.size ∧ ∀ k : Nat, e.ct.symbolTT.data[k]! = { d.ct.symbolTT.data[k]! with outBits := (e.ct.symbolTT.data[k]!).outBits }
func extended(t int, d, e fseEncoder) bool { return true }

// said says that new is old and a bitstream, from which a decoder with these tables gets the sequences and no more.
//
//lean:def ∃ stream, new.data.toList.map (·.toNat) = old.data.toList.map (·.toNat) ++ stream ∧ Zstd.Written.Says (fun | .ll => (if ll.useRLE then .rle ll.rleVal.toNat else .fse ll.actualTableLog.toNat ((ll.norm.data.toList.map (·.toInt)).take ll.symbolLen.toNat)) | .off => (if of.useRLE then .rle of.rleVal.toNat else .fse of.actualTableLog.toNat ((of.norm.data.toList.map (·.toInt)).take of.symbolLen.toNat)) | .ml => (if ml.useRLE then .rle ml.rleVal.toNat else .fse ml.actualTableLog.toNat ((ml.norm.data.toList.map (·.toInt)).take ml.symbolLen.toNat))) (seqs.data.toList.map fun s => ⟨s.litLen.toNat, s.matchLen.toNat + 3, s.offset.toNat⟩) stream
func said(old, new []byte, seqs []seq, ll, of, ml fseEncoder) bool { return true }

// The next words are for encodeTables.

// blank says that d can take the histogram and the table of a block.
//
//lean:def d.count.data.size = 256 ∧ d.norm.data.size = 256 ∧ d.reUsed = false ∧ d.preDefined = false ∧ d.actualTableLog.toNat ≤ 9
func blank(d fseEncoder) bool { return true }

// good says that d has the tables for its probabilities, with the extra bits of its codes, and no more codes and no larger table than part t can have.
//
//lean:def d.useRLE = false ∧ 1 ≤ d.symbolLen.toNat ∧ d.symbolLen.toNat ≤ Zstd.Dec.codes (Zstd.Dec.part t.toInt.toNat) ∧ d.actualTableLog.toNat ≤ (if Zstd.Dec.part t.toInt.toNat = .off then 8 else 9) ∧ d.ct.stateTable.data.size = 2 ^ d.actualTableLog.toNat ∧ d.ct.symbolTT.data.size = 256 ∧ Zstd.Fse.Valid d.actualTableLog.toNat ((d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat) ∧ encodes d ∧ explained t d
func good(t int, d fseEncoder) bool { return true }

// standing says that chooseComp never takes the table of the block before, or that it is good.
//
//lean:def d.norm.data.size = 256 ∧ (d.useRLE = true ∨ d.symbolLen = 0 ∨ d.reUsed = true ∧ good t d)
func standing(t int, d fseEncoder) bool { return true }

// standard says that d has the table of Predefined_Mode.
//
//lean:def d.norm.data.size = 256 ∧ d.preDefined = true ∧ good t d ∧ (d.actualTableLog.toNat, (d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat) = Zstd.Dec.default' (Zstd.Dec.part t.toInt.toNat)
func standard(t int, d fseEncoder) bool { return true }

// fronted says that new is old, the number of sequences, the modes, and what they say of the tables ll, of and ml, for a decoder that has the tables of llPrev, ofPrev and mlPrev.
// If one of these is for one code or has no symbols, nothing is said of what the decoder has: the block then can't ask for it again.
//
//lean:def ∃ front, new.data.toList.map (·.toNat) = old.data.toList.map (·.toNat) ++ front ∧ Zstd.Written.Front (fun | .ll => if llPrev.useRLE = true ∨ llPrev.symbolLen = 0 then none else some (.fse llPrev.actualTableLog.toNat ((llPrev.norm.data.toList.map (·.toInt)).take llPrev.symbolLen.toNat)) | .off => if ofPrev.useRLE = true ∨ ofPrev.symbolLen = 0 then none else some (.fse ofPrev.actualTableLog.toNat ((ofPrev.norm.data.toList.map (·.toInt)).take ofPrev.symbolLen.toNat)) | .ml => if mlPrev.useRLE = true ∨ mlPrev.symbolLen = 0 then none else some (.fse mlPrev.actualTableLog.toNat ((mlPrev.norm.data.toList.map (·.toInt)).take mlPrev.symbolLen.toNat))) seqs.data.size (fun | .ll => (if ll.useRLE then .rle ll.rleVal.toNat else .fse ll.actualTableLog.toNat ((ll.norm.data.toList.map (·.toInt)).take ll.symbolLen.toNat)) | .off => (if of.useRLE then .rle of.rleVal.toNat else .fse of.actualTableLog.toNat ((of.norm.data.toList.map (·.toInt)).take of.symbolLen.toNat)) | .ml => (if ml.useRLE then .rle ml.rleVal.toNat else .fse ml.actualTableLog.toNat ((ml.norm.data.toList.map (·.toInt)).take ml.symbolLen.toNat))) front
func fronted(old, new []byte, seqs []seq, llPrev, ofPrev, mlPrev, ll, of, ml fseEncoder) bool {
	return true
}

// The next words are for the literals. d and e are huff0's Scratch, and dict is what dictLitEnc points to.

// huffReady says that d may be given to a call of huff0. A table log of 0 is the usual one.
//
//lean:def (pk% d).Ready ∧ ((pk% d).log = 0 ∨ 5 ≤ (pk% d).log ∧ (pk% d).log ≤ 11)
func huffReady(d huff0Scratch) bool { return true }

// huffEqual says that d and e are the same.
//
//lean:def e = d
func huffEqual(d, e huff0Scratch) bool { return true }

// littered says that new is old and the literals section for lits, for each decoder that has the table that d or dict has for it, and that e then has the table of that decoder.
//
//lean:def ∃ sect, new.data.toList.map (·.toNat) = old.data.toList.map (·.toNat) ++ sect ∧ Zstd.Written.Continues (pk% d).held (dict.map fun s => (pk% s).held) (pk% e).held none sect (lits.data.toList.map (·.toNat))
func littered(d huff0Scratch, dict *huff0Scratch, e huff0Scratch, lits, old, new []byte) bool {
	return true
}

// undone says that e, or what RestorePrevTable makes of it if it has a new table, has no table that a decoder without this section doesn't have.
//
//lean:def Zstd.Written.Undoes (pk% d).held (dict.map fun s => (pk% s).held) (pk% e).held newTable
func undone(d huff0Scratch, dict *huff0Scratch, e huff0Scratch, newTable bool) bool { return true }

// The next words say what new has behind old: a block of lits alone, for each decoder that has the table that d or dict has for it, and e then has the table of that decoder.
// If used is false, dict stays.
//
//lean:def ∃ blk, new.data.toList.map (·.toNat) = old.data.toList.map (·.toNat) ++ blk ∧ Zstd.Written.Alone last (pk% d).held (dict.map fun s => (pk% s).held) (pk% e).held (if used then none else dict.map fun s => (pk% s).held) blk (lits.data.toList.map (·.toNat))
func alone(last bool, d huff0Scratch, dict *huff0Scratch, e huff0Scratch, used bool, lits, old, new []byte) bool {
	return true
}

// A Raw_Block of src.
//
//lean:def new.data.toList.map (·.toNat) = old.data.toList.map (·.toNat) ++ (Zstd.Written.top last 0 src.data.size ++ src.data.toList.map (·.toNat))
func copied(last bool, src, old, new []byte) bool { return true }

// An RLE_Block of n times v.
//
//lean:def new.data.toList.map (·.toNat) = old.data.toList.map (·.toNat) ++ (Zstd.Written.top last 1 n.toNat ++ [v.toNat])
func repeated(last bool, v byte, n uint32, old, new []byte) bool { return true }

// waits says that huff0 can't use a table of its own in d while that of the dictionary waits: dict is there, and no block has used it.
//
//lean:def (pk% d).held.Waits (if used then none else dict.map fun s => (pk% s).held)
func waits(d huff0Scratch, dict *huff0Scratch, used bool) bool { return true }

// The next words are for encodeBlock.

// made says that the sequences and the literals make org for some decoder, and that no offset is too large for a code.
//
//lean:def (∃ window hist prev r, Zstd.Written.Makes window hist prev (seqs.data.toList.map fun s => ⟨s.litLen.toNat, s.matchLen.toNat + 3, s.offset.toNat⟩) (literals.data.toList.map (·.toNat)) (org.data.toList.map (·.toNat)) r) ∧ ∀ k : Nat, k < seqs.data.size → 1 ≤ (seqs.data[k]!).offset.toNat ∧ (seqs.data[k]!).offset.toNat < 2 ^ 31
func made(org, literals []byte, seqs []seq) bool { return true }

// previous says that d is an encoder that setPrev has left as the one of the block before, or a new one: the next block can have it for its own table.
//
//lean:def standing t d ∧ d.preDefined = false ∧ d.count.data.size = 256 ∧ d.actualTableLog.toNat ≤ 9
func previous(t int, d fseEncoder) bool { return true }

// numbered says that only the codes of the sequences can be new.
//
//lean:def new.data.size = old.data.size ∧ ∀ k : Nat, k < old.data.size → new.data[k]! = { old.data[k]! with llCode := (new.data[k]!).llCode, mlCode := (new.data[k]!).mlCode, ofCode := (new.data[k]!).ofCode }
func numbered(old, new []seq) bool { return true }

// blocked says that new is old and a block for each decoder that has the tables that d or dict and the first three encoders have for it, and that e and the last three then have the tables of that decoder.
//
//lean:def ∃ blk, (new.data.toList.map (·.toNat)) = (old.data.toList.map (·.toNat)) ++ blk ∧ Zstd.Written.Encoded last ⟨(pk% d).held, dict.map fun s => (pk% s).held, (fun | .ll => if ll0.useRLE = true ∨ ll0.symbolLen = 0 then none else some (.fse ll0.actualTableLog.toNat ((ll0.norm.data.toList.map (·.toInt)).take ll0.symbolLen.toNat)) | .off => if of0.useRLE = true ∨ of0.symbolLen = 0 then none else some (.fse of0.actualTableLog.toNat ((of0.norm.data.toList.map (·.toInt)).take of0.symbolLen.toNat)) | .ml => if ml0.useRLE = true ∨ ml0.symbolLen = 0 then none else some (.fse ml0.actualTableLog.toNat ((ml0.norm.data.toList.map (·.toInt)).take ml0.symbolLen.toNat)))⟩ ⟨(pk% e).held, if used then none else dict.map fun s => (pk% s).held, (fun | .ll => if ll1.useRLE = true ∨ ll1.symbolLen = 0 then none else some (.fse ll1.actualTableLog.toNat ((ll1.norm.data.toList.map (·.toInt)).take ll1.symbolLen.toNat)) | .off => if of1.useRLE = true ∨ of1.symbolLen = 0 then none else some (.fse of1.actualTableLog.toNat ((of1.norm.data.toList.map (·.toInt)).take of1.symbolLen.toNat)) | .ml => if ml1.useRLE = true ∨ ml1.symbolLen = 0 then none else some (.fse ml1.actualTableLog.toNat ((ml1.norm.data.toList.map (·.toInt)).take ml1.symbolLen.toNat)))⟩ popped blk (seqs.data.toList.map fun s => ⟨s.litLen.toNat, s.matchLen.toNat + 3, s.offset.toNat⟩) (literals.data.toList.map (·.toNat)) (org.data.toList.map (·.toNat))
func blocked(last bool, d huff0Scratch, dict *huff0Scratch, e huff0Scratch, used, popped bool, ll0, of0, ml0, ll1, of1, ml1 fseEncoder, org, literals []byte, seqs []seq, old, new []byte) bool {
	return true
}

// What follows stands in for code of the package: a cut in annotate.py puts it there. It must do what that code does.

// grow is slices.Grow, and then the slice up to its capacity, which is the least that Go guarantees.
//
//lean:requires 0 <= n && len(b)+n < 1<<62
//lean:ensures len(result) == len(b)+n && start(b, result)
func grow(b []byte, n int) []byte {
	r := make([]byte, len(b)+n)
	copy(r, b)
	return r
}

// head is norm[:n].
//
//lean:requires len(norm) == 256 && n <= 256
//lean:ensures len(result) == int(n) && begins(norm, result)
func head(norm [256]int16, n uint16) []int16 { return slices.Clone(norm[:n]) }

// headCount is count[:n].
//
//lean:requires len(count) == 256 && n <= 256
//lean:ensures len(result) == int(n) && tells(count, n, result)
func headCount(count [256]uint32, n uint16) []uint32 { return slices.Clone(count[:n]) }

// full is out up to its capacity. What is behind its length can be anything.
//
//lean:requires len(out) < 1<<45
//lean:ensures len(out) <= len(result) && len(result) < 1<<45 && start(out, result)
func full(out []byte) []byte { return slices.Clone(out) }

// own is what the two names of one encoder mean: with these modes, zstd's used is cur itself.
//
//lean:requires cur != nil && used != nil
//lean:ensures cur != nil && used != nil && equal(*old(used), *used) && (mode == compModeRLE || mode == compModeFSE ==> equal(*cur, *used)) && (mode != compModeRLE && mode != compModeFSE ==> equal(*cur, *old(cur)))
func own(mode seqCompMode, cur, used *fseEncoder) {
	if mode == compModeRLE || mode == compModeFSE {
		put(cur, used)
	}
}

// apart is d, with its tables in new memory.
//
//lean:requires d != nil
//lean:ensures d != nil && result != nil && equal(*d, *result)
func apart(d *fseEncoder) *fseEncoder {
	return &fseEncoder{symbolLen: d.symbolLen, actualTableLog: d.actualTableLog, ct: cTable{tableSymbol: slices.Clone(d.ct.tableSymbol), stateTable: slices.Clone(d.ct.stateTable), symbolTT: slices.Clone(d.ct.symbolTT)}, maxCount: d.maxCount, zeroBits: d.zeroBits, clearCount: d.clearCount, useRLE: d.useRLE, preDefined: d.preDefined, reUsed: d.reUsed, rleVal: d.rleVal, maxBits: d.maxBits, count: d.count, norm: d.norm}
}

// put is *dst = *src, with the tables in new memory.
//
//lean:requires dst != nil && src != nil
//lean:ensures dst != nil && src != nil && equal(*old(src), *src) && equal(*dst, *src)
func put(dst, src *fseEncoder) {
	dst.symbolLen = src.symbolLen
	dst.actualTableLog = src.actualTableLog
	dst.ct.tableSymbol = slices.Clone(src.ct.tableSymbol)
	dst.ct.stateTable = slices.Clone(src.ct.stateTable)
	dst.ct.symbolTT = slices.Clone(src.ct.symbolTT)
	dst.maxCount = src.maxCount
	dst.zeroBits = src.zeroBits
	dst.clearCount = src.clearCount
	dst.useRLE = src.useRLE
	dst.preDefined = src.preDefined
	dst.reUsed = src.reUsed
	dst.rleVal = src.rleVal
	dst.maxBits = src.maxBits
	dst.count = src.count
	dst.norm = src.norm
}

// near says that a sequence can have each of these offsets.
//
//lean:def ∀ k : Nat, k < 3 → (r.data[k]!).toNat + 3 < 2 ^ 31
func near(r [3]uint32) bool { return true }

// parsed says that the sequences and the literals make org for some decoder with the repeated offsets p.
//
//lean:def ∃ window hist r, Zstd.Written.Makes window hist ⟨(p.data[0]!).toNat, (p.data[1]!).toNat, (p.data[2]!).toNat⟩ (seqs.data.toList.map fun s => ⟨s.litLen.toNat, s.matchLen.toNat + 3, s.offset.toNat⟩) (literals.data.toList.map (·.toNat)) (org.data.toList.map (·.toNat)) r
func parsed(p [3]uint32, org, literals []byte, seqs []seq) bool { return true }

// able says that huff0 may get d in a call.
//
//lean:def (pk% d).Ready
func able(d huff0Scratch) bool { return true }

// estLits stands for the estimate of the literals section of a part. It can be any number, so its body is not used.
//
//lean:trusted
func estLits(lits []byte, raw bool) int { return 0 }

// estSeqs stands for the estimate of the sequences section of a part. It can be any number, so its body is not used.
//
//lean:trusted
//lean:requires len(seqs) > 0
func estSeqs(seqs []seq) int { return 0 }

// splits says that new is old and one block or more that make org, whatever repeated offsets the match finder had. If the block is split, it says so only of reps.
//
//lean:def ∃ out, (new.data.toList.map (·.toNat)) = (old.data.toList.map (·.toNat)) ++ out ∧ ∀ window start p, (split = true → p = ⟨(reps.data[0]!).toNat, (reps.data[1]!).toNat, (reps.data[2]!).toNat⟩) → Zstd.Written.Splits window start last ⟨(pk% d).held, dict.map fun s => (pk% s).held, (fun | .ll => if ll0.useRLE = true ∨ ll0.symbolLen = 0 then none else some (.fse ll0.actualTableLog.toNat ((ll0.norm.data.toList.map (·.toInt)).take ll0.symbolLen.toNat)) | .off => if of0.useRLE = true ∨ of0.symbolLen = 0 then none else some (.fse of0.actualTableLog.toNat ((of0.norm.data.toList.map (·.toInt)).take of0.symbolLen.toNat)) | .ml => if ml0.useRLE = true ∨ ml0.symbolLen = 0 then none else some (.fse ml0.actualTableLog.toNat ((ml0.norm.data.toList.map (·.toInt)).take ml0.symbolLen.toNat)))⟩ ⟨(pk% e).held, if used then none else dict.map fun s => (pk% s).held, (fun | .ll => if ll1.useRLE = true ∨ ll1.symbolLen = 0 then none else some (.fse ll1.actualTableLog.toNat ((ll1.norm.data.toList.map (·.toInt)).take ll1.symbolLen.toNat)) | .off => if of1.useRLE = true ∨ of1.symbolLen = 0 then none else some (.fse of1.actualTableLog.toNat ((of1.norm.data.toList.map (·.toInt)).take of1.symbolLen.toNat)) | .ml => if ml1.useRLE = true ∨ ml1.symbolLen = 0 then none else some (.fse ml1.actualTableLog.toNat ((ml1.norm.data.toList.map (·.toInt)).take ml1.symbolLen.toNat)))⟩ p (seqs.data.toList.map fun s => ⟨s.litLen.toNat, s.matchLen.toNat + 3, s.offset.toNat⟩) (literals.data.toList.map (·.toNat)) (org.data.toList.map (·.toNat)) out
func splits(last, split bool, d huff0Scratch, dict *huff0Scratch, e huff0Scratch, used bool, ll0, of0, ml0, ll1, of1, ml1 fseEncoder, reps [3]uint32, org, literals []byte, seqs []seq, old, new []byte) bool {
	return true
}

// unused is b.dictLitEnc: nil if there is none, or if a block has used it. It is a copy, with its tables in new memory.
//
//lean:ensures (d == nil || used ==> result == nil) && (d != nil && !used ==> result != nil && huffEqual(*old(d), *result)) && (old(d) != nil ==> d != nil && huffEqual(*old(d), *d))
func unused(d *huff0Scratch, used bool) *huff0Scratch {
	if d == nil || used {
		return nil
	}
	return &huff0Scratch{count: d.count, Out: slices.Clone(d.Out), OutTable: slices.Clone(d.OutTable), OutData: slices.Clone(d.OutData), srcLen: d.srcLen, TableLog: d.TableLog, Reuse: d.Reuse, WantLogLess: d.WantLogLess, OptimalDepth: d.OptimalDepth, ReuseMargin: d.ReuseMargin, symbolLen: d.symbolLen, maxCount: d.maxCount, clearCount: d.clearCount, actualTableLog: d.actualTableLog, prevTableLog: d.prevTableLog, prevTable: slices.Clone(d.prevTable), cTable: slices.Clone(d.cTable), oldTable: slices.Clone(d.oldTable), oldTableLog: d.oldTableLog, canRestore: d.canRestore}
}

// wide says that w is a window that an encoder can have.
//
//lean:def ∃ k : Nat, 10 ≤ k ∧ k ≤ 29 ∧ w.toInt = 2 ^ k
func wide(w int32) bool { return true }

// loaded says that the encoder can take the tables of d.
//
//lean:def (∀ s, d.litEnc = some s → huffReady s) ∧ (∀ e, d.llEnc = some e → e.norm.data.size = 256 ∧ good 0 e) ∧ (∀ e, d.ofEnc = some e → e.norm.data.size = 256 ∧ good 1 e) ∧ (∀ e, d.mlEnc = some e → e.norm.data.size = 256 ∧ good 2 e) ∧ d.offsets.data.size = 3 ∧ ∀ k : Nat, k < 3 → 0 ≤ (d.offsets.data[k]!).toInt
func loaded(d dict) bool { return true }

// sameDict says that d and e are the same.
//
//lean:def e = d
func sameDict(d, e *dict) bool { return true }

// found is what the match finder promises: whatever decoder has read the blocks so far, the sequences and the literals make org for it.
//
//lean:def ∃ p, (split = true → p = ⟨(reps.data[0]!).toNat, (reps.data[1]!).toNat, (reps.data[2]!).toNat⟩) ∧ Zstd.Written.Found (d.map fun d => (⟨d.litEnc.map fun s => (pk% s).held, (fun | .ll => d.llEnc.bind fun e => (if e.useRLE = true ∨ e.symbolLen = 0 then none else some (.fse e.actualTableLog.toNat ((e.norm.data.toList.map (·.toInt)).take e.symbolLen.toNat))) | .off => d.ofEnc.bind fun e => (if e.useRLE = true ∨ e.symbolLen = 0 then none else some (.fse e.actualTableLog.toNat ((e.norm.data.toList.map (·.toInt)).take e.symbolLen.toNat))) | .ml => d.mlEnc.bind fun e => (if e.useRLE = true ∨ e.symbolLen = 0 then none else some (.fse e.actualTableLog.toNat ((e.norm.data.toList.map (·.toInt)).take e.symbolLen.toNat)))), ⟨(d.offsets.data[0]!).toInt.toNat, (d.offsets.data[1]!).toInt.toNat, (d.offsets.data[2]!).toInt.toNat⟩, (d.content.data.toList.map (·.toNat))⟩ : Zstd.Written.FromDict)) window.toInt.toNat (blocks.data.toList.map (·.toNat)) p (seqs.data.toList.map fun s => ⟨s.litLen.toNat, s.matchLen.toNat + 3, s.offset.toNat⟩) (literals.data.toList.map (·.toNat)) (org.data.toList.map (·.toNat))
func found(d *dict, window int, blocks, org, literals []byte, seqs []seq, reps [3]uint32, split bool) bool {
	return true
}

// written says that new is old and a file for src. Only with padding can there be a skippable frame.
//
//lean:def ∃ file, (new.data.toList.map (·.toNat)) = (old.data.toList.map (·.toNat)) ++ file ∧ Zstd.Written.File Zstd.Written.sum64 (o.pad.toInt = 0) (Zstd.Written.asked o.windowSize.toInt.toNat ((d.map fun d => d.id.toNat).getD 0) o.crc (match o.single with | none => decide (1024 < src.data.size ∧ (src.data.size : Int) ≤ o.windowSize.toInt) | some b => b) src.data.size) (d.map fun d => (⟨d.litEnc.map fun s => (pk% s).held, (fun | .ll => d.llEnc.bind fun e => (if e.useRLE = true ∨ e.symbolLen = 0 then none else some (.fse e.actualTableLog.toNat ((e.norm.data.toList.map (·.toInt)).take e.symbolLen.toNat))) | .off => d.ofEnc.bind fun e => (if e.useRLE = true ∨ e.symbolLen = 0 then none else some (.fse e.actualTableLog.toNat ((e.norm.data.toList.map (·.toInt)).take e.symbolLen.toNat))) | .ml => d.mlEnc.bind fun e => (if e.useRLE = true ∨ e.symbolLen = 0 then none else some (.fse e.actualTableLog.toNat ((e.norm.data.toList.map (·.toInt)).take e.symbolLen.toNat)))), ⟨(d.offsets.data[0]!).toInt.toNat, (d.offsets.data[1]!).toInt.toNat, (d.offsets.data[2]!).toInt.toNat⟩, (d.content.data.toList.map (·.toNat))⟩ : Zstd.Written.FromDict)) (src.data.toList.map (·.toNat)) file
func written(o encoderOptions, d *dict, src, old, new []byte) bool { return true }

// nothing says that new is old and a frame of no bytes, which any decoder can read.
//
//lean:def ∃ file, (new.data.toList.map (·.toNat)) = (old.data.toList.map (·.toNat)) ++ file ∧ ∀ d, Zstd.Written.File Zstd.Written.sum64 True ⟨0, some 0, 0, false⟩ d [] file
func nothing(old, new []byte) bool { return true }

// summed says that crc is the checksum of data.
//
//lean:def crc.data.size = 8 ∧ [(crc.data[7]!).toNat, (crc.data[6]!).toNat, (crc.data[5]!).toNat, (crc.data[4]!).toNat] = Zstd.Written.le 4 (Zstd.Written.sum64 (data.data.toList.map (·.toNat)))
func summed(data []byte, crc [8]byte) bool { return true }

// finder stands for a match finder. any is what it keeps.
type finder struct {
	maxMatchOff int32
	any         int
}

// parse stands for Reset, Encode and EncodeNoHist of the match finders.
//
//lean:trusted
//lean:requires f != nil && b != nil && len(org) <= 1<<17
//lean:ensures f != nil && b != nil && f.maxMatchOff == old(f).maxMatchOff && b.last == old(b).last && 0 <= b.dictMargin && b.dictMargin < 1<<16
//lean:ensures found(d, window, blocks, org, literals, sequences, startReps, postSplit) && len(startReps) == 3 && (postSplit ==> near(startReps))
func (f *finder) parse(b *blockEnc, d *dict, window int, blocks, org []byte) (literals []byte, sequences []seq, startReps [3]uint32, postSplit bool) {
	// zstd's match finders set all of these.
	f.any++
	b.highRatio, b.ultra, b.dictMargin = false, false, 0
	return slices.Clone(org), nil, startReps, false
}

// hashed stands for xxhash: some number for all bytes that were written.
//
//lean:trusted
//lean:ensures summed(data, crc)
func hashed(data []byte) (crc [8]byte) { return crc }

// random stands for crypto/rand.
//
//lean:trusted
//lean:requires 0 <= n
//lean:ensures len(result) == n
func random(n int) (result []byte) { return make([]byte, n) }

// stale stands for old memory with n elements.
//
//lean:trusted
//lean:requires 0 <= n
//lean:ensures len(result) == n
func stale(n int) (result []symbolTransform) { return make([]symbolTransform, n) }

// decoded has the fields of zstd's fseDecoder that loadDict and newDictSeqEncoder use.
type decoded struct {
	norm           [256]int16
	symbolLen      uint16
	actualTableLog uint8
}

// dictionary says that b is a dictionary, and that d is right about each decoder that loads it.
//
//lean:def (∃ a, Zstd.Written.Dictionary d.id.toNat (b.data.toList.map (·.toNat)) a) ∧ ∀ a, Zstd.Written.Dictionary d.id.toNat (b.data.toList.map (·.toNat)) a → Zstd.Written.Starts (some (⟨d.litEnc.map fun s => (pk% s).held, (fun | .ll => d.llEnc.bind fun e => (if e.useRLE = true ∨ e.symbolLen = 0 then none else some (.fse e.actualTableLog.toNat ((e.norm.data.toList.map (·.toInt)).take e.symbolLen.toNat))) | .off => d.ofEnc.bind fun e => (if e.useRLE = true ∨ e.symbolLen = 0 then none else some (.fse e.actualTableLog.toNat ((e.norm.data.toList.map (·.toInt)).take e.symbolLen.toNat))) | .ml => d.mlEnc.bind fun e => (if e.useRLE = true ∨ e.symbolLen = 0 then none else some (.fse e.actualTableLog.toNat ((e.norm.data.toList.map (·.toInt)).take e.symbolLen.toNat)))), ⟨(d.offsets.data[0]!).toInt.toNat, (d.offsets.data[1]!).toInt.toNat, (d.offsets.data[2]!).toInt.toNat⟩, (d.content.data.toList.map (·.toNat))⟩ : Zstd.Written.FromDict)) a
func dictionary(b []byte, d dict) bool { return true }
