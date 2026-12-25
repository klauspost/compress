// Package encgo is the loop of zstd's encode that writes the sequences, with the contract of the assembly that it calls, and buildCTable, which makes its tables.
//
//lean:import Bridge.EncFacts
//lean:import Bridge.CodeFacts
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

// grow is slices.Grow, and then the slice up to its capacity, which is the least that Go guarantees.
//
//lean:requires 0 <= n && len(b)+n < 1<<62
//lean:ensures len(result) == len(b)+n && start(b, result)
func grow(b []byte, n int) []byte {
	r := make([]byte, len(b)+n)
	copy(r, b)
	return r
}

// left is what gets smaller in the loop: a round without room for a sequence makes room for all of them.
//
//lean:def 2 * (seq.toInt + 1) + if buf.data.size < w.pos.toInt + 28 then 1 else 0
func left(seq int, buf []byte, w bitState) int { return 0 }

// start says that b begins with a.
//
//lean:def b.data.toList.take a.data.size = a.data.toList
func start(a, b []byte) bool { return true }

// encodeSeqsChunk stands for zstd's, which calls the assembly. Bridge/Trusted.lean proves the contract.
//
//lean:trusted
//lean:requires 0 <= stop+1 && stop < seqIdx && seqIdx < len(seqs) && len(seqs) < 1<<40
//lean:requires 0 <= w.pos && w.pos+12*(seqIdx-stop)+16 <= len(buf) && len(buf) < 1<<46 && w.nb <= 37 && few(w)
//lean:requires len(ofTT) == 256 && len(mlTT) == 256 && len(llTT) == 256 && len(ofTab) <= 512 && len(mlTab) <= 512 && len(llTab) <= 512
//lean:requires fits(seqs, stop, seqIdx, ofTT, mlTT, llTT, ofTab, mlTab, llTab, ofState, mlState, llState)
//lean:ensures len(buf) == len(old(buf)) && 0 <= w2.pos
//lean:ensures wrote(seqs, stop, seqIdx, ofTT, mlTT, llTT, ofTab, mlTab, llTab, ofState, mlState, llState, old(buf), w, ofState2, mlState2, llState2, buf, w2)
func encodeSeqsChunk(seqs []seq, seqIdx, stop int, buf []byte, w bitState, ofTT, mlTT, llTT []symbolTransform, ofTab, mlTab, llTab []uint16, ofState, mlState, llState uint16) (w2 bitState, ofState2, mlState2, llState2 uint16) {
	buf[0] = 0
	return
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

// sums says that cumul has the first cell of each symbol up to number i.
//
//lean:def cumul.data.size = 256 ∧ ∀ j, j ≤ i.toInt.toNat → (cumul.data[j]!).toInt = Zstd.Fse.first ((d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat) j
func sums(d fseEncoder, cumul [256]int16, i int) bool { return true }

// lows says that those of the first i symbols that have a probability below 1 are in the table.
//
//lean:def Zstd.Fse.Lows d.actualTableLog.toNat ((d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat) i.toInt.toNat (d.ct.tableSymbol.data.toList.map (·.toNat)) high.toNat
func lows(d fseEncoder, i int, high uint32) bool { return true }

// going says that the symbols before number i are in the table, and r of the cells of symbol i. The next place is position.
//
//lean:def ∃ q, Zstd.Fse.Going d.actualTableLog.toNat ((d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat) ((Zstd.Fse.othersTo ((d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat) i.toInt.toNat).length + r.toInt.toNat) q (d.ct.tableSymbol.data.toList.map (·.toNat)) high.toNat position.toNat
func going(d fseEncoder, i int, r int16, high, position uint32) bool { return true }

// gone is going with one more cell of symbol i.
//
//lean:def ∃ q, Zstd.Fse.Going d.actualTableLog.toNat ((d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat) ((Zstd.Fse.othersTo ((d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat) i.toInt.toNat).length + r.toInt.toNat + 1) q (d.ct.tableSymbol.data.toList.map (·.toNat)) high.toNat position.toNat
func gone(d fseEncoder, i int, r int16, high, position uint32) bool { return true }

// free says that the place is free, or that all cells are done and it is 0.
//
//lean:def Zstd.Fse.Free ((d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat) ((Zstd.Fse.othersTo ((d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat) i.toInt.toNat).length + r.toInt.toNat) position.toNat
func free(d fseEncoder, i int, r int16, position uint32) bool { return true }

// rest is how many places are left until the first one comes again.
//
//lean:def Zstd.Fse.rest (2 ^ d.actualTableLog.toNat) position.toNat
func rest(d fseEncoder, position uint32) int { return 0 }

// spread says that the table has the symbol of each cell.
//
//lean:def ∀ u, u < 2 ^ d.actualTableLog.toNat → (d.ct.tableSymbol.data.toList.map (·.toNat)).getD u 0 = Zstd.Fse.symbol (2 ^ d.actualTableLog.toNat) ((d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat) u
func spread(d fseEncoder) bool { return true }

// placed says that the first u cells are in the state table, sorted by symbol.
//
//lean:def cumul.data.size = 256 ∧ Zstd.Enc.Placed d.actualTableLog.toNat ((d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat) u.toInt.toNat (cumul.data.toList.map (·.toInt)) (d.ct.stateTable.data.toList.map (·.toNat))
func placed(d fseEncoder, cumul [256]int16, u int) bool { return true }

// filed says it of all cells.
//
//lean:def ∀ w, w < 2 ^ d.actualTableLog.toNat → (d.ct.stateTable.data.toList.map (·.toNat)).getD (Zstd.Fse.first ((d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat) (Zstd.Fse.symbol (2 ^ d.actualTableLog.toNat) ((d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat) w) + Zstd.Fse.before d.actualTableLog.toNat ((d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat) w (Zstd.Fse.symbol (2 ^ d.actualTableLog.toNat) ((d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat) w)) 0 = 2 ^ d.actualTableLog.toNat + w
func filed(d fseEncoder) bool { return true }

// entries says that the first i symbols have their entries in symbolTT.
//
//lean:def total.toInt = Zstd.Fse.first ((d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat) i.toInt.toNat ∧ Zstd.Enc.Entries d.actualTableLog.toNat ((d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat) i.toInt.toNat (d.ct.symbolTT.data.toList.map (·.deltaNbBits.toNat)) (d.ct.symbolTT.data.toList.map (·.deltaFindState.toInt))
func entries(d fseEncoder, i int, total int16) bool { return true }

// head is norm[:n].
//
//lean:requires len(norm) == 256 && n <= 256
//lean:ensures len(result) == int(n) && begins(norm, result)
func head(norm [256]int16, n uint16) []int16 { return slices.Clone(norm[:n]) }

// begins says that norm begins with r.
//
//lean:def ∀ k : Nat, k < r.data.size → r.data[k]! = norm.data[k]!
func begins(norm [256]int16, r []int16) bool { return true }

// logOf says that n is the number of the highest bit of v.
//
//lean:def n.toNat = Nat.log2 v.toNat
func logOf(v, n uint32) bool { return true }

// steps says that r is how far the next place is, in a table with t cells.
//
//lean:def r.toNat = Zstd.Fse.step t.toNat
func steps(t, r uint32) bool { return true }
