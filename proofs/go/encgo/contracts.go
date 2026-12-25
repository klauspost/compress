// Package encgo is the loop of zstd's encode that writes the sequences, with the contract of the assembly that it calls.
//
//lean:import Bridge.EncFacts
package encgo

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

// encodeSeqsChunk stands for zstd's, which calls the assembly.
//
//lean:trusted
//lean:requires 0 <= stop+1 && stop < seqIdx && seqIdx < len(seqs) && len(seqs) < 1<<40
//lean:requires 0 <= w.pos && w.pos+12*(seqIdx-stop)+16 <= len(buf) && len(buf) < 1<<61 && w.nb <= 37 && few(w)
//lean:requires len(ofTT) == 256 && len(mlTT) == 256 && len(llTT) == 256
//lean:requires fits(seqs, stop, seqIdx, ofTT, mlTT, llTT, ofTab, mlTab, llTab, ofState, mlState, llState)
//lean:ensures len(buf) == len(old(buf)) && 0 <= w2.pos
//lean:ensures wrote(seqs, stop, seqIdx, ofTT, mlTT, llTT, ofTab, mlTab, llTab, ofState, mlState, llState, old(buf), w, ofState2, mlState2, llState2, buf, w2)
func encodeSeqsChunk(seqs []seq, seqIdx, stop int, buf []byte, w bitState, ofTT, mlTT, llTT []symbolTransform, ofTab, mlTab, llTab []uint16, ofState, mlState, llState uint16) (w2 bitState, ofState2, mlState2, llState2 uint16) {
	buf[0] = 0
	return
}
