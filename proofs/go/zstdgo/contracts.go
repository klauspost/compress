// Package zstdgo is zstd's readNCount and buildDtable, with the contract of the assembly that they call.
//
//lean:import Bridge.Spec
package zstdgo

// asmOk is what the assembly asks for: Vars.Ok of the assembly proofs.
//
//lean:def (⟨d.dt.data.toList.map (·.toNat), d.symbolLen.toNat, d.actualTableLog.toNat, d.maxBits.toNat, d.stateTable.data.toList.map (·.toNat), d.norm.data.toList.map (·.toInt), d.preDefined.toNat⟩ : Zstd.Fse.Vars).Ok (ext.data.toList.map (·.toNat))
func asmOk(d fseDecoder, ext symbolExt) bool { return true }

// asmBuilt is what the assembly promises: Vars.Built, with the result 0.
//
//lean:def (⟨d.dt.data.toList.map (·.toNat), d.symbolLen.toNat, d.actualTableLog.toNat, d.maxBits.toNat, d.stateTable.data.toList.map (·.toNat), d.norm.data.toList.map (·.toInt), d.preDefined.toNat⟩ : Zstd.Fse.Vars).Built (⟨e.dt.data.toList.map (·.toNat), e.symbolLen.toNat, e.actualTableLog.toNat, e.maxBits.toNat, e.stateTable.data.toList.map (·.toNat), e.norm.data.toList.map (·.toInt), e.preDefined.toNat⟩ : Zstd.Fse.Vars) (ext.data.toList.map (·.toNat)) (ext.data.toList.map (·.toNat)) 0
func asmBuilt(d, e fseDecoder, ext symbolExt) bool { return true }

// table says that the table is the one of RFC 8878, 4.1.1, for the probabilities in d.
//
//lean:def ∀ u, u < 2 ^ d.actualTableLog.toNat → (d.dt.data.toList.map (·.toNat)).getD u 0 = Zstd.Fse.cellWord ((ext.data.toList.map (·.toNat)).getD (Zstd.Fse.cell d.actualTableLog.toNat (⟨d.dt.data.toList.map (·.toNat), d.symbolLen.toNat, d.actualTableLog.toNat, d.maxBits.toNat, d.stateTable.data.toList.map (·.toNat), d.norm.data.toList.map (·.toInt), d.preDefined.toNat⟩ : Zstd.Fse.Vars).probs u).sym 0) (Zstd.Fse.cell d.actualTableLog.toNat (⟨d.dt.data.toList.map (·.toNat), d.symbolLen.toNat, d.actualTableLog.toNat, d.maxBits.toNat, d.stateTable.data.toList.map (·.toNat), d.norm.data.toList.map (·.toInt), d.preDefined.toNat⟩ : Zstd.Fse.Vars).probs u)
func table(d fseDecoder, ext symbolExt) bool { return true }

// full says that ext has an entry for each symbol. Go2lean takes len of a pointer to an array as a constant.
//
//lean:def ext.data.size = 53
func full(ext symbolExt) bool { return true }

// fillDtable stands for zstd's, which calls buildDtable_asm.
//
//lean:trusted Zstd.AMD64.buildDtable_go and Zstd.ARM64.buildDtable_go prove it of the assembly
//lean:requires s != nil && ext != nil && asmOk(*s, *ext)
//lean:ensures s != nil && result == nil && asmBuilt(*old(s), *s, *ext)
func (s *fseDecoder) fillDtable(ext *symbolExt) error {
	s.dt[0] = ext[0]
	s.stateTable[0] = 0
	return nil
}

// readAndBuild is the end of zstd's readNCount: it reads the description, and builds the table.
//
//lean:requires s != nil && len(s.norm) == 256 && len(s.dt) == 512 && ext != nil && full(*ext)
//lean:requires b != nil && 0 <= b.off && b.off <= len(b.b) && len(b.b) < 1<<62
//lean:requires t <= 2
//lean:ensures result == nil ==> table(*s, *ext)
func (s *fseDecoder) readAndBuild(b *byteReader, t tableIndex, ext *symbolExt) error {
	if err := s.readNCount(b, t); err != nil {
		return err
	}
	return s.buildDtable(ext)
}

// valid is what buildDtable_asm needs: Zstd.Fse.Valid in the assembly proofs.
//
//lean:def 5 ≤ log.toNat ∧ log.toNat ≤ 9 ∧ n.toNat ≤ 256 ∧ norm.data.size = 256 ∧ (∀ p ∈ norm.data.toList.take n.toNat, -1 ≤ p.toInt) ∧ ((norm.data.toList.take n.toNat).map fun p => if p.toInt = -1 then 1 else p.toInt.toNat).sum = 2 ^ log.toNat
func valid(norm [maxSymbolValue + 1]int16, n uint16, log uint8) bool { return true }

// filled says that the first n probabilities add up to total.
//
//lean:def norm.data.size = 256 ∧ n.toNat ≤ 256 ∧ (∀ p ∈ norm.data.toList.take n.toNat, -1 ≤ p.toInt) ∧ (((norm.data.toList.take n.toNat).map fun p => if p.toInt = -1 then 1 else p.toInt.toNat).sum : Int) = total.toInt
func filled(norm [maxSymbolValue + 1]int16, n uint16, total int32) bool { return true }

// width says that threshold is a power of two, and nbBits its number of bits.
//
//lean:def 1 ≤ nbBits.toNat ∧ nbBits.toNat ≤ 10 ∧ threshold.toInt = 2 ^ (nbBits.toNat - 1)
func width(threshold int32, nbBits uint) bool { return threshold == 1<<(nbBits-1) }

// threes says that the loop has taken k pairs of ones from bitStream.
//
//lean:def ∃ k, n.toNat = n0.toNat + 3 * k ∧ count.toNat = count0.toNat + 2 * k ∧ bits.toNat * 4 ^ k + (4 ^ k - 1) = bits0.toNat
func threes(n0, n uint16, count0, count uint, bits0, bits uint32) bool { return true }

// run says that the loop over pairs of ones has added what it took from bits to n and count.
// Before it, n was at most 255, count at most 7 or the reader near its end, and the low 16 bits not all ones.
//
//lean:def ∃ (n0 : UInt16) (count0 : UInt64) (bits0 : UInt32), threes n0 n count0 count bits0 bits ∧ ¬ (bits0 &&& 65535 = 65535) ∧ charnum.toNat ≤ n0.toNat ∧ n0.toNat ≤ 255 ∧ (count0.toNat ≤ 7 ∨ (buf.data.size : Int) - off.toInt ≤ 5) ∧ count0.toNat ≤ 7 + 48 * charnum.toNat + 16 * n0.toNat
func run(charnum, n uint16, count uint, bits uint32, buf []byte, off int) bool { return true }

// moved is to == from+n. A contract cannot compare an int with a uint.
//
//lean:def to_.toInt = from_.toInt + n.toNat
func moved(from_, to_ int, n uint) bool { return to_ == from_+int(n) }
