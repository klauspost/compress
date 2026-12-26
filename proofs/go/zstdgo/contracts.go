// Package zstdgo is zstd's readNCount and buildDtable, with the contract of the assembly that they call.
//
//lean:import Bridge.Spec
//lean:import Bridge.StartSpec
//lean:import Bridge.InputFacts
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

// most says that maxBits is the number of extra bits of the last symbol.
//
//lean:def 0 < d.symbolLen.toNat → d.maxBits.toNat = (ext.data.toList.map (·.toNat)).getD (d.symbolLen.toNat - 1) 0 / 256 % 256
func most(d fseDecoder, ext symbolExt) bool { return true }

// rows says that ext has the meaning of each code of the table t.
//
//lean:def Zstd.Dec.Rows (Zstd.Dec.part t.toNat) (ext.data.toList.map (·.toNat))
func rows(t tableIndex, ext symbolExt) bool { return true }

// good says that d is a table that the decoders can use: the one of RFC 8878 for its probabilities, with the meaning of each code.
//
//lean:def Zstd.Dec.Made (Zstd.Dec.part t.toNat) (d.dt.data.toList.map (·.toNat)) d.actualTableLog.toNat ((d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat) ∧ Zstd.Dec.Usable (Zstd.Dec.part t.toNat) (d.dt.data.toList.map (·.toNat)) d.actualTableLog.toNat d.maxBits.toNat
func good(t tableIndex, d fseDecoder) bool { return true }

// kept says that e has the probabilities of d.
//
//lean:def e.symbolLen = d.symbolLen ∧ e.actualTableLog = d.actualTableLog ∧ e.norm.data.toList.map (·.toInt) = d.norm.data.toList.map (·.toInt)
func kept(d, e fseDecoder) bool { return true }

// known says that the first n symbols are codes of the table t.
//
//lean:def n.toNat ≤ Zstd.Dec.codes (Zstd.Dec.part t.toNat)
func known(t tableIndex, n uint16) bool { return true }

// allowed says that the format allows a table t with this log: RFC 8878, 3.1.1.3.2.1, has at most 8 for offsets, and 9 for the others.
//
//lean:def log.toNat ≤ if Zstd.Dec.part t.toNat = .off then 8 else 9
func allowed(t tableIndex, log uint8) bool { return true }

// full says that ext has an entry for each symbol. Go2lean takes len of a pointer to an array as a constant.
//
//lean:def ext.data.size = 53
func full(ext symbolExt) bool { return true }

// fillDtable stands for zstd's, which calls buildDtable_asm. Bridge/Trusted.lean proves the contract.
//
//lean:trusted
//lean:requires s != nil && ext != nil && len(s.dt) == 512 && len(s.norm) == 256 && full(*ext) && asmOk(*s, *ext)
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
//lean:requires t <= 2 && rows(t, *ext)
//lean:ensures result == nil ==> s != nil && good(t, *s)
//lean:ensures result == nil ==> b != nil && 0 <= b.off && b.off <= len(b.b) && same(old(b).b, b.b)
//lean:ensures result == nil ==> read(old(b).b, old(b.off), *s, b.off)
//lean:ensures result != nil ==> refused(t, old(b).b, old(b.off))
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
// Before it, n was at most 2000, count at most 7 or the reader near its end, and the low 16 bits not all ones.
//
//lean:def ∃ (n0 : UInt16) (count0 : UInt64) (bits0 : UInt32), threes n0 n count0 count bits0 bits ∧ ¬ (bits0 &&& 65535 = 65535) ∧ charnum.toNat ≤ n0.toNat ∧ n0.toNat ≤ 2000 ∧ (count0.toNat ≤ 7 ∨ (buf.data.size : Int) - off.toInt ≤ 5) ∧ count0.toNat ≤ 7 + 48 * charnum.toNat + 16 * n0.toNat
func run(charnum, n uint16, count uint, bits uint32, buf []byte, off int) bool { return true }

// moved is to == from+n. A contract cannot compare an int with a uint.
//
//lean:def to_.toInt = from_.toInt + n.toNat
func moved(from_, to_ int, n uint) bool { return to_ == from_+int(n) }

// same says that a and b are the same bytes.
//
//lean:def a = b
func same(a, b []byte) bool { return true }

// word says that x is the 4 bytes from off on.
//
//lean:def x.toNat = Zstd.Huff.stream (buf.data.toList.map (·.toNat)) / 2 ^ (8 * off.toInt.toNat) % 2 ^ 32
func word(buf []byte, off int, x uint32) bool { return true }

// window says that bits is what those 4 bytes have from bit count on, if at least a byte follows.
//
//lean:def 8 * off.toInt.toNat + count.toNat + 8 ≤ 8 * buf.data.size → bits.toNat = Zstd.Huff.stream (buf.data.toList.map (·.toNat)) / 2 ^ (8 * off.toInt.toNat) % 2 ^ 32 / 2 ^ count.toNat
func window(buf []byte, off int, count uint, bits uint32) bool { return true }

// follows says that the input from off0 on begins with a table exactly if that begins with the first charnum probabilities of s and then zeros up to n,
// and its rest is what the input has from bit count of the byte off on.
//
//lean:def Zstd.Input.Follows (Zstd.Huff.stream (buf.data.toList.map (·.toNat))) (8 * buf.data.size - 8) s.actualTableLog.toNat (8 * off0.toInt.toNat + 4) ((s.norm.data.toList.map (·.toInt)).take charnum.toNat ++ List.replicate (n.toNat - charnum.toNat) 0) remaining.toInt.toNat (8 * off.toInt.toNat + count.toNat) previous0 ∧ Zstd.Huff.stream (buf.data.toList.map (·.toNat)) / 2 ^ (8 * off0.toInt.toNat) % 16 = s.actualTableLog.toNat - 5 ∧ total.toInt + remaining.toInt = 2 ^ s.actualTableLog.toNat + 1 ∧ (previous0 = true → 1 < remaining.toInt) ∧ 8 * off0.toInt.toNat + 4 ≤ 8 * off.toInt.toNat + count.toNat
func follows(buf []byte, off0 int, s fseDecoder, charnum, n uint16, total, remaining int32, previous0 bool, off int, count uint) bool {
	return true
}

// read says that the bytes from off0 to off are a table with the probabilities of s, and that there is no other. That is sure if a byte follows it.
//
//lean:def Zstd.Input.Read ((buf.data.toList.map (·.toNat)).drop off0.toInt.toNat) s.actualTableLog.toNat ((s.norm.data.toList.map (·.toInt)).take s.symbolLen.toNat) (off.toInt.toNat - off0.toInt.toNat)
func read(buf []byte, off0 int, s fseDecoder, off int) bool { return true }

// refused says that no table that zstd supports is there, with a byte behind it: a table log of at most 9, or 8 for offsets, and no codes above the ones that zstd knows.
//
//lean:def Zstd.Input.No ((buf.data.toList.map (·.toNat)).drop off0.toInt.toNat) (if Zstd.Dec.part t.toNat = .off then 8 else 9) (Zstd.Dec.codes (Zstd.Dec.part t.toNat))
func refused(t tableIndex, buf []byte, off0 int) bool { return true }

// packed says that r has the four parts.
//
//lean:def r.toNat = n.toNat + 256 * a.toNat + 65536 * s.toNat + 4294967296 * b.toNat
func packed(r decSymbol, n, a uint8, s uint16, b uint32) bool { return true }

// meant says that r is the word of symbol c, without a next state.
//
//lean:def r.toNat = 256 * (t.data[c.toNat]!).addBits.toNat + 4294967296 * (t.data[c.toNat]!).baseLine.toNat
func meant(t []baseOffset, c uint8, r decSymbol) bool { return true }

// only says that r is the only state of d.
//
//lean:def d.actualTableLog = 0 ∧ d.dt.data.size = 512 ∧ d.dt.data[0]! = r ∧ d.maxBits.toNat = r.toNat / 256 % 256
func only(d fseDecoder, r decSymbol) bool { return true }

// next says that base is what the numbers of the first n codes, from b on, leave.
//
//lean:def base.toNat = b.toNat + ((bits.data.toList.take n.toInt.toNat).map fun x => 2 ^ x.toNat).sum
func next(b uint32, bits []uint8, n int, base uint32) bool { return true }

// in31 says that the numbers of all codes fit in 31 bits.
//
//lean:def b.toNat + (bits.data.toList.map fun x => 2 ^ x.toNat).sum ≤ 2 ^ 31 ∧ ∀ x ∈ bits.data.toList, x.toNat ≤ 30
func in31(b uint32, bits []uint8) bool { return true }

// based says that the first n rows begin where the one before ends.
//
//lean:def ∀ j : Nat, j < n.toInt.toNat → (dst.data[j]!).addBits = bits.data[j]! ∧ (dst.data[j]!).baseLine.toNat = b.toNat + ((bits.data.toList.take j).map fun x => 2 ^ x.toNat).sum
func based(b uint32, bits []uint8, dst []baseOffset, n int) bool { return true }

// each says it of all rows.
//
//lean:def based b bits dst bits.len
func each(b uint32, bits []uint8, dst []baseOffset) bool { return true }

// plain says that the first n rows have no extra bits.
//
//lean:def ∀ j : Nat, j < n.toInt.toNat → (t.data[j]!).addBits = 0 ∧ (t.data[j]!).baseLine.toNat = j + from_.toNat
func plain(t []baseOffset, n int, from_ uint32) bool { return true }

// means says that t has the meaning of each code of the table i.
//
//lean:def t.data.size = Zstd.Dec.codes (Zstd.Dec.part i.toNat) ∧ ∀ c r, Zstd.Dec.row (Zstd.Dec.part i.toNat) c = some r → Zstd.Dec.cell (Zstd.Dec.part i.toNat) (256 * (t.data[c]!).addBits.toNat + 4294967296 * (t.data[c]!).baseLine.toNat) = ⟨0, 0, r.2, r.1⟩
func means(i tableIndex, t []baseOffset) bool { return true }

// upto says that ext has the meaning of the first n codes.
//
//lean:def ∀ c r, c < n.toInt.toNat → Zstd.Dec.row (Zstd.Dec.part i.toNat) c = some r → Zstd.Dec.cell (Zstd.Dec.part i.toNat) ((ext.data.toList.map (·.toNat)).getD c 0) = ⟨0, 0, r.2, r.1⟩
func upto(i tableIndex, ext symbolExt, n int) bool { return true }

// standard says that d has the probabilities that RFC 8878 gives for the predefined table i.
//
//lean:def d.actualTableLog.toNat = (Zstd.Dec.default' (Zstd.Dec.part i.toNat)).1 ∧ (d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat = (Zstd.Dec.default' (Zstd.Dec.part i.toNat)).2
func standard(i tableIndex, d fseDecoder) bool { return true }

// single says that d has one state, for the code v of the table i, as RLE_Mode has it.
//
//lean:def d.actualTableLog.toNat = 0 ∧ (∃ r, Zstd.Dec.row (Zstd.Dec.part i.toNat) v.toNat = some r ∧ Zstd.Dec.cell (Zstd.Dec.part i.toNat) ((d.dt.data.toList.map (·.toNat)).getD 0 0) = ⟨0, 0, r.2, r.1⟩) ∧ Zstd.Dec.Usable (Zstd.Dec.part i.toNat) (d.dt.data.toList.map (·.toNat)) d.actualTableLog.toNat d.maxBits.toNat
func single(i tableIndex, v uint8, d fseDecoder) bool { return true }

// meanings is how initPredefined makes symbolExtX[i], from symbolTableX[i].
//
//lean:requires i <= 2
//lean:ensures means(i, result0) && full(result1) && rows(i, result1)
func meanings(i tableIndex) ([]baseOffset, symbolExt) {
	var t []baseOffset
	switch i {
	case tableLiteralLengths:
		t = literalLengthRows()
	case tableOffsets:
		t = offsetRows()
	default:
		t = matchLengthRows()
	}
	return t, extRows(i, t)
}

// rle is what prepareSequences does for RLE_Mode, with symbolTableX[i] for t.
//
//lean:requires i <= 2 && means(i, t) && s != nil && len(s.dt) == 512
//lean:ensures result == nil ==> s != nil && single(i, v, *s)
func (s *fseDecoder) rle(i tableIndex, v uint8, t []baseOffset) error {
	symb, err := decSymbolValue(v, t)
	if err != nil {
		return err
	}
	s.setRLE(symb)
	return nil
}
