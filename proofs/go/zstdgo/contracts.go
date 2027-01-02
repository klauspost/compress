// Package zstdgo is zstd's readNCount and buildDtable, with the contract of the assembly that they call.
//
//lean:import TCB.Start
//lean:import TCB.Input
package zstdgo

// rows says that ext has the meaning of each code of the table t.
//
//lean:def Zstd.Dec.Rows (Zstd.Dec.part t.toNat) (ext.data.toList.map (·.toNat))
func rows(t tableIndex, ext symbolExt) bool { return true }

// good says that d is a table that the decoders can use: the one of RFC 8878 for its probabilities, with the meaning of each code.
//
//lean:def Zstd.Dec.Made (Zstd.Dec.part t.toNat) (d.dt.data.toList.map (·.toNat)) d.actualTableLog.toNat ((d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat) ∧ Zstd.Dec.Usable (Zstd.Dec.part t.toNat) (d.dt.data.toList.map (·.toNat)) d.actualTableLog.toNat d.maxBits.toNat
func good(t tableIndex, d fseDecoder) bool { return true }

// full says that ext has an entry for each symbol. Go2lean takes len of a pointer to an array as a constant.
//
//lean:def ext.data.size = 53
func full(ext symbolExt) bool { return true }

// equal says that d and e are the same.
//
//lean:def d = e
func equal(d, e symbolExt) bool { return true }

// readAndBuild is the end of zstd's readNCount: it reads the description, and builds the table.
//
//lean:requires s != nil && len(s.norm) == 256 && len(s.dt) == 512 && ext != nil && full(*ext)
//lean:requires b != nil && 0 <= b.off && b.off <= len(b.b) && len(b.b) < 1<<62
//lean:requires t <= 2 && rows(t, *ext)
//lean:ensures result == nil ==> s != nil && good(t, *s)
//lean:ensures result == nil ==> b != nil && 0 <= b.off && b.off <= len(b.b) && same(old(b).b, b.b)
//lean:ensures result == nil ==> read(old(b).b, old(b.off), *s, b.off)
//lean:ensures result != nil ==> refused(t, old(b).b, old(b.off))
//lean:ensures equal(*old(ext), *ext)
func (s *fseDecoder) readAndBuild(b *byteReader, t tableIndex, ext *symbolExt) error {
	if err := s.readNCount(b, t); err != nil {
		return err
	}
	return s.buildDtable(ext)
}

// same says that a and b are the same bytes.
//
//lean:def a = b
func same(a, b []byte) bool { return true }

// read says that the bytes from off0 to off are a table with the probabilities of s, and that there is no other. That is sure if a byte follows it.
//
//lean:def Zstd.Input.Read ((buf.data.toList.map (·.toNat)).drop off0.toInt.toNat) s.actualTableLog.toNat ((s.norm.data.toList.map (·.toInt)).take s.symbolLen.toNat) (off.toInt.toNat - off0.toInt.toNat)
func read(buf []byte, off0 int, s fseDecoder, off int) bool { return true }

// refused says that no table that zstd supports is there, with a byte behind it: a table log of at most 9, or 8 for offsets, and no codes above the ones that zstd knows.
//
//lean:def Zstd.Input.No ((buf.data.toList.map (·.toNat)).drop off0.toInt.toNat) (if Zstd.Dec.part t.toNat = .off then 8 else 9) (Zstd.Dec.codes (Zstd.Dec.part t.toNat))
func refused(t tableIndex, buf []byte, off0 int) bool { return true }

// means says that t has the meaning of each code of the table i.
//
//lean:def t.data.size = Zstd.Dec.codes (Zstd.Dec.part i.toNat) ∧ ∀ c r, Zstd.Dec.row (Zstd.Dec.part i.toNat) c = some r → Zstd.Dec.cell (Zstd.Dec.part i.toNat) (256 * (t.data[c]!).addBits.toNat + 4294967296 * (t.data[c]!).baseLine.toNat) = ⟨0, 0, r.2, r.1⟩
func means(i tableIndex, t []baseOffset) bool { return true }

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
