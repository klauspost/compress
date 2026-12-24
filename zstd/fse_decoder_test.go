package zstd

import (
	"bytes"
	"testing"
)

// TestReadNCountLongZeroRun checks that a zero run longer than any table
// is rejected however long it gets: n0 is a uint16, and a run of about
// 65,000 symbols must not wrap it back below maxSymbolValue.
func TestReadNCountLongZeroRun(t *testing.T) {
	for _, ff := range []int{5459, 5461, 5463, 10000} {
		// Table log 5, a first count of 0, then a zero run of ff 0xFF bytes.
		b := []byte{0x10, 0xFE}
		b = append(b, bytes.Repeat([]byte{0xFF}, ff)...)
		b = append(b, 0x00, 0x02)
		b = append(b, make([]byte, 16)...)
		var s fseDecoder
		if err := s.readNCount(&byteReader{b: b}, tableLiteralLengths); err == nil {
			t.Errorf("%d bytes of 0xFF: zero run accepted (symbolLen %d)", ff, s.symbolLen)
		}
	}
}

// A table description can start with fewer than 4 bytes left in a block.
// libzstd reads it from a zero-padded copy, which must not need the padding.
func TestReadNCountShort(t *testing.T) {
	for _, in := range [][]byte{
		{0x70, 0x3e, 0x4d}, // From the ultra frame: a match length table, then its bitstream.
		{0xa0, 0x01, 0x00}, // Cut short, only the padding check rejects it.
	} {
		var s fseDecoder
		br := byteReader{b: in}
		if err := s.readNCount(&br, tableMatchLengths); err != nil {
			t.Fatalf("% x: %v", in, err)
		}
		if err := s.readNCount(&byteReader{b: in[:br.off-1]}, tableMatchLengths); err == nil {
			t.Errorf("% x: description of %d bytes read from %d", in, br.off, br.off-1)
		}
	}
}

// readNCount only accepts counts that add up to the size of the table. If it
// ever let through a table without any, its cells must not become states.
func TestBuildDtableNoCounts(t *testing.T) {
	initPredefined()
	for i := range symbolExtX {
		s := fseDecoder{actualTableLog: 5, symbolLen: 2}
		if err := s.buildDtable(&symbolExtX[i]); err == nil {
			t.Errorf("table %d: no counts accepted, first cell %#x", i, uint64(s.dt[0]))
		}
	}
}
