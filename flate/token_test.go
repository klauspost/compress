package flate

import (
	"bytes"
	"compress/gzip"
	"crypto/sha256"
	"encoding/hex"
	"io"
	"os"
	"slices"
	"testing"
)

type testFatal interface {
	Fatal(args ...any)
}

// loadTestTokens will load test tokens.
// First block from enwik9, varint encoded.
func loadTestTokens(t testFatal) *tokens {
	b, err := os.ReadFile("testdata/tokens.bin")
	if err != nil {
		t.Fatal(err)
	}
	var tokens tokens
	err = tokens.FromVarInt(b)
	if err != nil {
		t.Fatal(err)
	}
	return &tokens
}

func Test_tokens_EstimatedBits(t *testing.T) {
	tok := loadTestTokens(t)
	// The estimated size, update if method changes.
	const expect = 221057
	n := tok.EstimatedBits()
	var buf bytes.Buffer
	wr := newHuffmanBitWriter(&buf)
	wr.writeBlockDynamic(tok, true, nil, true)
	if wr.err != nil {
		t.Fatal(wr.err)
	}
	wr.flush()
	t.Log("got:", n, "actual:", buf.Len()*8, "(header not part of estimate)")
	if n != expect {
		t.Error("want:", expect, "bits, got:", n)
	}
}

func Benchmark_tokens_EstimatedBits(b *testing.B) {
	tok := loadTestTokens(b)
	b.ResetTimer()
	// One "byte", one token iteration.
	b.SetBytes(1)
	for i := 0; i < b.N; i++ {
		_ = tok.EstimatedBits()
	}
}

// TestCompressArchDependent is a regression test for
// https://github.com/klauspost/pgzip/issues/72: compressing this particular
// input at level 3 used to produce a different (though still valid) byte
// stream on arm64 than on amd64, because EstimatedBits() summed
// FMA-contractable multiply-adds into its running total. A
// tiny per-architecture rounding difference in that sum was occasionally
// enough to flip the table-reuse decision, changing everything encoded
// after that point.
//
// The input is stored gzipped, with stdlib compress/gzip reading it so that a
// break in this package cannot quietly change what is being compressed.
func TestCompressArchDependent(t *testing.T) {
	f, err := os.Open("testdata/issue72-arch-dependent.bin.gz")
	if err != nil {
		t.Fatal(err)
	}
	defer f.Close()
	zr, err := gzip.NewReader(f)
	if err != nil {
		t.Fatal(err)
	}
	in, err := io.ReadAll(zr)
	if err != nil {
		t.Fatal(err)
	}
	const wantSHA256 = "49f7c250792dbefbbae57be18455a6c61ef71d9c6fe885b579e58add5b7a723b"

	var buf bytes.Buffer
	w, err := NewWriter(&buf, 3)
	if err != nil {
		t.Fatal(err)
	}
	if _, err := w.Write(in); err != nil {
		t.Fatal(err)
	}
	if err := w.Close(); err != nil {
		t.Fatal(err)
	}

	got := sha256.Sum256(buf.Bytes())
	if gotSHA256 := hex.EncodeToString(got[:]); gotSHA256 != wantSHA256 {
		t.Fatalf("compressed sha256 = %s, want %s (compressed output is architecture-dependent)", gotSHA256, wantSHA256)
	}
}

func TestEmitLiteral(t *testing.T) {
	tests := []struct {
		name   string
		startN uint16
		litLen int
	}{
		{"empty-at-0", 0, 0},
		{"empty-at-100", 100, 0},
		{"small", 7, 257},
		{"max-store-from-0", 0, maxStoreBlockSize},
		{"max-store-from-offset", 1000, maxStoreBlockSize - 1000},
	}

	var got, want tokens
	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			got.Reset()
			want.Reset()
			clear(got.tokens[:tc.startN])
			clear(want.tokens[:tc.startN])
			got.n, want.n = tc.startN, tc.startN
			const sentinel = token(0xdeadbeef)
			if tc.startN > 0 {
				got.tokens[tc.startN-1], want.tokens[tc.startN-1] = token(0xaa), token(0xaa)
			}
			got.tokens[int(tc.startN)+tc.litLen] = sentinel

			lit := make([]byte, tc.litLen)
			for i := range lit {
				lit[i] = byte(i*31 + 7)
			}
			emitLiteral(&got, lit)
			for _, v := range lit {
				want.tokens[want.n] = token(v)
				want.litHist[v]++
				want.n++
			}
			if got.n != want.n || got.litHist != want.litHist || !slices.Equal(got.Slice(), want.Slice()) {
				t.Fatalf("emitLiteral mismatch: n=%d want %d", got.n, want.n)
			}
			if got.tokens[got.n] != sentinel {
				t.Fatalf("sentinel overwritten at %d: got 0x%x", got.n, got.tokens[got.n])
			}
		})
	}
}

func TestAddMatchEquivalence(t *testing.T) {
	var a, b tokens
	for _, off := range []uint32{0, 1, 255, 256, 32767} {
		for l := int32(baseMatchLength); l <= maxMatchLength; l++ {
			a.Reset()
			b.Reset()
			a.AddMatch(uint32(l-baseMatchLength), off)
			b.AddMatchLong(l, off)
			if !slices.Equal(a.Slice(), b.Slice()) || a.extraHist != b.extraHist || a.offHist != b.offHist {
				t.Fatalf("AddMatch vs AddMatchLong mismatch at len=%d off=%d", l, off)
			}
		}
	}

	// Append after a non-zero prefix so both AddMatch and AddMatchLong must
	// preserve prior tokens and advance from t.n rather than 0.
	a.Reset()
	b.Reset()
	a.AddLiteral('x')
	b.AddLiteral('x')
	prefix := a.tokens[0]
	seq := []struct {
		length int32
		off    uint32
	}{
		{baseMatchLength, 0},
		{17, 255},
		{maxMatchLength, 32767},
	}
	for _, tc := range seq {
		a.AddMatch(uint32(tc.length-baseMatchLength), tc.off)
		b.AddMatchLong(tc.length, tc.off)
	}
	wantN := uint16(1 + len(seq))
	if a.n != wantN || b.n != wantN || a.tokens[0] != prefix || b.tokens[0] != prefix ||
		!slices.Equal(a.Slice(), b.Slice()) || a.extraHist != b.extraHist || a.offHist != b.offHist {
		t.Fatalf("non-zero start mismatch: a.n=%d b.n=%d want %d", a.n, b.n, wantN)
	}
	b.AddMatchLong(262, 100)
	if b.n != wantN+2 || !slices.Equal(b.Slice()[:wantN], a.Slice()) {
		t.Fatalf("AddMatchLong non-zero append mismatch: b.n=%d want %d", b.n, wantN+2)
	}

	for _, tc := range []struct {
		length   int32
		off      uint32
		wantLens []int32
	}{
		{258, 0, []int32{258}},
		{259, 1, []int32{255, 4}},
		{260, 255, []int32{255, 5}},
		{261, 256, []int32{255, 6}},
		{262, 32767, []int32{258, 4}},
		{517, 512, []int32{258, 255, 4}},
		{520, 4096, []int32{258, 258, 4}},
	} {
		a.Reset()
		a.AddMatchLong(tc.length, tc.off)
		toks := a.Slice()
		if len(toks) != len(tc.wantLens) {
			t.Fatalf("len=%d: got %d tokens, want %d", tc.length, len(toks), len(tc.wantLens))
		}
		for i, tok := range toks {
			if gotLen, gotOff := int32(tok.length())+baseMatchLength, tok.offset()&matchOffsetOnlyMask; gotLen != tc.wantLens[i] || gotOff != tc.off {
				t.Fatalf("len=%d tok[%d]: got (%d,%d), want (%d,%d)", tc.length, i, gotLen, gotOff, tc.wantLens[i], tc.off)
			}
		}
	}

	checkLong := func(l int32) {
		off := uint32(l) & (maxMatchOffset - 1)
		a.Reset()
		a.AddMatchLong(l, off)
		var sum int32
		for _, tok := range a.Slice() {
			tl := int32(tok.length()) + baseMatchLength
			if tl < baseMatchLength || tl > maxMatchLength || tok.offset()&matchOffsetOnlyMask != off {
				t.Fatalf("len=%d: invalid token len=%d off=%d", l, tl, tok.offset()&matchOffsetOnlyMask)
			}
			sum += tl
		}
		if sum != l {
			t.Fatalf("len=%d: sum=%d", l, sum)
		}
	}
	for l := int32(maxMatchLength + 1); l <= 780; l++ {
		checkLong(l)
	}
	checkLong(maxStoreBlockSize)
}

func TestOffsetCode(t *testing.T) {
	// RFC 1951 section 3.2.5 distance code table for 0-based offset (distance - 1).
	var rfcWant [maxMatchOffset]uint32
	base := uint32(0)
	for code := range uint32(offsetCodeCount) {
		extra := uint32(0)
		if code >= 4 {
			extra = (code - 2) / 2
		}
		span := uint32(1) << extra
		for i := range span {
			rfcWant[base+i] = code
		}
		base += span
	}

	for off := range uint32(maxMatchOffset) {
		if got := offsetCode(off); got != rfcWant[off] {
			t.Fatalf("offsetCode(%d) = %d, want %d", off, got, rfcWant[off])
		}
	}
}
