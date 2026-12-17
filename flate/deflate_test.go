// Copyright 2009 The Go Authors. All rights reserved.
// Copyright (c) 2015 Klaus Post
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package flate

import (
	"bytes"
	"crypto/sha256"
	"fmt"
	"io"
	"math"
	"math/rand"
	"os"
	"reflect"
	"strings"
	"sync"
	"testing"
)

type deflateTest struct {
	in    []byte
	level int
	out   []byte
}

type deflateInflateTest struct {
	in []byte
}

type reverseBitsTest struct {
	in       uint16
	bitCount uint8
	out      uint16
}

var deflateTests = []*deflateTest{
	0: {[]byte{}, 0, []byte{0x3, 0x0}},
	1: {[]byte{0x11}, BestCompression, []byte{0x12, 0x4, 0xc, 0x0}},
	2: {[]byte{0x11}, BestCompression, []byte{0x12, 0x4, 0xc, 0x0}},
	3: {[]byte{0x11}, BestCompression, []byte{0x12, 0x4, 0xc, 0x0}},

	4: {[]byte{0x11}, 0, []byte{0x0, 0x1, 0x0, 0xfe, 0xff, 0x11, 0x3, 0x0}},
	5: {[]byte{0x11, 0x12}, 0, []byte{0x0, 0x2, 0x0, 0xfd, 0xff, 0x11, 0x12, 0x3, 0x0}},
	6: {[]byte{0x11, 0x11, 0x11, 0x11, 0x11, 0x11, 0x11, 0x11}, 0,
		[]byte{0x0, 0x8, 0x0, 0xf7, 0xff, 0x11, 0x11, 0x11, 0x11, 0x11, 0x11, 0x11, 0x11, 0x3, 0x0},
	},
	7:  {[]byte{}, 1, []byte{0x3, 0x0}},
	8:  {[]byte{0x11}, BestCompression, []byte{0x12, 0x4, 0xc, 0x0}},
	9:  {[]byte{0x11, 0x12}, BestCompression, []byte{0x12, 0x14, 0x2, 0xc, 0x0}},
	10: {[]byte{0x11, 0x11, 0x11, 0x11, 0x11, 0x11, 0x11, 0x11, 0x11}, BestCompression, []byte{0x12, 0x84, 0x1, 0xc0, 0x0}},
	11: {[]byte{}, 9, []byte{0x3, 0x0}},
	12: {[]byte{0x11}, 9, []byte{0x12, 0x4, 0xc, 0x0}},
	13: {[]byte{0x11, 0x12}, 9, []byte{0x12, 0x14, 0x2, 0xc, 0x0}},
	14: {[]byte{0x11, 0x11, 0x11, 0x11, 0x11, 0x11, 0x11, 0x11, 0x11}, 9, []byte{0x12, 0x84, 0x1, 0xc0, 0x0}},
}

var deflateInflateTests = []*deflateInflateTest{
	{[]byte{}},
	{[]byte{0x11}},
	{[]byte{0x11, 0x12}},
	{[]byte{0x11, 0x11, 0x11, 0x11, 0x11, 0x11, 0x11, 0x11}},
	{[]byte{0x11, 0x10, 0x13, 0x41, 0x21, 0x21, 0x41, 0x13, 0x87, 0x78, 0x13}},
	{largeDataChunk()},
}

var reverseBitsTests = []*reverseBitsTest{
	{1, 1, 1},
	{1, 2, 2},
	{1, 3, 4},
	{1, 4, 8},
	{1, 5, 16},
	{17, 5, 17},
	{257, 9, 257},
	{29, 5, 23},
}

func largeDataChunk() []byte {
	result := make([]byte, 100000)
	for i := range result {
		result[i] = byte(i * i & 0xFF)
	}
	return result
}

func TestBulkHash4(t *testing.T) {
	for _, x := range deflateTests {
		y := x.out
		if len(y) >= minMatchLength {
			y = append(y, y...)
			for j := 4; j < len(y); j++ {
				y := y[:j]
				dst := make([]uint32, len(y)-minMatchLength+1)
				for i := range dst {
					dst[i] = uint32(i + 100)
				}
				bulkHash4(y, dst)
				for i, val := range dst {
					got := val
					expect := hash4(y[i:])
					if got != expect && got == uint32(i)+100 {
						t.Errorf("Len:%d Index:%d, expected 0x%08x but not modified", len(y), i, expect)
					} else if got != expect {
						t.Errorf("Len:%d Index:%d, got 0x%08x expected:0x%08x", len(y), i, got, expect)
					} else {
						//t.Logf("Len:%d Index:%d OK (0x%08x)", len(y), i, got)
					}
				}
			}
		}
	}

	src := make([]byte, 1000)
	for i := range src {
		src[i] = byte(i*37 + 13)
	}
	for _, n := range []int{0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15, 16, 17, 1000} {
		t.Run(fmt.Sprintf("len=%d", n), func(t *testing.T) {
			in := src[:n:n]
			const sentinel = uint32(0xdeadbeef)
			wantLen := max(n-minMatchLength+1, 0)
			dst := make([]uint32, wantLen+4)
			for i := range dst {
				dst[i] = sentinel
			}
			bulkHash4(in, dst)
			for i := range wantLen {
				if want := hash4(in[i:]); dst[i] != want {
					t.Fatalf("index %d: got 0x%08x, want 0x%08x", i, dst[i], want)
				}
			}
			for i := wantLen; i < len(dst); i++ {
				if dst[i] != sentinel {
					t.Fatalf("tail index %d modified: got 0x%08x", i, dst[i])
				}
			}
		})
	}
}

func TestMatchLen(t *testing.T) {
	baseA, baseB := make([]byte, 300), make([]byte, 300)
	for i := range baseA {
		baseA[i] = byte(i*131 + 17)
		baseB[i] = baseA[i]
	}
	if matchLen(nil, nil) != 0 || matchLen(nil, baseB) != 0 {
		t.Fatal("matchLen on nil slice != 0")
	}
	check := func(a, b []byte) {
		t.Helper()
		// Keep matching bytes past len(a) in both backing arrays so an
		// unsafe over-read returns > len(a); also check len(b) == len(a).
		if got := matchLen(a, b); got != len(a) {
			t.Fatalf("matchLen full len=%d: got %d, want %d", len(a), got, len(a))
		}
		if got := matchLen(a, b[:len(a)]); got != len(a) {
			t.Fatalf("matchLen equal-len=%d: got %d, want %d", len(a), got, len(a))
		}
		for pos := range len(a) {
			for _, mask := range []byte{0x01, 0x80} {
				b[pos] ^= mask
				got := matchLen(a, b)
				b[pos] ^= mask
				if got != pos {
					t.Fatalf("matchLen len=%d pos=%d mask=0x%02x: got %d", len(a), pos, mask, got)
				}
			}
		}
	}
	for l := range 34 {
		check(baseA[:l], baseB[:l+1])
	}
	for _, tc := range [][3]int{{3, 5, 31}, {7, 1, 260}} {
		a := baseA[tc[0] : tc[0]+tc[2]]
		b := make([]byte, tc[1]+tc[2]+8)
		copy(b[tc[1]:], baseA[tc[0]:])
		check(a, b[tc[1]:])
	}
}

func TestDeflate(t *testing.T) {
	for i, h := range deflateTests {
		var buf bytes.Buffer
		w, err := NewWriter(&buf, h.level)
		if err != nil {
			t.Errorf("NewWriter: %v", err)
			continue
		}
		w.Write(h.in)
		w.Close()
		if !bytes.Equal(buf.Bytes(), h.out) {
			t.Errorf("%d: Deflate(%d, %x) got \n%#v, want \n%#v", i, h.level, h.in, buf.Bytes(), h.out)
		}
	}
}

// A sparseReader returns a stream consisting of 0s followed by 1<<16 1s.
// This tests missing hash references in a very large input.
type sparseReader struct {
	l   int64
	cur int64
}

func (r *sparseReader) Read(b []byte) (n int, err error) {
	if r.cur >= r.l {
		return 0, io.EOF
	}
	n = len(b)
	cur := r.cur + int64(n)
	if cur > r.l {
		n -= int(cur - r.l)
		cur = r.l
	}
	for i := range b[0:n] {
		if r.cur+int64(i) >= r.l-1<<16 {
			b[i] = 1
		} else {
			b[i] = 0
		}
	}
	r.cur = cur
	return
}

func TestVeryLongSparseChunk(t *testing.T) {
	if testing.Short() {
		t.Skip("skipping sparse chunk during short test")
	}
	var buf bytes.Buffer
	w, err := NewWriter(&buf, 1)
	if err != nil {
		t.Errorf("NewWriter: %v", err)
		return
	}
	if _, err = io.Copy(w, &sparseReader{l: 23e8}); err != nil {
		t.Errorf("Compress failed: %v", err)
		return
	}
	t.Log("Length:", buf.Len())
}

func TestOneMByte(t *testing.T) {
	var input [1024 * 1024]byte

	var compressedOutput bytes.Buffer
	for level := HuffmanOnly; level <= UltraCompression; level++ {
		compressedOutput.Reset()
		compressor, err := NewWriter(&compressedOutput, level)
		if err != nil {
			t.Fatalf("create: %s", err)
		}
		// Use single write...
		if _, err := compressor.Write(input[:]); err != nil {
			t.Fatalf("compress: %s", err)
		}

		if err := compressor.Close(); err != nil {
			t.Fatalf("close: %s", err)
		}

		var decompressedOutput bytes.Buffer

		decompresser := NewReader(&compressedOutput)
		t.Log("level:", level, "compressed:", compressedOutput.Len())
		// A window of zeros is about 1 KiB at every matching level (around 130 KiB
		// with Huffman only); a regression in match selection would show up here.
		if level >= BestSpeed && compressedOutput.Len() > 4096 {
			t.Errorf("level %d: compressed %d bytes, expected a few KiB at most", level, compressedOutput.Len())
		}
		if _, err := io.Copy(&decompressedOutput, decompresser); err != nil {
			t.Fatalf("decompress: %s", err)
		}

		if !bytes.Equal(input[:], decompressedOutput.Bytes()) {
			t.Fatal("input and output do not match")
		}
	}
}

type syncBuffer struct {
	buf    bytes.Buffer
	mu     sync.RWMutex
	closed bool
	ready  chan bool
}

func newSyncBuffer() *syncBuffer {
	return &syncBuffer{ready: make(chan bool, 1)}
}

func (b *syncBuffer) Read(p []byte) (n int, err error) {
	for {
		b.mu.RLock()
		n, err = b.buf.Read(p)
		b.mu.RUnlock()
		if n > 0 || b.closed {
			return
		}
		<-b.ready
	}
}

func (b *syncBuffer) signal() {
	select {
	case b.ready <- true:
	default:
	}
}

func (b *syncBuffer) Write(p []byte) (n int, err error) {
	n, err = b.buf.Write(p)
	b.signal()
	return
}

func (b *syncBuffer) WriteMode() {
	b.mu.Lock()
}

func (b *syncBuffer) ReadMode() {
	b.mu.Unlock()
	b.signal()
}

func (b *syncBuffer) Close() error {
	b.closed = true
	b.signal()
	return nil
}

func testSync(t *testing.T, level int, input []byte, name string) {
	if len(input) == 0 {
		return
	}

	t.Logf("--testSync %d, %d, %s", level, len(input), name)
	buf := newSyncBuffer()
	buf1 := new(bytes.Buffer)
	buf.WriteMode()
	w, err := NewWriter(io.MultiWriter(buf, buf1), level)
	if err != nil {
		t.Errorf("NewWriter: %v", err)
		return
	}
	r := NewReader(buf)

	// Write half the input and read back.
	for i := range 2 {
		var lo, hi int
		if i == 0 {
			lo, hi = 0, (len(input)+1)/2
		} else {
			lo, hi = (len(input)+1)/2, len(input)
		}
		t.Logf("#%d: write %d-%d", i, lo, hi)
		if _, err := w.Write(input[lo:hi]); err != nil {
			t.Errorf("testSync: write: %v", err)
			return
		}
		if i == 0 {
			if err := w.Flush(); err != nil {
				t.Errorf("testSync: flush: %v", err)
				return
			}
		} else {
			if err := w.Close(); err != nil {
				t.Errorf("testSync: close: %v", err)
			}
		}
		buf.ReadMode()
		out := make([]byte, hi-lo+1)
		m, err := io.ReadAtLeast(r, out, hi-lo)
		t.Logf("#%d: read %d", i, m)
		if m != hi-lo || err != nil {
			t.Errorf("testSync/%d (%d, %d, %s): read %d: %d, %v (%d left)", i, level, len(input), name, hi-lo, m, err, buf.buf.Len())
			return
		}
		if !bytes.Equal(input[lo:hi], out[:hi-lo]) {
			t.Errorf("testSync/%d: read wrong bytes: %x vs %x", i, input[lo:hi], out[:hi-lo])
			return
		}
		// This test originally checked that after reading
		// the first half of the input, there was nothing left
		// in the read buffer (buf.buf.Len() != 0) but that is
		// not necessarily the case: the write Flush may emit
		// some extra framing bits that are not necessary
		// to process to obtain the first half of the uncompressed
		// data.  The test ran correctly most of the time, because
		// the background goroutine had usually read even
		// those extra bits by now, but it's not a useful thing to
		// check.
		buf.WriteMode()
	}
	buf.ReadMode()
	out := make([]byte, 10)
	if n, err := r.Read(out); n > 0 || err != io.EOF {
		t.Errorf("testSync (%d, %d, %s): final Read: %d, %v (hex: %x)", level, len(input), name, n, err, out[0:n])
	}
	if buf.buf.Len() != 0 {
		t.Errorf("testSync (%d, %d, %s): extra data at end", level, len(input), name)
	}
	r.Close()

	// stream should work for ordinary reader too
	r = NewReader(buf1)
	out, err = io.ReadAll(r)
	if err != nil {
		t.Errorf("testSync: read: %s", err)
		return
	}
	r.Close()
	if !bytes.Equal(input, out) {
		t.Errorf("testSync: decompress(compress(data)) != data: level=%d input=%s", level, name)
	}
}

func testToFromWithLevelAndLimit(t *testing.T, level int, input []byte, name string, limit int) {
	var buffer bytes.Buffer
	w, err := NewWriter(&buffer, level)
	if err != nil {
		t.Errorf("NewWriter: %v", err)
		return
	}
	w.Write(input)
	w.Close()
	if limit > 0 {
		t.Logf("level: %d - Size:%.2f%%, %d b\n", level, float64(buffer.Len()*100)/float64(limit), buffer.Len())
	}
	if limit > 0 && buffer.Len() > limit {
		t.Errorf("level: %d, len(compress(data)) = %d > limit = %d", level, buffer.Len(), limit)
	}

	r := NewReader(&buffer)
	out, err := io.ReadAll(r)
	if err != nil {
		t.Errorf("read: %s", err)
		return
	}
	r.Close()
	if !bytes.Equal(input, out) {
		os.WriteFile("testdata/fails/"+t.Name()+".got", out, os.ModePerm)
		os.WriteFile("testdata/fails/"+t.Name()+".want", input, os.ModePerm)
		t.Errorf("decompress(compress(data)) != data: level=%d input=%s", level, name)
		return
	}
	testSync(t, level, input, name)
}

func testToFromWithLimit(t *testing.T, input []byte, name string, limit [12]int) {
	for i := range 11 {
		testToFromWithLevelAndLimit(t, i, input, name, limit[i])
	}
	testToFromWithLevelAndLimit(t, -2, input, name, limit[11])
}

func TestDeflateInflate(t *testing.T) {
	for i, h := range deflateInflateTests {
		testToFromWithLimit(t, h.in, fmt.Sprintf("#%d", i), [12]int{})
	}
}

func TestReverseBits(t *testing.T) {
	for _, h := range reverseBitsTests {
		if v := reverseBits(h.in, h.bitCount); v != h.out {
			t.Errorf("reverseBits(%v,%v) = %v, want %v",
				h.in, h.bitCount, v, h.out)
		}
	}
}

type deflateInflateStringTest struct {
	filename string
	label    string
	limit    [12]int // Number 12 is ConstantCompression
}

var deflateInflateStringTests = []deflateInflateStringTest{
	{
		"../testdata/e.txt",
		"2.718281828...",
		[...]int{100018, 67900, 50960, 51150, 50930, 50790, 50790, 50790, 50790, 50790, 43600, 43683 + 100},
	},
	{
		"../testdata/Mark.Twain-Tom.Sawyer.txt",
		"Mark.Twain-Tom.Sawyer",
		[...]int{387999, 185000, 182361, 179974, 174124, 168819, 162936, 160506, 160295, 160295, 147400, 233460 + 100},
	},
}

func TestDeflateInflateString(t *testing.T) {
	for _, test := range deflateInflateStringTests {
		gold, err := os.ReadFile(test.filename)
		if err != nil {
			t.Error(err)
		}
		// Remove returns that may be present on Windows
		neutral := strings.Map(func(r rune) rune {
			if r != '\r' {
				return r
			}
			return -1
		}, string(gold))

		testToFromWithLimit(t, []byte(neutral), test.label, test.limit)

		if testing.Short() {
			break
		}
	}
}

func TestReaderDict(t *testing.T) {
	const (
		dict = "hello world"
		text = "hello again world"
	)
	var b bytes.Buffer
	w, err := NewWriter(&b, 5)
	if err != nil {
		t.Fatalf("NewWriter: %v", err)
	}
	w.Write([]byte(dict))
	w.Flush()
	b.Reset()
	w.Write([]byte(text))
	w.Close()

	r := NewReaderDict(&b, []byte(dict))
	data, err := io.ReadAll(r)
	if err != nil {
		t.Fatal(err)
	}
	if string(data) != "hello again world" {
		t.Fatalf("read returned %q want %q", string(data), text)
	}
}

func TestWriterDict(t *testing.T) {
	const (
		dict = "hello world Lorem ipsum dolor sit amet, consectetur adipiscing elit, sed do eiusmod tempor incididunt ut labore et dolore magna aliqua."
		text = "hello world Lorem ipsum dolor sit amet"
	)
	// This test is sensitive to algorithm changes that skip
	// data in favour of speed. Higher levels are less prone to this
	// so we test level 4-9.
	for l := 4; l < 9; l++ {
		var b bytes.Buffer
		w, err := NewWriter(&b, l)
		if err != nil {
			t.Fatalf("level %d, NewWriter: %v", l, err)
		}
		w.Write([]byte(dict))
		w.Flush()
		b.Reset()
		w.Write([]byte(text))
		w.Close()

		var b1 bytes.Buffer
		w, _ = NewWriterDict(&b1, l, []byte(dict))
		w.Write([]byte(text))
		w.Close()

		if !bytes.Equal(b1.Bytes(), b.Bytes()) {
			t.Errorf("level %d, writer wrote\n%v\n want\n%v", l, b1.Bytes(), b.Bytes())
		}
	}
}

// TestUltraStreams round-trips level 10 streams at its edges: tiny and
// incompressible inputs, long runs, dictionaries over the window size,
// and positions rebased while matches reach back across the rebase.
func TestUltraStreams(t *testing.T) {
	rng := rand.New(rand.NewSource(1))
	random := make([]byte, 300<<10)
	rng.Read(random)
	// Text repeating every 20000 bytes, so matches reach back across rebases.
	text := make([]byte, 20000)
	for i := range text {
		text[i] = "abcdefghijklmnopqrstuvwxyz ,.\n"[rng.Intn(30)]
	}
	repeated := bytes.Repeat(text, 80)
	// Literals that Huffman codes well but that hardly match,
	// followed by data that only storing keeps at its size.
	skewed := make([]byte, 4096)
	for i := range skewed {
		skewed[i] = byte(rng.Intn(16))
	}
	mixed := append(skewed, random[:100000]...)
	for _, tc := range []struct {
		name        string
		in, dict    []byte
		bufferReset int32 // 0 keeps the default
	}{
		{name: "empty"},
		{name: "1", in: []byte{1}},
		{name: "3", in: []byte{1, 2, 1}},
		{name: "random", in: random},
		{name: "zeros", in: make([]byte, 1<<20)},
		{name: "skewed-random", in: mixed},
		{name: "dict-small", in: text, dict: text[:100]},
		{name: "dict-large", in: repeated[:100000], dict: random[:100000]},
		{name: "dict-matches", in: repeated[20000:60000], dict: repeated[:50000]},
		{name: "rebase", in: repeated, bufferReset: 1 << 20},
	} {
		t.Run(tc.name, func(t *testing.T) {
			var buf bytes.Buffer
			w, err := NewWriterDict(&buf, UltraCompression, tc.dict)
			if err != nil {
				t.Fatal(err)
			}
			if tc.bufferReset != 0 {
				w.d.ultra = newUltraEnc()
				w.d.ultra.bufferReset = tc.bufferReset
				w.Reset(&buf)
			}
			// The second round tests Reset after the first stream.
			for round := range 2 {
				buf.Reset()
				w.Reset(&buf)
				for j := 0; j < len(tc.in); j += 100 << 10 {
					w.Write(tc.in[j:min(j+100<<10, len(tc.in))])
				}
				if err := w.Close(); err != nil {
					t.Fatal(err)
				}
				got, err := io.ReadAll(NewReaderDict(bytes.NewReader(buf.Bytes()), tc.dict))
				if err != nil {
					t.Fatal(round, err)
				}
				if !bytes.Equal(got, tc.in) {
					t.Fatal(round, "output differs from input")
				}
			}
			if tc.bufferReset != 0 {
				// A rebase drops only entries outside the window,
				// so the output must not change.
				var want bytes.Buffer
				w, _ := NewWriterDict(&want, UltraCompression, tc.dict)
				w.Write(tc.in)
				w.Close()
				if !bytes.Equal(buf.Bytes(), want.Bytes()) {
					t.Error("output differs from output without rebase")
				}
			}
			if tc.name == "random" && buf.Len() > len(tc.in)+len(tc.in)/1000 {
				t.Errorf("random input grew to %d bytes", buf.Len())
			}
			if tc.name == "zeros" && buf.Len() > 2048 {
				t.Errorf("zeros compressed to %d bytes", buf.Len())
			}
			// The random part must be stored on its own.
			if tc.name == "skewed-random" && buf.Len() > len(tc.in)-len(skewed)*3/8 {
				t.Errorf("skewed then random input compressed to %d bytes", buf.Len())
			}
		})
	}
}

// TestUltraFlush round-trips level 10 streams flushed at short intervals.
// The end of the input at a flush must not leave the match finder with tree
// nodes ordered on bytes it has not seen, or with insertions whose window
// has been dropped.
func TestUltraFlush(t *testing.T) {
	// Random data with few symbols matches often at all distances.
	sym := func(n int) []byte {
		rng := rand.New(rand.NewSource(3))
		b := make([]byte, 40<<10)
		for i := range b {
			b[i] = byte(rng.Intn(n))
		}
		return b
	}
	sym8, sym16 := sym(8), sym(16)
	// Long runs of one byte, broken up now and then.
	runs := make([]byte, 16<<10)
	rng := rand.New(rand.NewSource(1))
	for i := range runs {
		runs[i] = 0x98
		if rng.Intn(40) == 0 {
			runs[i] = byte(rng.Intn(256))
		}
	}
	text := bytes.Repeat([]byte("Long matches cross the flush points. "), 1500)
	for _, tc := range []struct {
		name  string
		in    []byte
		chunk int // 0: the next input byte plus one
		dict  bool
	}{
		{"runs-data", runs, 0, false},
		{"sym8-4", sym8, 4, false},
		{"sym8-8", sym8, 8, false},
		{"sym16-9", sym16, 9, false},
		{"text-1", text, 1, false},
		{"text-100", text, 100, false},
		{"text-4000", text, 4000, false},
		{"text-dict-50", text, 50, true},
		{"text-dict-300", text, 300, true},
	} {
		t.Run(tc.name, func(t *testing.T) {
			var dict []byte
			if tc.dict {
				dict = tc.in[:len(tc.in)/2]
			}
			var buf bytes.Buffer
			w, err := NewWriterDict(&buf, UltraCompression, dict)
			if err != nil {
				t.Fatal(err)
			}
			for j := 0; j < len(tc.in); {
				n := tc.chunk
				if n == 0 {
					n = int(tc.in[j]) + 1
				}
				n = min(n, len(tc.in)-j)
				w.Write(tc.in[j : j+n])
				j += n
				if err := w.Flush(); err != nil {
					t.Fatal(err)
				}
			}
			if err := w.Close(); err != nil {
				t.Fatal(err)
			}
			got, err := io.ReadAll(NewReaderDict(&buf, dict))
			if err != nil {
				t.Fatal(err)
			}
			if !bytes.Equal(got, tc.in) {
				t.Fatal("output differs from input")
			}
		})
	}
}

func TestUltraDPMatch(t *testing.T) {
	var base ultraCosts
	for i := range base.length {
		base.length[i] = 100
	}
	base.off[offsetCode(0)] = 50     // dist 1
	base.off[offsetCode(100)] = 200  // dist 101
	base.off[offsetCode(1000)] = 500 // dist 1001

	makeCI := func(n int, set ...[2]uint32) []uint32 {
		ci := make([]uint32, n)
		for i := range ci {
			ci[i] = 1000
		}
		for _, kv := range set {
			ci[kv[0]] = kv[1]
		}
		return ci
	}

	tests := []struct {
		name     string
		ms       []uint32
		ci       []uint32
		span     int32
		litBest  uint32
		wantCost uint32
		wantBC   uint32
	}{
		{
			name:     "lit-wins-tie",
			ms:       []uint32{ultraEntry(4, 1)},
			ci:       makeCI(11, [2]uint32{4, 850}),
			span:     maxMatchLength,
			litBest:  1000,
			wantCost: 1000,
			wantBC:   0,
		},
		{
			name:     "shorter-bucket-wins-tie",
			ms:       []uint32{ultraEntry(4, 1), ultraEntry(8, 1)},
			ci:       makeCI(11, [2]uint32{4, 800}, [2]uint32{8, 800}),
			span:     maxMatchLength,
			litBest:  1000,
			wantCost: 950,
			wantBC:   ultraEntry(4, 1),
		},
		{
			name:     "shorter-in-bucket-wins-tie",
			ms:       []uint32{ultraEntry(6, 1)},
			ci:       makeCI(11, [2]uint32{3, 800}, [2]uint32{5, 800}),
			span:     maxMatchLength,
			litBest:  1000,
			wantCost: 950,
			wantBC:   ultraEntry(3, 1),
		},
		{
			name:     "offset-exceeds-best-then-wins",
			ms:       []uint32{ultraEntry(4, 1), ultraEntry(8, 1001)},
			ci:       makeCI(11, [2]uint32{4, 200}, [2]uint32{8, 0}),
			span:     maxMatchLength,
			litBest:  400,
			wantCost: 350,
			wantBC:   ultraEntry(4, 1),
		},
		{
			name:     "offset-exceeds-best-lit",
			ms:       []uint32{ultraEntry(8, 1001)},
			ci:       makeCI(11, [2]uint32{8, 0}),
			span:     maxMatchLength,
			litBest:  400,
			wantCost: 400,
			wantBC:   0,
		},
		{
			name:     "non-improving-bucket-preserves-best",
			ms:       []uint32{ultraEntry(4, 1), ultraEntry(8, 1)},
			ci:       makeCI(11, [2]uint32{4, 900}, [2]uint32{8, 800}),
			span:     maxMatchLength,
			litBest:  1000,
			wantCost: 950,
			wantBC:   ultraEntry(8, 1),
		},
		{
			name:     "span-clamp-and-maxLen-skip",
			ms:       []uint32{ultraEntry(10, 1001), ultraEntry(20, 1)},
			ci:       makeCI(11, [2]uint32{5, 100}, [2]uint32{8, 800}),
			span:     2,
			litBest:  1000,
			wantCost: 950,
			wantBC:   ultraEntry(8, 1),
		},
		{
			name:     "short-ci",
			ms:       []uint32{ultraEntry(4, 1)},
			ci:       []uint32{0, 0, 0},
			span:     maxMatchLength,
			litBest:  500,
			wantCost: 500,
			wantBC:   0,
		},
	}

	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			gotCost, gotBC := ultraDPMatch(tc.ms, tc.ci, &base, tc.span, tc.litBest)
			if gotCost != tc.wantCost || gotBC != tc.wantBC {
				t.Fatalf("ultraDPMatch() = (%d, %#x), want (%d, %#x)", gotCost, gotBC, tc.wantCost, tc.wantBC)
			}
		})
	}

	// Verify ultraDPMatchFull and ultraDPMatchRegion match ultraDPMatch across
	// odd/even bucket widths, tie-breaking, span clamping, and maxMatchLength.
	fullCases := []struct {
		name    string
		ms      []uint32
		ci      []uint32
		litBest uint32
	}{
		{"single-len3", []uint32{ultraEntry(3, 1)}, makeCI(maxMatchLength+1, [2]uint32{3, 800}), 1000},
		{"lit-wins-tie", []uint32{ultraEntry(4, 1)}, makeCI(maxMatchLength+1, [2]uint32{4, 850}), 1000},
		{"shorter-bucket-wins-tie", []uint32{ultraEntry(4, 1), ultraEntry(12, 1)}, makeCI(maxMatchLength+1, [2]uint32{4, 800}, [2]uint32{12, 800}), 1000},
		{"intra-pair-tie", []uint32{ultraEntry(6, 1)}, makeCI(maxMatchLength+1, [2]uint32{3, 800}, [2]uint32{4, 800}), 1000},
		{"pair-tie-even", []uint32{ultraEntry(6, 1)}, makeCI(maxMatchLength+1, [2]uint32{4, 800}, [2]uint32{5, 800}), 1000},
		{"pair-second-wins", []uint32{ultraEntry(6, 1)}, makeCI(maxMatchLength+1, [2]uint32{3, 810}, [2]uint32{4, 800}), 1000},
		{"tail-tie", []uint32{ultraEntry(7, 1)}, makeCI(maxMatchLength+1, [2]uint32{6, 800}, [2]uint32{7, 800}), 1000},
		{"tail-odd-wins", []uint32{ultraEntry(7, 1)}, makeCI(maxMatchLength+1, [2]uint32{7, 790}), 1000},
		{"region-span-clamp", []uint32{ultraEntry(20, 1)}, makeCI(maxMatchLength+1, [2]uint32{11, 100}, [2]uint32{12, 700}), 1000},
		{"max-match-len", []uint32{ultraEntry(4, 1), ultraEntry(maxMatchLength, 101)}, makeCI(maxMatchLength+1, [2]uint32{maxMatchLength, 500}), 1000},
		{"offset-skip-then-win", []uint32{ultraEntry(5, 1), ultraEntry(15, 1001)}, makeCI(maxMatchLength+1, [2]uint32{5, 200}, [2]uint32{15, 0}), 400},
	}
	for _, tc := range fullCases {
		t.Run("parity/"+tc.name, func(t *testing.T) {
			ciArr := (*[maxMatchLength + 1]uint32)(tc.ci)
			wantFC, wantFB := ultraDPMatch(tc.ms, tc.ci, &base, maxMatchLength, tc.litBest)
			gotFC, gotFB := ultraDPMatchFull(tc.ms, ciArr, &base, tc.litBest)
			if gotFC != wantFC || gotFB != wantFB {
				t.Fatalf("ultraDPMatchFull = (%d, %#x), want (%d, %#x)", gotFC, gotFB, wantFC, wantFB)
			}
			wantRC, wantRB := ultraDPMatch(tc.ms, tc.ci, &base, ultraRegionSpan, tc.litBest)
			gotRC, gotRB := ultraDPMatchRegion(tc.ms, ciArr, &base, tc.litBest)
			if gotRC != wantRC || gotRB != wantRB {
				t.Fatalf("ultraDPMatchRegion = (%d, %#x), want (%d, %#x)", gotRC, gotRB, wantRC, wantRB)
			}
		})
	}
}

func TestUltraBoundarySizes(t *testing.T) {
	// Deterministic pattern with short repeats at [0:16] (so lengths 7..16 hit
	// btInsert's 8-byte loop and byte tail at the buffer end), a unique 16-byte
	// tag repeated at distance ultraMaxDist (32767), and another at distance
	// maxMatchOffset (32768, out of window).
	const (
		tag32767Pos = 16
		tag32768Pos = 32
		maxSize     = tag32768Pos + maxMatchOffset + 16
	)
	pattern := make([]byte, maxSize)
	rng := rand.New(rand.NewSource(7))
	for i := range pattern {
		pattern[i] = byte('e' + rng.Intn(4))
	}
	copy(pattern[0:16], "abababababababac")
	copy(pattern[tag32767Pos:], "ABCDEFGHIJKLMNOP")
	copy(pattern[tag32767Pos+ultraMaxDist:], "ABCDEFGHIJKLMNOP")
	copy(pattern[tag32768Pos:], "0123456789QRSTUV")
	copy(pattern[tag32768Pos+maxMatchOffset:], "0123456789QRSTUV")

	for _, n := range []int{7, 8, 9, 12, 16} {
		e := newUltraEnc()
		e.hist = append(e.hist[:0], pattern[:n]...)
		e.findMatches(0, int32(n), int32(n))
		total := 0
		for _, h := range e.hdr {
			total += int(e.cache[h])
		}
		if total == 0 {
			t.Fatalf("len=%d produced no matches", n)
		}
	}

	// Verify btInsert finds an older >=8-byte match when hash3 points to a newer
	// 3-byte-only candidate and fewer than 16 bytes remain at the buffer end.
	btIn := []byte("ABCDEFGHIABCxABCDEFGHI")
	btEnc := newUltraEnc()
	btEnc.hist = append(btEnc.hist[:0], btIn...)
	btEnc.findMatches(0, int32(len(btIn)), int32(len(btIn)))
	hBT := btEnc.hdr[13]
	if cnt := btEnc.cache[hBT]; cnt < 2 {
		t.Fatalf("bt-only match count = %d, want >= 2", cnt)
	}
	if m := btEnc.cache[hBT-1]; int(m>>16&0x1ff) != 9 || int(m&0x7fff) != 13 {
		t.Fatalf("bt-only match = (len=%d, dist=%d), want (9, 13)", m>>16&0x1ff, m&0x7fff)
	}

	e := newUltraEnc()
	e.hist = append(e.hist[:0], pattern...)
	if got := e.findMatches(0, int32(len(pattern)), int32(len(pattern))); got != int32(len(pattern)) {
		t.Fatalf("findMatches = %d, want %d", got, len(pattern))
	}
	hAtMax := e.hdr[tag32767Pos+ultraMaxDist]
	if cnt := e.cache[hAtMax]; cnt == 0 {
		t.Fatalf("expected match at distance ultraMaxDist (%d), got none", ultraMaxDist)
	} else {
		m := e.cache[hAtMax-1]
		if gotLen, gotDist := int(m>>16&0x1ff), int(m&0x7fff); gotLen != 16 || gotDist != ultraMaxDist {
			t.Fatalf("match at ultraMaxDist = (len=%d, dist=%d), want (16, %d)", gotLen, gotDist, ultraMaxDist)
		}
	}
	if cnt := e.cache[e.hdr[tag32768Pos+maxMatchOffset]]; cnt != 0 {
		t.Fatalf("unexpected match at distance maxMatchOffset (%d): count=%d", maxMatchOffset, cnt)
	}

	sizes := []int{
		0, 1, 3, 4, 7, 8, 9, 12, 16,
		ultraMaxDist, maxMatchOffset, maxMatchOffset + 1,
		tag32767Pos + ultraMaxDist + 4, tag32767Pos + ultraMaxDist + 16,
		tag32768Pos + maxMatchOffset + 4, tag32768Pos + maxMatchOffset + 16,
	}
	for _, n := range sizes {
		t.Run(fmt.Sprintf("len=%d", n), func(t *testing.T) {
			in := pattern[:n]
			var first []byte
			var buf bytes.Buffer
			w, err := NewWriter(&buf, UltraCompression)
			if err != nil {
				t.Fatal(err)
			}
			for round := range 2 {
				buf.Reset()
				w.Reset(&buf)
				if _, err := w.Write(in); err != nil {
					t.Fatal(err)
				}
				if err := w.Close(); err != nil {
					t.Fatal(err)
				}
				if round == 0 {
					first = append([]byte(nil), buf.Bytes()...)
				} else if !bytes.Equal(first, buf.Bytes()) {
					t.Fatalf("non-deterministic output after Reset")
				}
				got, err := io.ReadAll(NewReader(bytes.NewReader(buf.Bytes())))
				if err != nil {
					t.Fatal(err)
				}
				if !bytes.Equal(got, in) {
					t.Fatalf("round-trip mismatch for len=%d", n)
				}
			}
		})
	}
}

func TestUltraCacheLimit(t *testing.T) {
	// Binary alphabet produces many increasing-length matches per position without
	// hitting ultraNice (258), cutting a 512 KiB region short at ultraCacheLimit.
	rng := rand.New(rand.NewSource(11))
	in := make([]byte, ultraChunk)
	for i := range in {
		in[i] = byte('a' + rng.Intn(2))
	}

	e := newUltraEnc()
	e.hist = append(e.hist[:0], in...)
	rend := e.findMatches(0, int32(len(in)), int32(len(in)))
	if rend >= int32(len(in)) || len(e.cache) < ultraCacheLimit {
		t.Fatalf("expected cache limit cut: rend=%d/%d, len(cache)=%d (limit=%d)", rend, len(in), len(e.cache), ultraCacheLimit)
	}

	stream := in[:min(len(in), int(rend)+1024)]
	var buf bytes.Buffer
	w, err := NewWriter(&buf, UltraCompression)
	if err != nil {
		t.Fatal(err)
	}
	if _, err := w.Write(stream); err != nil {
		t.Fatal(err)
	}
	if err := w.Close(); err != nil {
		t.Fatal(err)
	}
	got, err := io.ReadAll(NewReader(bytes.NewReader(buf.Bytes())))
	if err != nil {
		t.Fatal(err)
	}
	if !bytes.Equal(got, stream) {
		t.Fatal("round-trip mismatch")
	}

	// Incompressible input should not pre-allocate 4x the region size for cache.
	randIn := make([]byte, 2*ultraChunk)
	rng.Read(randIn)
	rw, err := NewWriter(io.Discard, UltraCompression)
	if err != nil {
		t.Fatal(err)
	}
	if _, err := rw.Write(randIn); err != nil {
		t.Fatal(err)
	}
	if err := rw.Close(); err != nil {
		t.Fatal(err)
	}
	const maxRandCap = ultraChunk + ultraChunk/16 + 2048
	if got := cap(rw.d.ultra.cache); got > maxRandCap {
		t.Fatalf("incompressible cap(cache) = %d (len=%d), want <= %d", got, len(rw.d.ultra.cache), maxRandCap)
	}
}

func TestUltraLog2(t *testing.T) {
	if got := ultraLog2(1); got != 0 {
		t.Fatalf("ultraLog2(1) = %d, want 0", got)
	}
	for k := range 32 {
		v := uint32(1) << k
		if got, want := ultraLog2(v), uint64(k)<<16; got != want {
			t.Fatalf("ultraLog2(1<<%d) = %d, want %d", k, got, want)
		}
	}

	const maxErr = 2.5e-5
	check := func(v uint32) {
		got := float64(ultraLog2(v)) / (1 << 16)
		if err := math.Abs(got - math.Log2(float64(v))); err > maxErr {
			t.Fatalf("ultraLog2(%d) error = %g bits, want <= %g", v, err, maxErr)
		}
	}
	var prev uint64
	for v := uint32(1); v <= 4096; v++ {
		u := ultraLog2(v)
		if u < prev {
			t.Fatalf("ultraLog2 not monotonic at %d: %d < %d", v, u, prev)
		}
		prev = u
		check(v)
	}
	for k := uint(9); k < 32; k++ {
		base := uint32(1) << k
		for _, dv := range []int32{-2, -1, 0, 1, 2} {
			v := uint32(int64(base) + int64(dv))
			check(v)
			if v < math.MaxUint32 && ultraLog2(v+1) < ultraLog2(v) {
				t.Fatalf("ultraLog2 not monotonic at %d", v+1)
			}
		}
		// Segment midpoint up to 1<<24.
		if k <= 24 {
			check(base + base/2 + 1)
		}
	}
	check(math.MaxUint32)

	if ultraFLog2[0] != 0 || ultraFLog2[1] != 0 {
		t.Fatalf("ultraFLog2[0..1] = %v, want [0 0]", ultraFLog2[:2])
	}
	for i := 1; i < len(ultraFLog2); i++ {
		want := uint32(math.Round(float64(i) * math.Log2(float64(i)) * (1 << 16)))
		if ultraFLog2[i] != want {
			t.Fatalf("ultraFLog2[%d] = %d, want %d", i, ultraFLog2[i], want)
		}
	}
}

func TestUltraDeterminism(t *testing.T) {
	// Deterministic multi-regime input exercising block splitting, estimate
	// with symbol frequencies both < 1024 and >= 1024, and stored-block choice.
	rng := rand.New(rand.NewSource(42))
	var in []byte
	// Skewed low-alphabet section (dominant symbols with f >= 1024).
	for range 24 << 10 {
		if rng.Intn(32) == 0 {
			in = append(in, byte(rng.Intn(64)))
		} else {
			in = append(in, byte('a'+rng.Intn(4)))
		}
	}
	// Structured repetitive text (mix of literals and matches).
	vocab := []string{"alpha", "beta", "gamma", "delta", "epsilon", "zeta", "0123456789", ", "}
	for len(in) < 48<<10 {
		in = append(in, vocab[rng.Intn(len(vocab))]...)
	}
	in = in[:48<<10]
	// Incompressible section (exercises stored() winning in estimate).
	randPart := make([]byte, 24<<10)
	rng.Read(randPart)
	in = append(in, randPart...)
	// Distinct skewed alphabet (forces another block split).
	for range 24 << 10 {
		in = append(in, byte('A'+rng.Intn(6)))
	}

	// Prove splitBlocks exercises multiple blocks, f < 1024, f >= 1024, and stored().
	e := newUltraEnc()
	e.hist = append(e.hist[:0], in...)
	rend := e.findMatches(0, int32(len(in)), int32(len(in)))
	e.cost = make([]uint32, rend+1)
	e.choice = make([]uint32, rend)
	e.src = e.hist[:rend]
	e.defaultCosts()
	for range ultraSplitPasses {
		e.dp(0, rend, &e.costs, true)
		e.countFreqs(0, rend)
		e.buildCodes(&e.costs)
	}
	ends := e.splitBlocks(rend)
	if len(ends) < 3 {
		t.Fatalf("expected >= 3 blocks, got %d", len(ends))
	}
	var sawSmall, sawLarge, sawStored bool
	last := len(e.unitPos) - 1
	pb := e.pre[last*ultraSyms : (last+1)*ultraSyms]
	for _, f := range pb {
		if f > 0 && f < uint32(len(ultraFLog2)) {
			sawSmall = true
		}
		if f >= uint32(len(ultraFLog2)) {
			sawLarge = true
		}
	}
	for u := range last {
		if e.estimate(u, u+1) == int64(e.stored(u, u+1))<<16 {
			sawStored = true
			break
		}
	}
	if !sawSmall || !sawLarge || !sawStored {
		t.Fatalf("missing paths: sawSmall=%v sawLarge=%v sawStored=%v", sawSmall, sawLarge, sawStored)
	}

	var buf bytes.Buffer
	w, err := NewWriter(&buf, UltraCompression)
	if err != nil {
		t.Fatal(err)
	}
	if _, err := w.Write(in); err != nil {
		t.Fatal(err)
	}
	if err := w.Close(); err != nil {
		t.Fatal(err)
	}
	got, err := io.ReadAll(NewReader(bytes.NewReader(buf.Bytes())))
	if err != nil {
		t.Fatal(err)
	}
	if !bytes.Equal(got, in) {
		t.Fatal("round-trip mismatch")
	}
	const wantSHA256 = "eddafa18183c70c0e0ba8b3da6488dde1f68ca5e462d6ea229c3a40517665a22"
	if sum := fmt.Sprintf("%x", sha256.Sum256(buf.Bytes())); sum != wantSHA256 {
		t.Fatalf("level 10 sha256 = %s (len=%d), want %s", sum, buf.Len(), wantSHA256)
	}
}

// TestSmallFlushKeepsHistory checks that a block too small to compress does not
// discard the match history, so data written after it, up to Close, can still
// be matched against data written before it.
// See https://go.dev/issue/81542.
func TestSmallFlushKeepsHistory(t *testing.T) {
	const msg = `{"id":"a7f3e9c2","name":"Wynn Kessler","age":34,"active":true,` +
		`"tags":["alpha","beta","gamma"],"location":{"city":"Denver","zip":"80202"},` +
		`"score":87.5,"joined":"2024-03-15T10:22:00Z","meta":{"verified":true,"level":3}}`

	type writerCase struct {
		name   string
		create func(io.Writer) (*Writer, error)
	}
	var writers []writerCase
	for level := 1; level <= UltraCompression; level++ {
		writers = append(writers, writerCase{fmt.Sprintf("level=%d", level),
			func(w io.Writer) (*Writer, error) { return NewWriter(w, level) }})
	}
	// Custom windows use their own encoder.
	writers = append(writers, writerCase{"window=1024",
		func(w io.Writer) (*Writer, error) { return NewWriterWindow(w, 1024) }})

	// Separators on both sides of minNonLiteralBlockSize, below which the
	// encoder does not look for matches at all.
	for _, sep := range []string{"Testing", strings.Repeat("separator", 5)} {
		for _, wc := range writers {
			t.Run(fmt.Sprintf("%s/sep=%d", wc.name, len(sep)), func(t *testing.T) {
				var buf bytes.Buffer
				w, err := wc.create(&buf)
				if err != nil {
					t.Fatalf("%s: %v", wc.name, err)
				}
				// Reuse the writer, so that a Close leaving the compressor in
				// its no-more-data state would show up here.
				var first []byte
				for range 2 {
					buf.Reset()
					write := func(s string) int {
						before := buf.Len()
						if _, err := io.WriteString(w, s); err != nil {
							t.Fatalf("Write: %v", err)
						}
						if err := w.Flush(); err != nil {
							t.Fatalf("Flush: %v", err)
						}
						return buf.Len() - before
					}
					write(msg)
					write(sep)
					if n := write(msg); n > 40 {
						t.Errorf("repeat of a %d byte message took %d bytes, want it emitted as a match", len(msg), n)
					}
					tail := msg[:100]
					before := buf.Len()
					if _, err := io.WriteString(w, tail); err != nil {
						t.Fatalf("Write: %v", err)
					}
					if err := w.Close(); err != nil {
						t.Fatalf("Close: %v", err)
					}
					if n := buf.Len() - before; n > 40 {
						t.Errorf("repeat of a %d byte tail at Close took %d bytes, want it emitted as a match", len(tail), n)
					}
					got, err := io.ReadAll(NewReader(bytes.NewReader(buf.Bytes())))
					if err != nil {
						t.Fatalf("ReadAll: %v", err)
					}
					if want := msg + sep + msg + tail; string(got) != want {
						t.Errorf("roundtrip mismatch:\ngot  %q\nwant %q", got, want)
					}
					if first == nil {
						first = bytes.Clone(buf.Bytes())
					} else if !bytes.Equal(first, buf.Bytes()) {
						t.Errorf("output after Reset differs: %d bytes, want %d", buf.Len(), len(first))
					}
					w.Reset(&buf)
				}
			})
		}
	}
}

// See http://code.google.com/p/go/issues/detail?id=2508
func TestRegression2508(t *testing.T) {
	if testing.Short() {
		t.Logf("test disabled with -short")
		return
	}
	w, err := NewWriter(io.Discard, 1)
	if err != nil {
		t.Fatalf("NewWriter: %v", err)
	}
	buf := make([]byte, 1024)
	for range 131072 {
		if _, err := w.Write(buf); err != nil {
			t.Fatalf("writer failed: %v", err)
		}
	}
	w.Close()
}

func TestWriterReset(t *testing.T) {
	for level := -2; level <= UltraCompression; level++ {
		if level == -1 {
			level++
		}
		if testing.Short() && level > 1 {
			break
		}
		w, err := NewWriter(io.Discard, level)
		if err != nil {
			t.Fatalf("NewWriter: %v", err)
		}
		buf := []byte("hello world")
		for range 1024 {
			w.Write(buf)
		}
		w.Reset(io.Discard)

		wref, err := NewWriter(io.Discard, level)
		if err != nil {
			t.Fatalf("NewWriter: %v", err)
		}

		// DeepEqual doesn't compare functions.
		w.d.fill, wref.d.fill = nil, nil
		w.d.step, wref.d.step = nil, nil
		w.d.state, wref.d.state = nil, nil
		w.d.fast, wref.d.fast = nil, nil

		// hashMatch is always overwritten when used.
		if w.d.tokens.n != 0 {
			t.Errorf("level %d Writer not reset after Reset. %d tokens were present", level, w.d.tokens.n)
		}
		// As long as the length is 0, we don't care about the content.
		w.d.tokens = wref.d.tokens

		// We don't care if there are values in the window, as long as it is at d.index is 0
		w.d.window = wref.d.window
		// Level 10 keeps its tables; testResetOutput checks its output after Reset.
		w.d.ultra = wref.d.ultra
		if !reflect.DeepEqual(w, wref) {
			t.Errorf("level %d Writer not reset after Reset", level)
		}
	}

	for i := HuffmanOnly; i <= UltraCompression; i++ {
		testResetOutput(t, fmt.Sprint("level-", i), func(w io.Writer) (*Writer, error) { return NewWriter(w, i) })
	}
	dict := []byte(strings.Repeat("we are the world - how are you?", 3))
	for i := HuffmanOnly; i <= UltraCompression; i++ {
		testResetOutput(t, fmt.Sprint("dict-level-", i), func(w io.Writer) (*Writer, error) { return NewWriterDict(w, i, dict) })
	}
	for i := HuffmanOnly; i <= UltraCompression; i++ {
		testResetOutput(t, fmt.Sprint("dict-reset-level-", i), func(w io.Writer) (*Writer, error) {
			w2, err := NewWriter(nil, i)
			if err != nil {
				return w2, err
			}
			w2.ResetDict(w, dict)
			return w2, nil
		})
	}
	testResetOutput(t, fmt.Sprint("dict-reset-window"), func(w io.Writer) (*Writer, error) {
		w2, err := NewWriterWindow(nil, 1024)
		if err != nil {
			return w2, err
		}
		w2.ResetDict(w, dict)
		return w2, nil
	})
}

func TestResetHashOffsetWrap(t *testing.T) {
	// End poison with a run matching the start of cur (> maxMatchLength) so any
	// hashOffset off-by-k (e.g. windowEnd-10) produces an immediate max-length
	// stale hit at s.index == 0 that lazy matching cannot mask.
	overlap := bytes.Repeat([]byte("0"), maxMatchLength+16)
	poison := append(bytes.Repeat([]byte("0123456789-stale-previous-stream-payload "), 1200), overlap...)
	cur := append(append([]byte(nil), overlap...), bytes.Repeat([]byte("0123456789-fresh-stream-payload-overlap! "), 600)...)
	dictA := bytes.Repeat([]byte("dict-alpha-0123456789 "), 400)
	dictB := bytes.Repeat([]byte("dict-beta-0123456789 "), 400)

	cases := []struct {
		name  string
		level int
		dict  []byte
	}{
		{"level7", 7, nil},
		{"level8", 8, nil},
		{"level9", 9, nil},
		{"level7-dict", 7, dictB},
		{"level8-dict", 8, dictB},
		{"level9-dict", 9, dictB},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			var want bytes.Buffer
			fw, err := NewWriterDict(&want, tc.level, tc.dict)
			if err != nil {
				t.Fatal(err)
			}
			if _, err := fw.Write(cur); err != nil {
				t.Fatal(err)
			}
			if err := fw.Close(); err != nil {
				t.Fatal(err)
			}

			var buf bytes.Buffer
			w, err := NewWriter(&buf, tc.level)
			if err != nil {
				t.Fatal(err)
			}
			// Position hashOffset near the reset wraparound threshold.
			w.d.state.hashOffset = maxHashOffset - 2*windowSize - 100000

			wrapped := false
			for i := range 6 {
				buf.Reset()
				if i%2 == 0 {
					// i == 0 seeds a different dictionary; i == 2, 4 reuse tc.dict via Reset
					// to verify Reset preserves the preset dictionary across wraparound.
					if i == 0 {
						w.ResetDict(&buf, dictA)
					} else {
						w.Reset(&buf)
					}
					if _, err := w.Write(poison); err != nil {
						t.Fatal(err)
					}
					if i == 4 {
						// Exercise Flush -> Reset without Close.
						if err := w.Flush(); err != nil {
							t.Fatal(err)
						}
					} else {
						if err := w.Close(); err != nil {
							t.Fatal(err)
						}
					}
					continue
				}
				prevOff := w.d.state.hashOffset
				if i == 1 {
					w.ResetDict(&buf, tc.dict)
				} else if i == 5 {
					// Exercise double Reset when d.windowEnd == 0.
					w.Reset(nil)
					if w.d.windowEnd != 0 {
						t.Fatalf("expected windowEnd == 0 after Reset(nil), got %d", w.d.windowEnd)
					}
					w.Reset(&buf)
				} else {
					w.Reset(&buf)
				}
				if w.d.state.hashOffset < prevOff {
					wrapped = true
				}
				if _, err := w.Write(cur); err != nil {
					t.Fatal(err)
				}
				if err := w.Close(); err != nil {
					t.Fatal(err)
				}
				if !bytes.Equal(buf.Bytes(), want.Bytes()) {
					t.Fatalf("cycle %d: output differs from fresh writer (%d vs %d bytes)", i, buf.Len(), want.Len())
				}
				got, err := io.ReadAll(NewReaderDict(bytes.NewReader(buf.Bytes()), tc.dict))
				if err != nil {
					t.Fatalf("cycle %d: inflate: %v", i, err)
				}
				if !bytes.Equal(got, cur) {
					t.Fatalf("cycle %d: roundtrip mismatch", i)
				}
			}
			if !wrapped {
				t.Fatal("hashOffset wraparound did not trigger")
			}
		})
	}
}

func TestDeflateLazyWindowBoundary(t *testing.T) {
	fillHighBit := func(dst []byte, seed uint32) {
		x := seed
		for i := range dst {
			x ^= x << 13
			x ^= x >> 17
			x ^= x << 5
			dst[i] = byte(x) | 0x80
		}
	}

	// Short pattern (< d.nice for all levels 7-9) at exact windowSize boundaries so
	// findMatch/findMatchGain traverse past i == minIndex without early nice exit.
	pat := []byte("AbCdEf")
	filler := make([]byte, 3*windowSize+512)
	fillHighBit(filler, 0x12345678)
	copy(filler[0:], pat)
	copy(filler[windowSize:], pat)
	copy(filler[2*windowSize:], pat)
	copy(filler[3*windowSize:], pat)

	// Exactly 2*windowSize bytes with a unique 9-byte match at [2*windowSize-9:] so
	// fused match-skip hits di == 65529, end == 65533 (di+4 == end), catching any
	// off-by-one Load64 OOB under -tags=nounsafe.
	exact2W := make([]byte, 2*windowSize)
	chunk64 := make([]byte, 64)
	fillHighBit(chunk64, 0x9e3779b9)
	for off := 0; off < 2*windowSize-24; off += len(chunk64) {
		copy(exact2W[off:min(off+len(chunk64), 2*windowSize-24)], chunk64)
	}
	fillHighBit(exact2W[2*windowSize-24:], 0x517cc1b7)
	pat9 := []byte("BOUNDARY9")
	copy(exact2W[2*windowSize-128:], pat9)
	copy(exact2W[2*windowSize-9:], pat9)

	// Non-periodic short/medium/max matches to exercise fused match-skip loop tails.
	tailCases := make([]byte, 0, 2048)
	tx := uint32(0x85ebca6b)
	nextByte := func() byte {
		tx ^= tx << 13
		tx ^= tx >> 17
		tx ^= tx << 5
		return byte(tx)
	}
	for _, mlen := range []int{4, 5, 6, 7, 8, 9, 10, 12, 32, 258} {
		tok := make([]byte, mlen)
		for i := range tok {
			tok[i] = nextByte()
		}
		tailCases = append(tailCases, tok...)
		tailCases = append(tailCases, nextByte(), nextByte(), nextByte(), nextByte())
		tailCases = append(tailCases, tok...)
	}

	fullDict := make([]byte, windowSize)
	copy(fullDict, filler[:windowSize])

	cases := []struct {
		name string
		data []byte
		dict []byte
	}{
		{"window-exact", filler, nil},
		{"window-dict", filler[windowSize : windowSize+4096], fullDict},
		{"exact-2window-skip-oob", exact2W, nil},
		{"match-skip-tails", tailCases, nil},
	}

	for _, level := range []int{7, 8, 9} {
		for _, tc := range cases {
			t.Run(fmt.Sprintf("L%d/%s", level, tc.name), func(t *testing.T) {
				var buf bytes.Buffer
				w, err := NewWriterDict(&buf, level, tc.dict)
				if err != nil {
					t.Fatal(err)
				}
				if _, err := w.Write(tc.data); err != nil {
					t.Fatal(err)
				}
				if err := w.Close(); err != nil {
					t.Fatal(err)
				}
				got, err := io.ReadAll(NewReaderDict(bytes.NewReader(buf.Bytes()), tc.dict))
				if err != nil {
					t.Fatalf("inflate: %v", err)
				}
				if !bytes.Equal(got, tc.data) {
					t.Fatalf("roundtrip mismatch (got %d, want %d bytes)", len(got), len(tc.data))
				}
			})
		}

		// Verify deflateLazy keeps hashPrev[minIndex&windowMask] intact during
		// findMatch/findMatchGain when s.index == windowSize (deferred insertion).
		t.Run(fmt.Sprintf("L%d/deferred-hash-insert", level), func(t *testing.T) {
			dict := make([]byte, windowSize)
			fillHighBit(dict, 0x2468ace1)
			copy(dict[0:], "ABCDxy")

			var buf bytes.Buffer
			w, err := NewWriterDict(&buf, level, dict)
			if err != nil {
				t.Fatal(err)
			}
			const longPos = 2000
			longPat := []byte("ABCD12345678")
			copy(w.d.window[longPos:], longPat)
			w.d.state.hashHead[hash4(longPat)] = uint32(w.d.state.hashOffset)
			w.d.state.hashPrev[0] = uint32(longPos + w.d.state.hashOffset)
			w.d.state.hashPrev[longPos] = 0

			in := make([]byte, minMatchLength+maxMatchLength+32)
			fillHighBit(in, 0x13579bdf)
			copy(in, longPat)
			if _, err := w.Write(in); err != nil {
				t.Fatal(err)
			}
			w.d.deflateLazy()
			if w.d.tokens.n == 0 {
				t.Fatal("expected emitted token")
			}
			tok := w.d.tokens.tokens[0]
			if tok.typ() != matchType || int(tok.length())+3 != len(longPat) || int(tok.offset()&matchOffsetOnlyMask)+1 != windowSize-longPos {
				t.Fatalf("first token = (typ=%d len=%d off=%d), want match len=%d off=%d",
					tok.typ(), int(tok.length())+3, int(tok.offset()&matchOffsetOnlyMask)+1, len(longPat), windowSize-longPos)
			}
		})

		// Verify the fused match-skip tail loop hashes trailing positions so a
		// subsequent match starting at the last byte of a 7-byte match is found.
		t.Run(fmt.Sprintf("L%d/match-skip-tail-hash", level), func(t *testing.T) {
			data := make([]byte, minMatchLength+maxMatchLength+64)
			fillHighBit(data, 0x7f4a7c15)
			tok7 := []byte("tAiL7mX")
			copy(data[0:], tok7)
			copy(data[11:], tok7) // matches [0:7]; skip loop hashes 13..16 in 4x, 17 in tail loop
			copy(data[18:], "0123456789ab")
			copy(data[38:], data[17:30]) // 13-byte match starting at tail-hashed index 17 (offset 21)

			var buf bytes.Buffer
			w, err := NewWriter(&buf, level)
			if err != nil {
				t.Fatal(err)
			}
			if _, err := w.Write(data); err != nil {
				t.Fatal(err)
			}
			w.d.deflateLazy()
			found := false
			for _, tok := range w.d.tokens.Slice() {
				if tok.typ() == matchType && int(tok.length())+3 == 13 && int(tok.offset()&matchOffsetOnlyMask)+1 == 21 {
					found = true
					break
				}
			}
			if !found {
				t.Fatal("missing 13-byte match at offset 21 from match-skip tail hash")
			}
			if err := w.Close(); err != nil {
				t.Fatal(err)
			}
			got, err := io.ReadAll(NewReader(bytes.NewReader(buf.Bytes())))
			if err != nil {
				t.Fatalf("inflate: %v", err)
			}
			if !bytes.Equal(got, data) {
				t.Fatalf("roundtrip mismatch")
			}
		})
	}

	// Verify findMatch accepts a match strictly longer than prevLength and rejects <= prevLength.
	for _, level := range []int{7, 8} {
		t.Run(fmt.Sprintf("L%d/findMatch-prevLength", level), func(t *testing.T) {
			var buf bytes.Buffer
			w, err := NewWriter(&buf, level)
			if err != nil {
				t.Fatal(err)
			}
			copy(w.d.window[0:], "ABCDEX")
			copy(w.d.window[10:], "ABCDEY")
			length, offset, ok := w.d.findMatch(10, 0, 16, 4)
			if !ok || length != 5 || offset != 10 {
				t.Fatalf("findMatch(prevLength=4) = (%d, %d, %v), want (5, 10, true)", length, offset, ok)
			}
			if length, offset, ok = w.d.findMatch(10, 0, 16, 5); ok {
				t.Fatalf("findMatch(prevLength=5) = (%d, %d, true), want ok=false", length, offset)
			}
		})
	}
}

func testResetOutput(t *testing.T, name string, newWriter func(w io.Writer) (*Writer, error)) {
	t.Run(name, func(t *testing.T) {
		buf := new(bytes.Buffer)
		w, err := newWriter(buf)
		if err != nil {
			t.Fatalf("NewWriter: %v", err)
		}
		b := []byte("hello world - how are you doing?")
		for range 1024 {
			w.Write(b)
		}
		w.Close()
		out1 := buf.Bytes()

		buf2 := new(bytes.Buffer)
		w.Reset(buf2)
		for range 1024 {
			w.Write(b)
		}
		w.Close()
		out2 := buf2.Bytes()

		if len(out1) != len(out2) {
			t.Errorf("got %d, expected %d bytes", len(out2), len(out1))
		}
		if !bytes.Equal(out1, out2) {
			mm := 0
			for i, b := range out1[:len(out2)] {
				if b != out2[i] {
					t.Errorf("mismatch index %d: %02x, expected %02x", i, out2[i], b)
				}
				mm++
				if mm == 10 {
					t.Fatal("Stopping")
				}
			}
		}
		t.Logf("got %d bytes", len(out1))
	})
}

// TestBestSpeed tests that round-tripping through deflate and then inflate
// recovers the original input. The Write sizes are near the thresholds in the
// compressor.encSpeed method (0, 16, 128), as well as near maxStoreBlockSize
// (65535).
func TestBestSpeed(t *testing.T) {
	abc := make([]byte, 128)
	for i := range abc {
		abc[i] = byte(i)
	}
	abcabc := bytes.Repeat(abc, 131072/len(abc))
	var want []byte

	testCases := [][]int{
		{65536, 0},
		{65536, 1},
		{65536, 1, 256},
		{65536, 1, 65536},
		{65536, 14},
		{65536, 15},
		{65536, 16},
		{65536, 16, 256},
		{65536, 16, 65536},
		{65536, 127},
		{65536, 128},
		{65536, 128, 256},
		{65536, 128, 65536},
		{65536, 129},
		{65536, 65536, 256},
		{65536, 65536, 65536},
	}

	for i, tc := range testCases {
		if testing.Short() && i > 5 {
			t.Skip()
		}
		for _, firstN := range []int{1, 65534, 65535, 65536, 65537, 131072} {
			tc[0] = firstN
		outer:
			for _, flush := range []bool{false, true} {
				buf := new(bytes.Buffer)
				want = want[:0]

				w, err := NewWriter(buf, BestSpeed)
				if err != nil {
					t.Errorf("i=%d, firstN=%d, flush=%t: NewWriter: %v", i, firstN, flush, err)
					continue
				}
				for _, n := range tc {
					want = append(want, abcabc[:n]...)
					if _, err := w.Write(abcabc[:n]); err != nil {
						t.Errorf("i=%d, firstN=%d, flush=%t: Write: %v", i, firstN, flush, err)
						continue outer
					}
					if !flush {
						continue
					}
					if err := w.Flush(); err != nil {
						t.Errorf("i=%d, firstN=%d, flush=%t: Flush: %v", i, firstN, flush, err)
						continue outer
					}
				}
				if err := w.Close(); err != nil {
					t.Errorf("i=%d, firstN=%d, flush=%t: Close: %v", i, firstN, flush, err)
					continue
				}

				r := NewReader(buf)
				got, err := io.ReadAll(r)
				if err != nil {
					t.Errorf("i=%d, firstN=%d, flush=%t: ReadAll: %v", i, firstN, flush, err)
					continue
				}
				r.Close()

				if !bytes.Equal(got, want) {
					t.Errorf("i=%d, firstN=%d, flush=%t: corruption during deflate-then-inflate", i, firstN, flush)
					continue
				}
			}
		}
	}
}

// TestBestCompressionRuns checks that the level 9 gain estimate does not
// reject matches on bytes that are missing from the first part of the window:
// data made of long runs of varying byte values compressed about 7x worse at
// level 9 than at level 8 once the input exceeded the first flate block.
func TestBestCompressionRuns(t *testing.T) {
	rng := rand.New(rand.NewSource(7))
	input := make([]byte, 70000)
	for i := 0; i < len(input); {
		run := 1 + rng.Intn(300)
		v := byte(rng.Intn(256))
		for j := 0; j < run && i < len(input); j++ {
			input[i] = v
			i++
		}
	}
	sizes := make(map[int]int)
	for _, level := range []int{8, 9} {
		var buf bytes.Buffer
		w, err := NewWriter(&buf, level)
		if err != nil {
			t.Fatalf("NewWriter(%d): %v", level, err)
		}
		if _, err := w.Write(input); err != nil {
			t.Fatalf("Write(%d): %v", level, err)
		}
		if err := w.Close(); err != nil {
			t.Fatalf("Close(%d): %v", level, err)
		}
		sizes[level] = buf.Len()
		out, err := io.ReadAll(NewReader(&buf))
		if err != nil {
			t.Fatalf("decompress(%d): %v", level, err)
		}
		if !bytes.Equal(out, input) {
			t.Fatalf("level %d: decompressed output differs from input", level)
		}
	}
	t.Logf("level 8: %d bytes, level 9: %d bytes", sizes[8], sizes[9])
	if sizes[9] > sizes[8]*3/2 {
		t.Errorf("level 9 output (%d bytes) is much larger than level 8 output (%d bytes)", sizes[9], sizes[8])
	}
}
