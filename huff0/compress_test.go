package huff0

import (
	"bytes"
	"fmt"
	"io"
	"math"
	"math/rand"
	"os"
	"path/filepath"
	"reflect"
	"slices"
	"strings"
	"testing"

	"github.com/klauspost/compress/flate"
	"github.com/klauspost/compress/zip"
)

type inputFn func() ([]byte, error)

var testfiles = []struct {
	name  string
	fn    inputFn
	err1X error
	err4X error
}{
	// Digits is the digits of the irrational number e. Its decimal representation
	// does not repeat, but there are only 10 possible digits, so it should be
	// reasonably compressible.
	{name: "digits", fn: func() ([]byte, error) { return os.ReadFile("../testdata/e.txt") }},
	// gettysburg.txt is a small plain text.
	{name: "gettysburg", fn: func() ([]byte, error) { return os.ReadFile("../testdata/gettysburg.txt") }},
	// Twain is Project Gutenberg's edition of Mark Twain's classic English novel.
	{name: "twain", fn: func() ([]byte, error) { return os.ReadFile("../testdata/Mark.Twain-Tom.Sawyer.txt") }},
	// Random bytes
	{name: "random", fn: func() ([]byte, error) { return os.ReadFile("../testdata/sharnd.out") }, err1X: ErrIncompressible, err4X: ErrIncompressible},
	// Low entropy
	{name: "low-ent.10k", fn: func() ([]byte, error) { return []byte(strings.Repeat("1221", 10000)), nil }},
	// Super Low entropy
	{name: "superlow-ent-10k", fn: func() ([]byte, error) { return []byte(strings.Repeat("1", 10000) + strings.Repeat("2", 500)), nil }},
	// Zero bytes
	{name: "zeroes", fn: func() ([]byte, error) { return make([]byte, 10000), nil }, err1X: ErrUseRLE, err4X: ErrUseRLE},
	{name: "crash1", fn: func() ([]byte, error) { return os.ReadFile("../testdata/crash1.bin") }, err1X: ErrIncompressible, err4X: ErrIncompressible},
	{name: "crash2", fn: func() ([]byte, error) { return os.ReadFile("../testdata/crash2.bin") }, err4X: ErrIncompressible},
	{name: "crash3", fn: func() ([]byte, error) { return os.ReadFile("../testdata/crash3.bin") }, err1X: ErrIncompressible, err4X: ErrIncompressible},
	{name: "endzerobits", fn: func() ([]byte, error) { return os.ReadFile("../testdata/endzerobits.bin") }, err1X: nil, err4X: ErrIncompressible},
	{name: "endnonzero", fn: func() ([]byte, error) { return os.ReadFile("../testdata/endnonzero.bin") }, err4X: ErrIncompressible},
	{name: "case1", fn: func() ([]byte, error) { return os.ReadFile("../testdata/case1.bin") }, err1X: nil},
	{name: "case2", fn: func() ([]byte, error) { return os.ReadFile("../testdata/case2.bin") }, err1X: nil},
	{name: "case3", fn: func() ([]byte, error) { return os.ReadFile("../testdata/case3.bin") }, err1X: nil},
	{name: "pngdata.001", fn: func() ([]byte, error) { return os.ReadFile("../testdata/pngdata.bin") }, err1X: nil},
	{name: "normcount2", fn: func() ([]byte, error) { return os.ReadFile("../testdata/normcount2.bin") }, err1X: nil},
}

type fuzzInput struct {
	name string
	fn   inputFn
}

// testfilesExtended is used for regression testing the decoder.
// These files are expected to fail, but not crash
var testfilesExtended []fuzzInput

func init() {
	data, err := os.ReadFile("testdata/regression.zip")
	if err != nil {
		panic(err)
	}
	zr, err := zip.NewReader(bytes.NewReader(data), int64(len(data)))
	if err != nil {
		panic(err)
	}
	for _, tt := range zr.File {
		if tt.UncompressedSize64 == 0 {
			continue
		}
		rc, err := tt.Open()
		if err != nil {
			panic(err)
		}
		b, err := io.ReadAll(rc)
		if err != nil {
			panic(err)
		}
		testfilesExtended = append(testfilesExtended, fuzzInput{
			name: filepath.Base(tt.Name),
			fn: func() ([]byte, error) {
				return b, nil
			},
		})
	}
}

// Unused leaves can still contain nodes from the previous histogram.
func TestHuffSortReuse(t *testing.T) {
	var s Scratch
	if _, err := s.prepare(nil); err != nil {
		t.Fatal(err)
	}
	s.symbolLen = 256
	for i := range s.count {
		s.count[i] = 1
	}
	if got := s.huffSort(); got != 256 {
		t.Fatalf("dense histogram: got %d symbols, want 256", got)
	}

	s.count = [256]uint32{0: 1, 1: 15, 2: 16, 3: 31, 4: 32, 5: 1 << 17, 127: 16, 255: 15}
	order := []byte{5, 4, 3, 2, 127, 1, 255, 0}
	if got := s.huffSort(); int(got) != len(order) {
		t.Fatalf("sparse histogram: got %d symbols, want %d", got, len(order))
	}
	for i, want := range order {
		if got := s.nodes[i+1].symbol(); got != want {
			t.Fatalf("symbol at %d: got %d, want %d", i, got, want)
		}
	}
}

func TestCompressRegression(t *testing.T) {
	// Match the fuzz function
	var testInput = func(t *testing.T, data []byte) int {
		var enc Scratch
		enc.WantLogLess = 5
		comp, _, err := Compress1X(data, &enc)
		if err == ErrIncompressible || err == ErrUseRLE || err == ErrTooBig {
			return 0
		}
		if err != nil {
			panic(err)
		}
		if len(comp) >= len(data)-len(data)>>enc.WantLogLess {
			panic(fmt.Errorf("too large output provided. got %d, but should be < %d", len(comp), len(data)-len(data)>>enc.WantLogLess))
		}

		dec, remain, err := ReadTable(comp, nil)
		if err != nil {
			panic(err)
		}
		out, err := dec.Decompress1X(remain)
		if err != nil {
			t.Error(err)
		}
		if !bytes.Equal(out, data) {
			t.Error("decompression 1x mismatch")
		}
		// Reuse as 4X
		enc.Reuse = ReusePolicyAllow
		comp, reUsed, err := Compress4X(data, &enc)
		if err == ErrIncompressible || err == ErrUseRLE || err == ErrTooBig {
			return 0
		}
		if err != nil {
			panic(err)
		}
		if len(comp) >= len(data)-len(data)>>enc.WantLogLess {
			panic(fmt.Errorf("too large output provided. got %d, but should be < %d", len(comp), len(data)-len(data)>>enc.WantLogLess))
		}

		remain = comp
		if !reUsed {
			dec, remain, err = ReadTable(comp, dec)
			if err != nil {
				panic(err)
			}
		}
		out, err = dec.Decompress4X(remain, len(data))
		if err != nil {
			t.Error(err)
		}
		if !bytes.Equal(out, data) {
			t.Error("decompression 4x with reuse mismatch")
		}

		enc.Reuse = ReusePolicyNone
		comp, reUsed, err = Compress4X(data, &enc)
		if err == ErrIncompressible || err == ErrUseRLE || err == ErrTooBig {
			return 0
		}
		if err != nil {
			panic(err)
		}
		if reUsed {
			panic("reused when asked not to")
		}
		if len(comp) >= len(data)-len(data)>>enc.WantLogLess {
			panic(fmt.Errorf("too large output provided. got %d, but should be < %d", len(comp), len(data)-len(data)>>enc.WantLogLess))
		}

		dec, remain, err = ReadTable(comp, dec)
		if err != nil {
			panic(err)
		}
		out, err = dec.Decompress4X(remain, len(data))
		if err != nil {
			t.Error(err)
		}
		if !bytes.Equal(out, data) {
			t.Error("decompression 4x mismatch")
		}

		// Reuse as 1X
		dec.Reuse = ReusePolicyAllow
		comp, reUsed, err = Compress1X(data, &enc)
		if err == ErrIncompressible || err == ErrUseRLE || err == ErrTooBig {
			return 0
		}
		if err != nil {
			panic(err)
		}
		if len(comp) >= len(data)-len(data)>>enc.WantLogLess {
			panic(fmt.Errorf("too large output provided. got %d, but should be < %d", len(comp), len(data)-len(data)>>enc.WantLogLess))
		}

		remain = comp
		if !reUsed {
			dec, remain, err = ReadTable(comp, dec)
			if err != nil {
				panic(err)
			}
		}
		out, err = dec.Decompress1X(remain)
		if err != nil {
			t.Error(err)
		}
		if !bytes.Equal(out, data) {
			t.Error("decompression 1x with reuse mismatch")
		}
		return 1
	}
	for _, test := range testfiles {
		t.Run(test.name, func(t *testing.T) {
			buf0, err := test.fn()
			if err != nil {
				t.Fatal(err)
			}
			testInput(t, buf0)
		})
	}
	for _, test := range testfilesExtended {
		t.Run(test.name, func(t *testing.T) {
			buf0, err := test.fn()
			if err != nil {
				t.Fatal(err)
			}
			testInput(t, buf0)
		})
	}
}

func TestCompress1X(t *testing.T) {
	for _, test := range testfiles {
		t.Run(test.name, func(t *testing.T) {
			var s Scratch
			buf0, err := test.fn()
			if err != nil {
				t.Fatal(err)
			}
			if len(buf0) > BlockSizeMax {
				buf0 = buf0[:BlockSizeMax]
			}
			tbSz, dSz, reSz, _ := EstimateSizes(buf0, &s)
			b, re, err := Compress1X(buf0, &s)
			if err != test.err1X {
				t.Errorf("want error %v (%T), got %v (%T)", test.err1X, test.err1X, err, err)
			}
			if err != nil {
				t.Log(test.name, err.Error())
				return
			}
			if b == nil {
				t.Error("got no output")
				return
			}
			min := s.minSize(len(buf0))
			if len(s.OutData) < min {
				t.Errorf("output data length (%d) below shannon limit (%d)", len(s.OutData), min)
			}
			if len(s.OutTable) == 0 {
				t.Error("got no table definition")
			}
			if re {
				t.Error("claimed to have re-used.")
			}
			if len(s.OutData) == 0 {
				t.Error("got no data output")
			}
			t.Logf("Estimate: table %d, got %d, data %d, got %d, reuse: %d", tbSz, len(s.OutTable), dSz, len(s.OutData), reSz)
			t.Logf("%s: %d -> %d bytes (%.2f:1) re:%t (table: %d bytes)", test.name, len(buf0), len(b), float64(len(buf0))/float64(len(b)), re, len(s.OutTable))
			s.Out = nil
			bRe, _, err := Compress1X(b, &s)
			if err == nil {
				t.Log("Could re-compress to", len(bRe))
			}
		})
	}
}

func TestCompress1XMustReuse(t *testing.T) {
	for _, test := range testfiles {
		t.Run(test.name, func(t *testing.T) {
			var s Scratch
			buf0, err := test.fn()
			if err != nil {
				t.Fatal(err)
			}
			if len(buf0) > BlockSizeMax {
				buf0 = buf0[:BlockSizeMax]
			}
			b, re, err := Compress1X(buf0, &s)
			if err != test.err1X {
				t.Errorf("want error %v (%T), got %v (%T)", test.err1X, test.err1X, err, err)
			}
			if err != nil {
				t.Log(test.name, err.Error())
				return
			}
			if b == nil {
				t.Error("got no output")
				return
			}

			min := s.minSize(len(buf0))
			if len(s.OutData) < min {
				t.Errorf("output data length (%d) below shannon limit (%d)", len(s.OutData), min)
			}
			if len(s.OutTable) == 0 {
				t.Error("got no table definition")
			}
			if re {
				t.Error("claimed to have re-used.")
			}
			if len(s.OutData) == 0 {
				t.Error("got no data output")
			}
			t.Logf("%s: %d -> %d bytes (%.2f:1) re:%t (table: %d bytes)", test.name, len(buf0), len(b), float64(len(buf0))/float64(len(b)), re, len(s.OutTable))
			table := s.OutTable
			prevTable := s.prevTable
			for i, v := range prevTable {
				// Clear unused sections for comparison
				if v.nBits == 0 {
					prevTable[i].val = 0
				}
			}
			b = s.OutData
			actl := s.actualTableLog

			// Use only the table data to recompress.
			s = Scratch{}
			s2 := &s
			s.Reuse = ReusePolicyMust
			s2, _, err = ReadTable(table, s2)
			if err != nil {
				t.Error("Could not read table", err)
				return
			}
			if !reflect.DeepEqual(prevTable, s2.prevTable) {
				t.Errorf("prevtable mismatch.\ngot %v\nwant %v", s2.prevTable, prevTable)
			}
			if actl != s.actualTableLog {
				t.Errorf("tablelog mismatch, want %d, got %d", actl, s.actualTableLog)
			}
			b2, reused, err := Compress1X(buf0, s2)
			if err != nil {
				t.Error("Could not re-compress with prev table", err)
			}
			if !reused {
				t.Error("didn't reuse...")
				return
			}
			if len(b2) != len(b) {
				t.Errorf("recompressed to different size, want %d, got %d", len(b), len(b2))
				return
			}

			if !bytes.Equal(b, b2) {
				for i := range b {
					if b[i] != b2[i] {
						t.Errorf("recompressed to different output. First mismatch at byte %d, (want %x != got %x)", i, b[i], b2[i])
						return
					}
				}
			}
		})
	}
}

func TestCompress4X(t *testing.T) {
	for _, test := range testfiles {
		t.Run(test.name, func(t *testing.T) {
			var s Scratch
			buf0, err := test.fn()
			if err != nil {
				t.Fatal(err)
			}
			if len(buf0) > BlockSizeMax {
				buf0 = buf0[:BlockSizeMax]
			}
			b, re, err := Compress4X(buf0, &s)
			if err != test.err4X {
				t.Errorf("want error %v (%T), got %v (%T)", test.err1X, test.err4X, err, err)
			}
			if err != nil {
				t.Log(test.name, err.Error())
				return
			}
			if b == nil {
				t.Error("got no output")
				return
			}
			if len(s.OutTable) == 0 {
				t.Error("got no table definition")
			}
			if re {
				t.Error("claimed to have re-used.")
			}
			if len(s.OutData) == 0 {
				t.Error("got no data output")
			}

			t.Logf("%s: %d -> %d bytes (%.2f:1) %t (table: %d bytes)", test.name, len(buf0), len(b), float64(len(buf0))/float64(len(b)), re, len(s.OutTable))
		})
	}
}

func TestCompress4XReuse(t *testing.T) {
	rng := rand.NewSource(0x1337)
	var s Scratch
	s.Reuse = ReusePolicyAllow
	for i := range 255 {
		if testing.Short() && i > 10 {
			break
		}
		t.Run(fmt.Sprint("test-", i), func(t *testing.T) {
			buf0 := make([]byte, BlockSizeMax)
			for j := range buf0 {
				buf0[j] = byte(int64(i) + (rng.Int63() & 3))
			}
			tbSz, dSz, reSz, _ := EstimateSizes(buf0, &s)
			b, re, err := Compress4X(buf0, &s)
			if err != nil {
				t.Fatal(err)
			}
			if b == nil {
				t.Error("got no output")
				return
			}
			if len(s.OutData) == 0 {
				t.Error("got no data output")
			}
			if re {
				t.Error("claimed to have re-used. Unlikely.")
			}
			t.Logf("Estimate: table %d, got %d, data %d, got %d, reuse: %d", tbSz, len(s.OutTable), dSz, len(s.OutData), reSz)
			t.Logf("%s: %d -> %d bytes (%.2f:1) %t (table: %d bytes)", t.Name(), len(buf0), len(b), float64(len(buf0))/float64(len(b)), re, len(s.OutTable))
		})
	}
}

func TestCompress4XReuseActually(t *testing.T) {
	rng := rand.NewSource(0x1337)
	var s Scratch
	s.Reuse = ReusePolicyAllow
	for i := range 255 {
		if testing.Short() && i > 10 {
			break
		}
		t.Run(fmt.Sprint("test-", i), func(t *testing.T) {
			buf0 := make([]byte, BlockSizeMax)
			for j := range buf0 {
				buf0[j] = byte(rng.Int63() & 7)
			}

			tbSz, dSz, reSz, _ := EstimateSizes(buf0, &s)
			b, re, err := Compress4X(buf0, &s)
			if err != nil {
				t.Fatal(err)
			}
			if b == nil {
				t.Error("got no output")
				return
			}
			if len(s.OutData) == 0 {
				t.Error("got no data output")
			}
			if re && i == 0 {
				t.Error("Claimed to have re-used on first loop.")
			}
			if !re && i > 0 {
				t.Error("Expected table to be reused")
			}
			t.Logf("Estimate: table %d, got %d, data %d, got %d, reuse: %d", tbSz, len(s.OutTable), dSz, len(s.OutData), reSz)
			t.Logf("%s: %d -> %d bytes (%.2f:1) %t (table: %d bytes)", t.Name(), len(buf0), len(b), float64(len(buf0))/float64(len(b)), re, len(s.OutTable))
		})
	}
}
func TestCompress1XReuse(t *testing.T) {
	for _, test := range testfiles {
		t.Run(test.name, func(t *testing.T) {
			var s Scratch
			buf0, err := test.fn()
			if err != nil {
				t.Fatal(err)
			}
			if len(buf0) > BlockSizeMax {
				buf0 = buf0[:BlockSizeMax]
			}
			b, _, err := Compress1X(buf0, &s)
			if err != test.err1X {
				t.Errorf("want error %v (%T), got %v (%T)", test.err1X, test.err1X, err, err)
			}
			if err != nil {
				t.Log(test.name, err.Error())
				return
			}
			if b == nil {
				t.Error("got no output")
				return
			}
			firstData := len(s.OutData)
			s.Reuse = ReusePolicyAllow
			tbSz, dSz, reSz, _ := EstimateSizes(buf0, &s)
			b, re, err := Compress1X(buf0, &s)
			if err != nil {
				t.Errorf("got secondary error %v (%T)", err, err)
				return
			}
			if !re {
				t.Error("Didn't re-use even if data was the same")
			}
			if len(s.OutTable) != 0 {
				t.Error("got table definition, don't want any")
			}
			if len(s.OutData) == 0 {
				t.Error("got no data output")
			}
			if len(b) != firstData {
				t.Errorf("data length did not match first: %d, second:%d", firstData, len(b))
			}
			t.Logf("Estimate: table %d, got %d, data %d, got %d, reuse: %d", tbSz, len(s.OutTable), dSz, len(s.OutData), reSz)
			t.Logf("%s: %d -> %d bytes (%.2f:1) %t", test.name, len(buf0), len(b), float64(len(buf0))/float64(len(b)), re)
		})
	}
}

func TestCompress1XReuseCountsTable(t *testing.T) {
	rng := rand.New(rand.NewSource(1))
	letters := func(n, skew int) []byte {
		b := make([]byte, n)
		for i := range b {
			b[i] = 'a' + byte(rng.Intn(26))
			if rng.Intn(skew) == 0 {
				b[i] = 'a' + byte(rng.Intn(4))
			}
		}
		return b
	}
	prev := letters(4096, 1000)
	smaller := 0
	for i := range 100 {
		in := letters(200, 3)
		size := func(p ReusePolicy) int {
			// The comparison must also use a table from the depth search.
			s := Scratch{OptimalDepth: i%2 == 1}
			if _, _, err := Compress1X(prev, &s); err != nil {
				t.Fatal(err)
			}
			s.Reuse = p
			out, _, err := Compress1X(in, &s)
			if err != nil {
				t.Fatal(i, p, err)
			}
			return len(out)
		}
		reused, fresh, got := size(ReusePolicyPrefer), size(ReusePolicyNone), size(ReusePolicyAllow)
		if got > min(reused, fresh) {
			t.Fatalf("%d: got %d bytes, reusing gives %d and a new table %d", i, got, reused, fresh)
		}
		if reused < fresh {
			smaller++
		}
	}
	if smaller == 0 {
		t.Fatal("reusing never wins; the test needs other input")
	}
}

func TestCompressReuseMargin(t *testing.T) {
	rng := rand.New(rand.NewSource(1))
	letters := func(n, skew int) []byte {
		b := make([]byte, n)
		for i := range b {
			b[i] = 'a' + byte(rng.Intn(26))
			if rng.Intn(skew) == 0 {
				b[i] = 'a' + byte(rng.Intn(4))
			}
		}
		return b
	}
	prev := letters(4096, 1000)
	for _, tc := range []struct {
		name string
		in   []byte
		comp func([]byte, *Scratch) ([]byte, bool, error)
	}{
		{"1X", letters(1000, 2), Compress1X},
		{"4X", letters(4000, 3), Compress4X},
	} {
		for _, wll := range []uint8{0, 4} {
			t.Run(fmt.Sprintf("%s/wll%d", tc.name, wll), func(t *testing.T) {
				size := func(p ReusePolicy, margin int) (int, bool) {
					s := Scratch{WantLogLess: wll}
					if _, _, err := tc.comp(prev, &s); err != nil {
						t.Fatal(err)
					}
					s.Reuse, s.ReuseMargin = p, margin
					out, reused, err := tc.comp(tc.in, &s)
					if err != nil {
						t.Fatal(p, margin, err)
					}
					return len(out), reused
				}
				reused, _ := size(ReusePolicyMust, 0)
				fresh, _ := size(ReusePolicyNone, 0)
				gain := reused - fresh
				if gain < 32 {
					t.Fatalf("a new table saves %d bytes; the test needs other input", gain)
				}
				// The choice uses size estimates, which are a few bytes off.
				for _, c := range []struct {
					margin int
					reuse  bool
				}{
					{0, false},
					{gain - 16, false},
					{gain + 16, true},
					// Reuse would come within the margin of the size limit.
					{len(tc.in), false},
				} {
					if _, got := size(ReusePolicyAllow, c.margin); got != c.reuse {
						t.Errorf("margin %d, gain %d: reused %v, want %v", c.margin, gain, got, c.reuse)
					}
				}
			})
		}
	}

	// A margin too large to apply is ignored.
	t.Run("max", func(t *testing.T) {
		in := bytes.Repeat([]byte("ab"), 2048)
		var s Scratch
		if _, _, err := Compress1X(in, &s); err != nil {
			t.Fatal(err)
		}
		s.Reuse, s.ReuseMargin = ReusePolicyAllow, math.MaxInt
		if _, reused, err := Compress1X(in, &s); err != nil || !reused {
			t.Fatalf("reused %v, err %v", reused, err)
		}
	})

	// From 128 KiB, a 4X stream reusing a poor table could outgrow its 16-bit
	// size, so the margin doesn't apply.
	t.Run("4X/large", func(t *testing.T) {
		prev := make([]byte, 131071)
		for v := 1; v <= 128; v++ {
			prev = append(prev, bytes.Repeat([]byte{byte(v)}, 1024)...)
		}
		in := append(bytes.Repeat([]byte{1}, 65536), make([]byte, 196607)...)
		var s Scratch
		if _, _, err := Compress1X(prev, &s); err != nil {
			t.Fatal(err)
		}
		s.Reuse, s.ReuseMargin = ReusePolicyAllow, 60000
		if _, reused, err := Compress4X(in, &s); err != nil || reused {
			t.Fatalf("reused %v, err %v", reused, err)
		}
	})

	// Here reuse is estimated just under the limit, but the 4X jump table
	// and stream ends take it over, while a new table stays under.
	t.Run("4X/limit", func(t *testing.T) {
		rng := rand.New(rand.NewSource(1755))
		k := 150 + rng.Intn(60)
		gen := func(n, skew int) []byte {
			b := make([]byte, n)
			for i := range b {
				b[i] = byte(rng.Intn(k))
				if rng.Intn(skew) == 0 {
					b[i] = byte(rng.Intn(8))
				}
			}
			return b
		}
		prev := gen(4096, 2+rng.Intn(30))
		in := gen(1024+rng.Intn(2048), 2+rng.Intn(30))
		for _, p := range []ReusePolicy{ReusePolicyNone, ReusePolicyAllow} {
			s := Scratch{WantLogLess: 4}
			if _, _, err := Compress4X(prev, &s); err != nil {
				t.Fatal(err)
			}
			s.Reuse, s.ReuseMargin = p, 8
			if _, _, err := Compress4X(in, &s); err != nil {
				t.Fatalf("policy %d: %v", p, err)
			}
		}
	})
}

func TestCompressPreferFallback(t *testing.T) {
	// The previous table has long codes for 1-4, so reusing it is rejected
	// and a new table must be used.
	prev := []byte(strings.Repeat("the quick brown fox jumps over the lazy dog ", 100) + "\x01\x02\x03\x04")
	rng := rand.New(rand.NewSource(1))
	in := make([]byte, 2000)
	for i := range in {
		in[i] = 1 + byte(rng.Intn(4))
	}
	for _, tc := range []struct {
		name string
		comp func([]byte, *Scratch) ([]byte, bool, error)
		dec  func(*Scratch, []byte, int) ([]byte, error)
		in   []byte
	}{
		{"1X", Compress1X, func(s *Scratch, b []byte, _ int) ([]byte, error) { return s.Decompress1X(b) }, in[:500]},
		{"4X", Compress4X, (*Scratch).Decompress4X, in},
	} {
		t.Run(tc.name, func(t *testing.T) {
			var s Scratch
			if _, _, err := tc.comp(prev, &s); err != nil {
				t.Fatal(err)
			}
			s.Reuse = ReusePolicyPrefer
			out, reUsed, err := tc.comp(tc.in, &s)
			if err != nil {
				t.Fatal(err)
			}
			if reUsed {
				t.Fatal("reused a table with long codes")
			}
			dt, rem, err := ReadTable(out, nil)
			if err != nil {
				t.Fatal(err)
			}
			got, err := tc.dec(dt, rem, len(tc.in))
			if err != nil {
				t.Fatal(err)
			}
			if !bytes.Equal(got, tc.in) {
				t.Fatal("output mismatch")
			}
		})
	}
}

func TestCompressOptimalDepth(t *testing.T) {
	var inputs [][]byte
	for _, test := range testfiles {
		b, err := test.fn()
		if err != nil {
			t.Fatal(err)
		}
		inputs = append(inputs, b)
	}
	for _, test := range testfilesExtended {
		b, _ := test.fn()
		inputs = append(inputs, b)
	}
	smaller := 0
	for _, four := range []bool{false, true} {
		comp, streams := Compress1X, 1
		if four {
			comp, streams = Compress4X, 4
		}
		// est is the table plus estimated data, which the search minimises.
		run := func(in []byte, wll uint8, opt bool) (out []byte, est int, err error) {
			s := Scratch{WantLogLess: wll, OptimalDepth: opt}
			out, _, err = comp(in, &s)
			if err == nil {
				est = len(s.OutTable) + s.prevTable.estimateSize(s.count[:s.symbolLen])
			}
			return out, est, err
		}
		for i, in := range inputs {
			in = in[:min(len(in), BlockSizeMax)]
			for _, wll := range []uint8{0, 4} {
				def, defEst, defErr := run(in, wll, false)
				out, est, err := run(in, wll, true)
				if err != nil {
					if defErr == nil {
						t.Fatalf("four=%v input %d: %v, but works without OptimalDepth", four, i, err)
					}
					continue
				}
				if defErr == nil {
					// The padding of each stream isn't in the estimate.
					if est > defEst || len(out) > len(def)+streams {
						t.Fatalf("four=%v input %d: %d bytes (est %d), %d without OptimalDepth (est %d)", four, i, len(out), est, len(def), defEst)
					}
					if len(out) < len(def) {
						smaller++
					}
				}
				dec, rem, err := ReadTable(out, nil)
				if err != nil {
					t.Fatal(err)
				}
				var got []byte
				if four {
					got, err = dec.Decompress4X(rem, len(in))
				} else {
					got, err = dec.Decompress1X(rem)
				}
				if err != nil {
					t.Fatal(err)
				}
				if !bytes.Equal(got, in) {
					t.Fatalf("four=%v input %d: output mismatch", four, i)
				}
			}
		}
	}
	if smaller == 0 {
		t.Fatal("OptimalDepth never helps; the test needs other input")
	}
	t.Log(smaller, "smaller outputs")
}

func TestTableBits(t *testing.T) {
	// A 1X stream is the codes plus an end mark, padded to a byte.
	checkBits := func(t *testing.T, in, data []byte, bits *[256]uint8) {
		t.Helper()
		total := 0
		for _, c := range in {
			if bits[c] == 0 {
				t.Fatalf("symbol %d has no code", c)
			}
			total += int(bits[c])
		}
		if want := (total + 8) / 8; len(data) != want {
			t.Fatalf("data is %d bytes, the code lengths give %d", len(data), want)
		}
	}
	var bits, got [256]uint8
	tested := 0
	for _, test := range testfiles {
		t.Run(test.name, func(t *testing.T) {
			in, err := test.fn()
			if err != nil {
				t.Fatal(err)
			}
			in = in[:min(len(in), BlockSizeMax)]
			var s Scratch
			if s.TableBits(&bits) {
				t.Fatal("table without compressing")
			}
			if _, _, err := Compress1X(in, &s); err != nil {
				return
			}
			if !s.TableBits(&bits) {
				t.Fatal("no table after compressing")
			}
			checkBits(t, in, s.OutData, &bits)

			// The same table from ReadTable and TransferCTable, used to
			// compress other data.
			dec, _, err := ReadTable(s.OutTable, nil)
			if err != nil {
				t.Fatal(err)
			}
			var tr Scratch
			tr.TransferCTable(&s)
			for _, s2 := range []*Scratch{dec, &tr} {
				if !s2.TableBits(&got) || got != bits {
					t.Fatalf("got %v, want %v", got, bits)
				}
				s2.Reuse = ReusePolicyMust
				in2 := in[len(in)/3:]
				if _, _, err := Compress1X(in2, s2); err != nil {
					t.Fatal(err)
				}
				checkBits(t, in2, s2.OutData, &bits)
			}
			s.Reuse = ReusePolicyNone
			if s.TableBits(&got) || got != [256]uint8{} {
				t.Fatal("table with ReusePolicyNone")
			}
			tested++
		})
	}
	if tested < 5 {
		t.Fatalf("only %d inputs tested", tested)
	}
}

func TestRestorePrevTable(t *testing.T) {
	// The text's table has long codes for 1-4, so other gets a new table,
	// also with ReusePolicyPrefer.
	text := []byte(strings.Repeat("the quick brown fox jumps over the lazy dog ", 100) + "\x01\x02\x03\x04")
	rng := rand.New(rand.NewSource(1))
	other := make([]byte, 2000)
	for i := range other {
		other[i] = 1 + byte(rng.Intn(4))
	}
	for _, tc := range []struct {
		name string
		comp func([]byte, *Scratch) ([]byte, bool, error)
		dec  func(*Scratch, []byte, int) ([]byte, error)
	}{
		{"1X", Compress1X, func(s *Scratch, b []byte, _ int) ([]byte, error) { return s.Decompress1X(b) }},
		{"4X", Compress4X, (*Scratch).Decompress4X},
	} {
		t.Run(tc.name, func(t *testing.T) {
			var s Scratch
			var bits, decBits [256]uint8
			comp := func(in []byte, p ReusePolicy) ([]byte, bool, error) {
				s.Reuse = p
				return tc.comp(in, &s)
			}
			// write compresses in with a new table and returns its decoder.
			write := func(in []byte) *Scratch {
				t.Helper()
				out, _, err := comp(in, ReusePolicyNone)
				if err != nil {
					t.Fatal(err)
				}
				dec, _, err := ReadTable(out, nil)
				if err != nil {
					t.Fatal(err)
				}
				dec.TableBits(&decBits)
				return dec
			}

			// Without a table before, there is none after.
			if _, _, err := comp(other, ReusePolicyAllow); err != nil {
				t.Fatal(err)
			}
			if s.RestorePrevTable() || s.RestorePrevTable() {
				t.Fatal("restored a table on a new Scratch")
			}
			if _, _, err := comp(text, ReusePolicyMust); err != ErrIncompressible {
				t.Fatal("reused after restoring no table:", err)
			}

			for _, p := range []ReusePolicy{ReusePolicyNone, ReusePolicyAllow, ReusePolicyPrefer} {
				dec := write(text)
				if _, reused, err := comp(other, p); err != nil || reused {
					t.Fatalf("policy %d: no new table: %v", p, err)
				}
				ok := s.RestorePrevTable()
				if ok2 := s.RestorePrevTable(); ok != ok2 || ok != (p != ReusePolicyNone) {
					t.Fatalf("policy %d: restored %v, then %v", p, ok, ok2)
				}
				if !ok {
					continue
				}
				if !s.TableBits(&bits) || bits != decBits {
					t.Fatalf("policy %d: restored another table", p)
				}
				in := text[:1000]
				out, reused, err := comp(in, ReusePolicyMust)
				if err != nil || !reused {
					t.Fatalf("policy %d: no reuse: %v", p, err)
				}
				got, err := tc.dec(dec, out, len(in))
				if err != nil {
					t.Fatal(err)
				}
				if !bytes.Equal(got, in) {
					t.Fatalf("policy %d: output mismatch", p)
				}
			}

			// Calls that reuse the table or fail leave nothing to restore,
			// also after a new table that was used.
			for _, in := range [][]byte{other, make([]byte, 100), make([]byte, BlockSizeMax+1)} {
				write(other)
				comp(in, ReusePolicyAllow)
				if !s.RestorePrevTable() || !s.TableBits(&bits) || bits != decBits {
					t.Fatalf("%d bytes: restore changed the table", len(in))
				}
			}
		})
	}
}

func TestMinTableSize(t *testing.T) {
	rng := rand.New(rand.NewSource(1))
	var s Scratch
	tested := 0
	for i := range 20000 {
		// Use `used` of the first `symbols` values, including the last,
		// with a random skew.
		symbols := 2 + rng.Intn(maxSymbolValue)
		used := 2 + rng.Intn(symbols-1)
		vals := rng.Perm(symbols - 1)[:used-1]
		vals = append(vals, symbols-1)
		skew := 2 * rng.Float64()
		cum := make([]float64, used)
		sum := 0.0
		for j := range cum {
			sum += math.Pow(float64(j+1), -skew)
			cum[j] = sum
		}
		in := make([]byte, used+rng.Intn([]int{16, 128, 1024, 8192}[i%4]))
		for j := range in {
			k := j
			if k >= used {
				k, _ = slices.BinarySearch(cum, rng.Float64()*sum)
			}
			in[j] = byte(vals[k])
		}
		s.Reuse = ReusePolicyNone
		if _, _, err := Compress1X(in, &s); err != nil {
			continue
		}
		tested++
		lb := s.minNewSize(len(in))
		if got := len(s.OutTable) + s.prevTable.estimateSize(s.count[:s.symbolLen]); lb > got {
			t.Fatalf("%d: lower bound %d > size %d, %d of %d symbols", i, lb, got, used, symbols)
		}
		// The fixed-point entropy may be lower than minSize by rounding, and
		// by up to 0.006 bits per count for counts above 512.
		if ent := lb - s.minTableSize(used-1); ent > s.minSize(len(in)) || ent < s.minSize(len(in))-1-len(in)/1024 {
			t.Fatalf("%d: entropy %d, want %d", i, ent, s.minSize(len(in)))
		}
	}
	if tested < 10000 {
		t.Fatalf("only %d of the inputs were compressed", tested)
	}
}

func TestLog2Bounds(t *testing.T) {
	for v := uint32(1); v <= BlockSizeMax; v++ {
		lo, hi := log2Bounds(v)
		if f := math.Log2(float64(v)) * (1 << 16); float64(lo) > f || float64(hi) < f {
			t.Fatalf("log2(%d) = %f, bounds %d, %d", v, f, lo, hi)
		}
	}
}

func BenchmarkDeflate(b *testing.B) {
	for _, tt := range testfiles {
		test := tt
		if test.err1X != nil {
			continue
		}
		b.Run(test.name, func(b *testing.B) {
			dec, err := flate.NewWriter(io.Discard, flate.HuffmanOnly)
			if err != nil {
				b.Fatal(err)
			}
			if test.err1X != nil {
				b.Skip("skipping")
			}
			buf0, err := test.fn()
			if err != nil {
				b.Fatal(err)
			}
			if len(buf0) > BlockSizeMax {
				buf0 = buf0[:BlockSizeMax]
			}
			b.ResetTimer()
			b.ReportAllocs()
			b.SetBytes(int64(len(buf0)))
			for i := 0; i < b.N; i++ {
				dec.Reset(io.Discard)
				n, err := dec.Write(buf0)
				if err != nil {
					b.Fatal(err)
				}
				if n != len(buf0) {
					b.Fatal("mismatch", n, len(buf0))
				}
				dec.Close()
			}
		})
	}
}

func BenchmarkCompress1XReuseNone(b *testing.B) {
	for _, tt := range testfiles {
		test := tt
		if test.err1X != nil {
			continue
		}
		b.Run(test.name, func(b *testing.B) {
			var s Scratch
			s.Reuse = ReusePolicyNone
			buf0, err := test.fn()
			if err != nil {
				b.Fatal(err)
			}
			if len(buf0) > BlockSizeMax {
				buf0 = buf0[:BlockSizeMax]
			}
			_, _, err = Compress1X(buf0, &s)
			if err != test.err1X {
				b.Fatal("unexpected error:", err)
			}
			b.ResetTimer()
			b.ReportAllocs()
			b.SetBytes(int64(len(buf0)))
			for i := 0; i < b.N; i++ {
				_, re, _ := Compress1X(buf0, &s)
				if re {
					b.Fatal("reused")
				}
			}
		})
	}
}

func BenchmarkCompress1XReuseAllow(b *testing.B) {
	for _, tt := range testfiles {
		test := tt
		if test.err1X != nil {
			continue
		}
		b.Run(test.name, func(b *testing.B) {
			var s Scratch
			s.Reuse = ReusePolicyAllow
			buf0, err := test.fn()
			if err != nil {
				b.Fatal(err)
			}
			if len(buf0) > BlockSizeMax {
				buf0 = buf0[:BlockSizeMax]
			}
			_, _, err = Compress1X(buf0, &s)
			if err != test.err1X {
				b.Fatal("unexpected error:", err)
			}
			b.ResetTimer()
			b.ReportAllocs()
			b.SetBytes(int64(len(buf0)))
			for i := 0; i < b.N; i++ {
				_, re, _ := Compress1X(buf0, &s)
				if !re {
					b.Fatal("not reused")
				}
			}
		})
	}
}

func BenchmarkCompress1XReusePrefer(b *testing.B) {
	for _, tt := range testfiles {
		test := tt
		if test.err1X != nil {
			continue
		}
		b.Run(test.name, func(b *testing.B) {
			var s Scratch
			s.Reuse = ReusePolicyPrefer
			buf0, err := test.fn()
			if err != nil {
				b.Fatal(err)
			}
			if len(buf0) > BlockSizeMax {
				buf0 = buf0[:BlockSizeMax]
			}
			_, _, err = Compress1X(buf0, &s)
			if err != test.err1X {
				b.Fatal("unexpected error:", err)
			}
			b.ResetTimer()
			b.ReportAllocs()
			b.SetBytes(int64(len(buf0)))
			for i := 0; i < b.N; i++ {
				_, re, _ := Compress1X(buf0, &s)
				if !re {
					b.Fatal("not reused")
				}
			}
		})
	}
}

func BenchmarkCompress4XReuseNone(b *testing.B) {
	for _, tt := range testfiles {
		test := tt
		if test.err4X != nil {
			continue
		}
		b.Run(test.name, func(b *testing.B) {
			var s Scratch
			s.Reuse = ReusePolicyNone
			buf0, err := test.fn()
			if err != nil {
				b.Fatal(err)
			}
			if len(buf0) > BlockSizeMax {
				buf0 = buf0[:BlockSizeMax]
			}
			_, _, err = Compress4X(buf0, &s)
			if err != test.err1X {
				b.Fatal("unexpected error:", err)
			}
			b.ResetTimer()
			b.ReportAllocs()
			b.SetBytes(int64(len(buf0)))
			for i := 0; i < b.N; i++ {
				_, re, _ := Compress4X(buf0, &s)
				if re {
					b.Fatal("reused")
				}
			}
		})
	}
}

func BenchmarkCompress4XReuseAllow(b *testing.B) {
	for _, tt := range testfiles {
		test := tt
		if test.err4X != nil {
			continue
		}
		b.Run(test.name, func(b *testing.B) {
			var s Scratch
			s.Reuse = ReusePolicyAllow
			buf0, err := test.fn()
			if err != nil {
				b.Fatal(err)
			}
			if len(buf0) > BlockSizeMax {
				buf0 = buf0[:BlockSizeMax]
			}
			_, _, err = Compress4X(buf0, &s)
			if err != test.err1X {
				b.Fatal("unexpected error:", err)
			}
			b.ResetTimer()
			b.ReportAllocs()
			b.SetBytes(int64(len(buf0)))
			for i := 0; i < b.N; i++ {
				_, re, _ := Compress4X(buf0, &s)
				if !re {
					b.Fatal("not reused")
				}
			}
		})
	}
}

func BenchmarkCompress4XReusePrefer(b *testing.B) {
	for _, tt := range testfiles {
		test := tt
		if test.err4X != nil {
			continue
		}
		b.Run(test.name, func(b *testing.B) {
			var s Scratch
			s.Reuse = ReusePolicyPrefer
			buf0, err := test.fn()
			if err != nil {
				b.Fatal(err)
			}
			if len(buf0) > BlockSizeMax {
				buf0 = buf0[:BlockSizeMax]
			}
			_, _, err = Compress4X(buf0, &s)
			if err != test.err4X {
				b.Fatal("unexpected error:", err)
			}
			b.ResetTimer()
			b.ReportAllocs()
			b.SetBytes(int64(len(buf0)))
			for i := 0; i < b.N; i++ {
				_, re, _ := Compress4X(buf0, &s)
				if !re {
					b.Fatal("not reused")
				}
			}
		})
	}
}

func BenchmarkCompress1XSizes(b *testing.B) {
	test := testfiles[0]
	sizes := []int{1e2, 2e2, 5e2, 1e3, 5e3, 1e4, 5e4}
	for _, size := range sizes {
		b.Run(test.name+"-"+fmt.Sprint(size), func(b *testing.B) {
			var s Scratch
			s.Reuse = ReusePolicyNone
			buf0, err := test.fn()
			if err != nil {
				b.Fatal(err)
			}
			buf0 = buf0[:size]
			_, _, err = Compress1X(buf0, &s)
			if err != test.err1X {
				b.Fatal("unexpected error:", err)
			}
			//b.Log("Size:", len(o))
			b.ResetTimer()
			b.ReportAllocs()
			b.SetBytes(int64(len(buf0)))
			for i := 0; i < b.N; i++ {
				_, re, _ := Compress1X(buf0, &s)
				if re {
					b.Fatal("reused")
				}
			}
		})
	}
}

func BenchmarkCompress4XSizes(b *testing.B) {
	test := testfiles[0]
	sizes := []int{1e2, 2e2, 5e2, 1e3, 5e3, 1e4, 5e4}
	for _, size := range sizes {
		b.Run(test.name+"-"+fmt.Sprint(size), func(b *testing.B) {
			var s Scratch
			s.Reuse = ReusePolicyNone
			buf0, err := test.fn()
			if err != nil {
				b.Fatal(err)
			}
			buf0 = buf0[:size]
			_, _, err = Compress4X(buf0, &s)
			if err != test.err1X {
				b.Fatal("unexpected error:", err)
			}
			//b.Log("Size:", len(o))
			b.ResetTimer()
			b.ReportAllocs()
			b.SetBytes(int64(len(buf0)))
			for i := 0; i < b.N; i++ {
				_, re, _ := Compress4X(buf0, &s)
				if re {
					b.Fatal("reused")
				}
			}
		})
	}
}
