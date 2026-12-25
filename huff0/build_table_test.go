package huff0

import (
	"bytes"
	"errors"
	"math"
	"math/rand"
	"testing"
)

func TestBuildCTableSimple(t *testing.T) {
	var count [256]uint32
	count['a'] = 60
	count['b'] = 30
	count['c'] = 10
	var s Scratch
	if err := s.BuildCTable(&count); err != nil {
		t.Fatalf("BuildCTable: %v", err)
	}
	if len(s.prevTable) < 4 {
		t.Fatalf("prevTable too short: %d", len(s.prevTable))
	}
	if s.prevTable['a'].nBits == 0 || s.prevTable['b'].nBits == 0 || s.prevTable['c'].nBits == 0 {
		t.Fatalf("expected non-zero nBits for active symbols")
	}
	// Symbols below the active set are zero in the trimmed prevTable.
	if s.prevTable[0].nBits != 0 {
		t.Fatalf("expected zero nBits for unused symbol 0")
	}
}

func TestBuildCTableEmpty(t *testing.T) {
	var count [256]uint32
	var s Scratch
	if err := s.BuildCTable(&count); err == nil {
		t.Fatalf("expected error for empty histogram")
	}
}

// TestBuildCTableOversizedTotal exercises histograms that sum to more than
// huff0's internal BlockSizeMax — the case that arises when summing the
// per-block histograms of a multi-block bitmap. Without scaling, huffSort
// places nodes at out-of-range rank indices and buildCTable panics on a
// negative index.
func TestBuildCTableOversizedTotal(t *testing.T) {
	var count [256]uint32
	// 4 MB of one dominant symbol, plus a handful of rare singletons.
	count[0] = 4 << 20
	count[1] = 2
	count[2] = 1
	count[128] = 1
	count[255] = 3
	var s Scratch
	if err := s.BuildCTable(&count); err != nil {
		t.Fatalf("BuildCTable: %v", err)
	}
	if len(s.prevTable) == 0 {
		t.Fatalf("prevTable not installed")
	}
	// Every originally non-zero symbol must be representable.
	for i, v := range count {
		if v == 0 {
			continue
		}
		if i >= len(s.prevTable) || s.prevTable[i].nBits == 0 {
			t.Fatalf("symbol %d lost during scaling", i)
		}
	}
}

func TestBuildCTableNilCount(t *testing.T) {
	var s Scratch
	if err := s.BuildCTable(nil); err == nil {
		t.Fatalf("expected error for nil count")
	}
}

func TestEstimateSizeAndCanUseTableNilHist(t *testing.T) {
	var count [256]uint32
	count['a'] = 10
	count['b'] = 5
	var s Scratch
	if err := s.BuildCTable(&count); err != nil {
		t.Fatalf("BuildCTable: %v", err)
	}
	if got := s.EstimateSize(nil); got != -1 {
		t.Fatalf("EstimateSize(nil) = %d, want -1", got)
	}
	if s.CanUseTable(nil) {
		t.Fatalf("CanUseTable(nil) = true, want false")
	}
	// Also exercise the nil-receiver and unloaded-table paths so the guards
	// behave even before BuildCTable has installed prevTable.
	var empty Scratch
	if got := empty.EstimateSize(&count); got != -1 {
		t.Fatalf("EstimateSize on empty Scratch = %d, want -1", got)
	}
	if empty.CanUseTable(&count) {
		t.Fatalf("CanUseTable on empty Scratch = true, want false")
	}
}

func TestBuildCTableSingleSymbol(t *testing.T) {
	var count [256]uint32
	count[42] = 100
	var s Scratch
	if err := s.BuildCTable(&count); !errors.Is(err, ErrUseRLE) {
		t.Fatalf("expected ErrUseRLE, got %v", err)
	}
}

func TestBuildCTableEstimateAndCanUse(t *testing.T) {
	var count [256]uint32
	for i := range 32 {
		count[i] = uint32(32 - i) // skewed
	}
	var s Scratch
	if err := s.BuildCTable(&count); err != nil {
		t.Fatalf("BuildCTable: %v", err)
	}
	if !s.CanUseTable(&count) {
		t.Fatalf("CanUseTable: expected true for source histogram")
	}
	size := s.EstimateSize(&count)
	if size <= 0 {
		t.Fatalf("EstimateSize: expected positive, got %d", size)
	}
	var foreign [256]uint32
	foreign[200] = 10 // not in original
	if s.CanUseTable(&foreign) {
		t.Fatalf("CanUseTable: expected false for foreign histogram")
	}
	if s.EstimateSize(&foreign) >= 0 {
		t.Fatalf("EstimateSize: expected -1 for foreign histogram")
	}
}

// TestBuildCTableRoundtrip builds a table from a histogram, then encodes data
// with that prebuilt table (ReusePolicyMust) and verifies the decoder
// reconstructs the input via the standard table-in-stream format.
func TestBuildCTableRoundtrip(t *testing.T) {
	rng := rand.New(rand.NewSource(42))
	// Generate skewed input bytes (so compression yields meaningful tables).
	input := make([]byte, 16<<10)
	for i := range input {
		// 80% zero, 20% in [1,9]
		if rng.Intn(5) == 0 {
			input[i] = byte(1 + rng.Intn(9))
		}
	}
	var count [256]uint32
	for _, b := range input {
		count[b]++
	}

	var src Scratch
	if err := src.BuildCTable(&count); err != nil {
		t.Fatalf("BuildCTable: %v", err)
	}

	// Hand-off the prebuilt table to the encoder via prevTable + ReusePolicyMust.
	var enc Scratch
	enc.TransferCTable(&src)
	enc.Reuse = ReusePolicyMust

	out, reused, err := Compress4X(input, &enc)
	if err != nil {
		t.Fatalf("Compress4X: %v", err)
	}
	if !reused {
		t.Fatalf("expected table reuse")
	}
	if len(enc.OutTable) != 0 {
		t.Fatalf("expected no table emitted on reuse, got %d bytes", len(enc.OutTable))
	}

	// To verify decompression we have to ship the table to the decoder.
	// Encode once more without ReusePolicy to obtain the serialized table,
	// then concatenate that header with the reuse-only data above to mimic
	// a stream that starts with the table.
	var noReuse Scratch
	noReuse.Reuse = ReusePolicyNone
	if _, _, err := Compress4X(input, &noReuse); err != nil {
		t.Fatalf("Compress4X (no reuse): %v", err)
	}
	if len(noReuse.OutTable) == 0 {
		t.Fatalf("expected non-empty OutTable on non-reuse")
	}

	// Read a decoder-side scratch from the table header.
	var dec Scratch
	dec.MaxDecodedSize = len(input)
	dec2, rem, err := ReadTable(noReuse.OutTable, &dec)
	if err != nil {
		t.Fatalf("ReadTable: %v", err)
	}
	if len(rem) != 0 {
		t.Fatalf("expected no remainder, got %d", len(rem))
	}

	got, err := dec2.Decompress4X(out, len(input))
	if err != nil {
		t.Fatalf("Decompress4X: %v", err)
	}
	if !bytes.Equal(got, input) {
		t.Fatalf("roundtrip mismatch: got len=%d want len=%d", len(got), len(input))
	}
}

// TestAppendTableRoundtrip verifies AppendTable produces a header that
// ReadTable can parse, restoring an equivalent table.
func TestAppendTableRoundtrip(t *testing.T) {
	var count [256]uint32
	rng := rand.New(rand.NewSource(99))
	for i := range 64 {
		count[i] = uint32(1 + rng.Intn(1000))
	}
	var src Scratch
	if err := src.BuildCTable(&count); err != nil {
		t.Fatalf("BuildCTable: %v", err)
	}
	hdr, err := src.AppendTable(nil)
	if err != nil {
		t.Fatalf("AppendTable: %v", err)
	}
	if len(hdr) == 0 {
		t.Fatalf("AppendTable produced empty header")
	}
	var dst Scratch
	_, rem, err := ReadTable(hdr, &dst)
	if err != nil {
		t.Fatalf("ReadTable: %v", err)
	}
	if len(rem) != 0 {
		t.Fatalf("expected no remainder, got %d bytes", len(rem))
	}
	if dst.prevTableLog != src.prevTableLog {
		t.Fatalf("prevTableLog mismatch: src=%d dst=%d", src.prevTableLog, dst.prevTableLog)
	}
	for i := range count {
		if count[i] == 0 {
			continue
		}
		if i >= len(dst.prevTable) || dst.prevTable[i].nBits == 0 {
			t.Fatalf("missing symbol %d in roundtripped table", i)
		}
	}
}

// TestBuildCTableMatchesCompress verifies that BuildCTable followed by reuse
// produces output identical to the table embedded by a regular Compress4X
// call on the same input (modulo the table header).
func TestBuildCTableMatchesCompress(t *testing.T) {
	rng := rand.New(rand.NewSource(7))
	input := make([]byte, 8<<10)
	for i := range input {
		input[i] = byte(rng.Intn(16))
	}
	var ref Scratch
	ref.Reuse = ReusePolicyNone
	refOut, refReused, err := Compress4X(input, &ref)
	if err != nil {
		t.Fatalf("ref Compress4X: %v", err)
	}
	if refReused {
		t.Fatalf("ref should not reuse")
	}
	refData := refOut[len(ref.OutTable):]

	var count [256]uint32
	for _, b := range input {
		count[b]++
	}
	var built Scratch
	if err := built.BuildCTable(&count); err != nil {
		t.Fatalf("BuildCTable: %v", err)
	}
	var enc Scratch
	enc.TransferCTable(&built)
	enc.Reuse = ReusePolicyMust
	out, reused, err := Compress4X(input, &enc)
	if err != nil {
		t.Fatalf("Compress4X: %v", err)
	}
	if !reused {
		t.Fatalf("expected reuse")
	}
	if !bytes.Equal(out, refData) {
		t.Fatalf("compressed payload mismatch: built=%d ref=%d", len(out), len(refData))
	}
}

func TestAppendTablePreservesCompressionOutput(t *testing.T) {
	input := bytes.Repeat([]byte("abracadabra"), 1000)
	for _, tc := range []struct {
		name     string
		compress func([]byte, *Scratch) ([]byte, bool, error)
	}{
		{"1X", Compress1X},
		{"4X", Compress4X},
	} {
		t.Run(tc.name, func(t *testing.T) {
			var enc Scratch
			var hist [256]uint32
			for _, b := range input {
				hist[b]++
			}
			if err := enc.BuildCTable(&hist); err != nil {
				t.Fatal(err)
			}
			enc.Reuse = ReusePolicyMust
			out, reused, err := tc.compress(input, &enc)
			if err != nil {
				t.Fatal(err)
			}
			if !reused {
				t.Fatal("expected table reuse")
			}
			want := bytes.Clone(out)
			prefix := []byte("prefix:")
			dst, err := enc.AppendTable(bytes.Clone(prefix))
			if err != nil {
				t.Fatal(err)
			}
			if !bytes.Equal(out, want) {
				t.Fatal("AppendTable changed the compressed output")
			}
			if !bytes.HasPrefix(dst, prefix) {
				t.Fatal("AppendTable changed the destination prefix")
			}
			dec, rest, err := ReadTable(dst[len(prefix):], nil)
			if err != nil || len(rest) != 0 {
				t.Fatalf("ReadTable: remainder %d, error %v", len(rest), err)
			}
			var decoded []byte
			if tc.name == "1X" {
				decoded, err = dec.Decoder().Decompress1X(make([]byte, 0, len(input)), out)
			} else {
				decoded, err = dec.Decoder().Decompress4X(make([]byte, 0, len(input)), out)
			}
			if err != nil || !bytes.Equal(decoded, input) {
				t.Fatalf("round trip failed: %v", err)
			}
		})
	}
}

func TestBuildCTableLargeHistogram(t *testing.T) {
	var nearMaxUint32 [256]uint32
	nearMaxUint32[0] = math.MaxUint32
	nearMaxUint32[1] = 100000
	nearMaxUint32[2] = 50000

	var all256 [256]uint32
	for i := range all256 {
		all256[i] = 2047
	}

	var ceilBoundary [256]uint32
	ceilBoundary[0] = 2*BlockSizeMax - 1
	ceilBoundary[1] = 1

	var overInt32 [256]uint32
	overInt32[0] = 1 << 31
	overInt32[1] = 1 << 31
	overInt32[2] = 1000
	overInt32[3] = 1000

	var twoHalfUint32 [256]uint32
	twoHalfUint32[0] = 1 << 31
	twoHalfUint32[1] = 1 << 31

	for _, tc := range []struct {
		name     string
		count    [256]uint32
		checkBit func(t *testing.T, bits [256]uint8)
	}{
		{
			name:  "max-uint32-dominant",
			count: nearMaxUint32,
			checkBit: func(t *testing.T, bits [256]uint8) {
				if bits[0] != 1 {
					t.Fatalf("dominant symbol 0 got %d bits, want 1 (bits[1]=%d, bits[2]=%d)", bits[0], bits[1], bits[2])
				}
			},
		},
		{
			name:  "all-256-ceil-round",
			count: all256,
		},
		{
			name:  "two-symbol-ceil-boundary",
			count: ceilBoundary,
			checkBit: func(t *testing.T, bits [256]uint8) {
				if bits[0] != 1 || bits[1] != 1 {
					t.Fatalf("got bits[0]=%d bits[1]=%d, want 1, 1", bits[0], bits[1])
				}
			},
		},
		{
			name:  "over-int32-total",
			count: overInt32,
			checkBit: func(t *testing.T, bits [256]uint8) {
				if bits[0] >= bits[2] || bits[1] >= bits[2] {
					t.Fatalf("dominant symbols got %d/%d bits, rare symbol got %d", bits[0], bits[1], bits[2])
				}
			},
		},
		{
			name:  "two-half-uint32",
			count: twoHalfUint32,
			checkBit: func(t *testing.T, bits [256]uint8) {
				if bits[0] != 1 || bits[1] != 1 {
					t.Fatalf("got bits[0]=%d bits[1]=%d, want 1, 1", bits[0], bits[1])
				}
			},
		},
	} {
		t.Run(tc.name, func(t *testing.T) {
			var s Scratch
			if err := s.BuildCTable(&tc.count); err != nil {
				t.Fatalf("BuildCTable: %v", err)
			}
			if s.srcLen > BlockSizeMax {
				t.Fatalf("scaled srcLen %d exceeds BlockSizeMax %d", s.srcLen, BlockSizeMax)
			}
			var bits [256]uint8
			if !s.TableBits(&bits) {
				t.Fatal("TableBits returned false")
			}
			for i, v := range tc.count {
				if v != 0 && bits[i] == 0 {
					t.Fatalf("symbol %d missing from built table", i)
				}
			}
			if tc.checkBit != nil {
				tc.checkBit(t, bits)
			}
		})
	}
}

func TestEstimateSizeLargeHistogram(t *testing.T) {
	var base [256]uint32
	base['a'] = 60
	base['b'] = 30
	base['c'] = 10
	var s Scratch
	if err := s.BuildCTable(&base); err != nil {
		t.Fatalf("BuildCTable: %v", err)
	}
	var bits [256]uint8
	if !s.TableBits(&bits) {
		t.Fatal("TableBits returned false")
	}

	var single [256]uint32
	single['b'] = 1 << 31

	var multi [256]uint32
	multi['a'] = 1 << 31
	multi['b'] = 1 << 31
	multi['c'] = 1 << 30

	var overInt32 [256]uint32
	overInt32['a'] = math.MaxUint32
	overInt32['b'] = math.MaxUint32
	overInt32['c'] = math.MaxUint32

	for _, tc := range []struct {
		name string
		hist [256]uint32
	}{
		{"exact-uint32-wrap", single},
		{"multi-symbol-over-uint32", multi},
		{"over-int32-bytes", overInt32},
	} {
		t.Run(tc.name, func(t *testing.T) {
			var wantBits uint64 = 7
			for i, v := range tc.hist {
				wantBits += uint64(bits[i]) * uint64(v)
			}
			want := int(min(wantBits>>3, uint64(math.MaxInt)))
			if got := s.EstimateSize(&tc.hist); got != want {
				t.Fatalf("EstimateSize = %d, want %d", got, want)
			}
		})
	}
}

func TestBuildCTableErrorPreservesScratch(t *testing.T) {
	input := bytes.Repeat([]byte("abracadabra"), 10)
	for _, tc := range []struct {
		name     string
		count    uint32
		compress func([]byte, *Scratch) ([]byte, bool, error)
		is4X     bool
	}{
		{"1X-large-rle", 1000, Compress1X, false},
		{"4X-large-rle", 1000, Compress4X, true},
		{"1X-small-rle", 5, Compress1X, false},
		{"4X-small-rle", 5, Compress4X, true},
	} {
		t.Run(tc.name, func(t *testing.T) {
			var s Scratch
			var single [256]uint32
			single[42] = tc.count
			if err := s.BuildCTable(&single); !errors.Is(err, ErrUseRLE) {
				t.Fatalf("BuildCTable: got %v, want ErrUseRLE", err)
			}
			out, _, err := tc.compress(input, &s)
			if err != nil {
				t.Fatalf("compress after ErrUseRLE: %v", err)
			}
			var bits [256]uint8
			if !s.TableBits(&bits) {
				t.Fatal("TableBits returned false")
			}
			if bits[42] != 0 {
				t.Fatalf("stale symbol 42 leaked into table (nBits=%d)", bits[42])
			}
			dec, rem, err := ReadTable(out, nil)
			if err != nil {
				t.Fatalf("ReadTable: %v", err)
			}
			var got []byte
			if tc.is4X {
				got, err = dec.Decoder().Decompress4X(make([]byte, 0, len(input)), rem)
			} else {
				got, err = dec.Decoder().Decompress1X(make([]byte, 0, len(input)), rem)
			}
			if err != nil || !bytes.Equal(got, input) {
				t.Fatalf("roundtrip failed: %v", err)
			}
		})
	}
}

func TestBuildCTableClearsRestore(t *testing.T) {
	inputA := bytes.Repeat([]byte("aaabbc"), 100)
	inputB := bytes.Repeat([]byte("xxxyyz"), 100)
	var histC [256]uint32
	histC['p'] = 60
	histC['q'] = 30
	histC['r'] = 10

	t.Run("after-success", func(t *testing.T) {
		var s Scratch
		if _, _, err := Compress1X(inputA, &s); err != nil {
			t.Fatal(err)
		}
		if _, _, err := Compress1X(inputB, &s); err != nil {
			t.Fatal(err)
		}
		if err := s.BuildCTable(&histC); err != nil {
			t.Fatal(err)
		}
		var want [256]uint8
		if !s.TableBits(&want) {
			t.Fatal("TableBits returned false")
		}
		if !s.RestorePrevTable() {
			t.Fatal("RestorePrevTable returned false")
		}
		var got [256]uint8
		s.TableBits(&got)
		if got != want {
			t.Fatalf("RestorePrevTable overwrote table from BuildCTable: got %v, want %v", got['p'], want['p'])
		}
	})

	t.Run("after-error", func(t *testing.T) {
		var s Scratch
		if _, _, err := Compress1X(inputA, &s); err != nil {
			t.Fatal(err)
		}
		if _, _, err := Compress1X(inputB, &s); err != nil {
			t.Fatal(err)
		}
		var want [256]uint8
		if !s.TableBits(&want) {
			t.Fatal("TableBits returned false")
		}
		var single [256]uint32
		single['z'] = 100
		if err := s.BuildCTable(&single); !errors.Is(err, ErrUseRLE) {
			t.Fatalf("BuildCTable: got %v, want ErrUseRLE", err)
		}
		if !s.RestorePrevTable() {
			t.Fatal("RestorePrevTable returned false")
		}
		var got [256]uint8
		s.TableBits(&got)
		if got != want {
			t.Fatalf("RestorePrevTable restored stale table after failed BuildCTable")
		}
	})
}
