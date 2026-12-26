package dict

import (
	"bytes"
	"fmt"
	"io"
	"math/rand"
	"os"
	"slices"
	"strings"
	"testing"

	"github.com/klauspost/compress/s2"
	"github.com/klauspost/compress/zstd"
)

func TestZStdDict(t *testing.T) {
	for _, level := range []zstd.EncoderLevel{zstd.SpeedFastest, zstd.SpeedDefault, zstd.SpeedBetterCompression, zstd.SpeedBestCompression, zstd.SpeedUltraCompression} {
		testZStdDict(t, level)
	}
}

func testZStdDict(t *testing.T, level zstd.EncoderLevel) {
	out := io.Discard
	if testing.Verbose() {
		out = os.Stdout
	}
	opts := Options{
		MaxDictSize:    2048,
		HashBytes:      4,
		Output:         out,
		ZstdDictID:     0,
		ZstdDictCompat: false,
		ZstdLevel:      level,
	}

	inBuf := make([]byte, 0, 4096)
	outBuf := make([]byte, 0, 4096)

	// This is 32K worth of data, but it's all very similar. Only fits in 4K if compressed with a dictionary.
	samples := generateSimilarByteSlices(42, 32)

	dict, err := BuildZstdDict(samples, opts)
	if err != nil {
		t.Fatal(err.Error())
	}

	totalSize := 0
	for _, blob := range samples {
		compressed, err := zCompressDict(inBuf, dict, blob)
		if err != nil {
			t.Fatal(err.Error())
		}
		totalSize += len(compressed)

		// Check round trip.
		decompressed, err := zDecompressDict(outBuf, dict, compressed)
		if err != nil {
			t.Fatal(err.Error())
		}
		if !bytes.Equal(decompressed, blob) {
			t.Fatal("Round trip failed")
		}
	}
	if totalSize > 4096 {
		t.Fatal("Total compressed size exceeds 4096 bytes")
	}
	t.Log("Total compressed size:", totalSize)
}

func zCompressDict(dst, dict, data []byte) ([]byte, error) {
	encoder, err := zstd.NewWriter(nil, zstd.WithEncoderDict(dict))
	if err != nil {
		return nil, err
	}
	defer encoder.Close()

	result := encoder.EncodeAll(data, dst[:0])
	return result, nil
}

func zDecompressDict(dst, dict, data []byte) ([]byte, error) {
	decoder, err := zstd.NewReader(nil, zstd.WithDecoderDicts(dict))
	if err != nil {
		return nil, err
	}
	defer decoder.Close()

	result, err := decoder.DecodeAll(data, dst[:0])
	if err != nil {
		return nil, err
	}

	return result, nil
}

// Creates a slice of byte slices, each of which is has the same random seed, so they are very similar. The length
// of each slice is 1024 + the index of the slice.
func generateSimilarByteSlices(seed int64, count int) [][]byte {
	chks := make([][]byte, count)
	for i := range count {
		chks[i] = generateRandomByteSlice(seed, 1024+i)
		if false {
			// Generate a small diff.
			chks[i][i] = byte(seed)
		}
	}

	return chks
}

func generateRandomByteSlice(seed int64, len int) []byte {
	r := rand.NewSource(seed)

	data := make([]byte, len)
	for i := range data {
		data[i] = byte(r.Int63())
	}
	return data
}

var builders = []struct {
	name  string
	build func([][]byte, Options) ([]byte, error)
}{
	{"raw", BuildRawDict},
	{"s2", BuildS2Dict},
	{"zstd", BuildZstdDict},
}

func TestBuildDictInvalidInput(t *testing.T) {
	sample := []byte("the quick brown fox jumps over the lazy dog")
	rep := bytes.Repeat([]byte("abcdefgh"), 64)
	shared := [][]byte{rep, rep, append([]byte("zz"), rep...)}
	for _, tt := range []struct {
		name  string
		input [][]byte
		size  int
	}{
		{"short", [][]byte{[]byte("short"), []byte("tiny")}, 4096},
		{"single", [][]byte{sample}, 4096},
		{"identical", [][]byte{sample, sample}, 4096},
		{"disjoint", [][]byte{[]byte("0123456789abcdef"), []byte("ghijklmnopqrstuv")}, 4096},
		{"size0", shared, 0},
		{"size-1", shared, -1},
	} {
		for _, b := range builders {
			t.Run(tt.name+"-"+b.name, func(t *testing.T) {
				if _, err := b.build(tt.input, Options{HashBytes: 6, MaxDictSize: tt.size}); err == nil {
					t.Fatal("want error")
				}
			})
		}
	}
}

func jsonRecords(rng *rand.Rand, n int) [][]byte {
	words := []string{"alpha", "bravo", "charlie", "delta", "echo", "foxtrot", "golf", "hotel"}
	records := make([][]byte, n)
	for i := range records {
		records[i] = fmt.Appendf(nil, `{"id":%d,"name":%q,"tags":[%q,%q],"score":%d}`, rng.Intn(100000),
			words[rng.Intn(len(words))], words[rng.Intn(len(words))], words[rng.Intn(len(words))], rng.Intn(1000))
	}
	return records
}

// Building twice from the same input gives the same dictionary.
func TestBuildDictDeterministic(t *testing.T) {
	rng := rand.New(rand.NewSource(1))
	records := jsonRecords(rng, 100)
	// Different values at the same place in equal shares of the samples tie on count.
	tied := make([][]byte, 100)
	for i := range tied {
		tied[i] = fmt.Appendf(nil, "commonprefix_%s_suffixcommon_%08x", strings.Repeat(string(rune('A'+i%4)), 16), rng.Uint32())
	}
	for _, set := range []struct {
		name    string
		samples [][]byte
	}{{"records", records}, {"tied", tied}} {
		for _, b := range builders {
			for _, hb := range []int{4, 6, 8} {
				t.Run(fmt.Sprintf("%s-%s-%d", set.name, b.name, hb), func(t *testing.T) {
					o := Options{MaxDictSize: 4096, HashBytes: hb}
					want, err := b.build(set.samples, o)
					if err != nil {
						t.Fatal(err)
					}
					for range 2 {
						got, err := b.build(set.samples, o)
						if err != nil {
							t.Fatal(err)
						}
						if !bytes.Equal(got, want) {
							t.Fatal("dictionary differs between builds")
						}
					}
				})
			}
		}
	}
}

// The samples are random bytes followed by one of 40 parts, and all the parts fit in the dictionary.
func TestBuildDictFindsSharedContent(t *testing.T) {
	rng := rand.New(rand.NewSource(1))
	random := func(n int) []byte {
		b := make([]byte, n)
		rng.Read(b)
		return b
	}
	parts := make([][]byte, 40)
	for i := range parts {
		parts[i] = random(64)
	}
	records := make([][]byte, 2000)
	for i := range records {
		records[i] = append(random(16), parts[rng.Intn(len(parts))]...)
	}
	samples, others := records[:1000], records[1000:]
	compressed := func(history []byte) (n int) {
		enc, err := zstd.NewWriter(nil, zstd.WithEncoderDictRaw(1, history))
		if err != nil {
			t.Fatal(err)
		}
		defer enc.Close()
		for _, b := range others {
			n += len(enc.EncodeAll(b, nil))
		}
		return n
	}
	ideal := bytes.Join(parts, nil)
	want := compressed(ideal)
	for _, hb := range []int{4, 5, 6, 7, 8} {
		d, err := BuildRawDict(samples, Options{MaxDictSize: len(ideal), HashBytes: hb})
		if err != nil {
			t.Fatal(err)
		}
		if got := compressed(d); got > want+want/10 {
			t.Errorf("HashBytes %d: compressed to %d bytes, want close to %d", hb, got, want)
		}
	}
}

func TestBuildDictKeepsRepeats(t *testing.T) {
	for _, shared := range []string{strings.Repeat("A", 40), strings.Repeat("HOT_", 10)} {
		rng := rand.New(rand.NewSource(1))
		var samples [][]byte
		for range 20 {
			b := make([]byte, 200)
			rng.Read(b)
			samples = append(samples, append([]byte(shared), b...))
		}
		for hashBytes := 4; hashBytes <= 8; hashBytes++ {
			d, err := BuildRawDict(samples, Options{MaxDictSize: 1024, HashBytes: hashBytes})
			if err != nil {
				t.Errorf("%q, HashBytes %d: %v", shared, hashBytes, err)
			} else if !bytes.Contains(d, []byte(shared)) {
				t.Errorf("%q, HashBytes %d: not in dictionary %q", shared, hashBytes, d)
			}
		}
	}
}

func FuzzBuildDict(f *testing.F) {
	rng := rand.New(rand.NewSource(1))
	f.Add(bytes.Join(jsonRecords(rng, 20), nil), uint16(70), uint16(1024), uint8(2))
	f.Add(bytes.Repeat([]byte("abcdefgh01234567"), 20), uint16(33), uint16(100), uint8(0))
	f.Add(bytes.Join(generateSimilarByteSlices(1, 4), nil), uint16(1025), uint16(4096), uint8(4))
	f.Fuzz(func(t *testing.T, data []byte, sampleLen, size uint16, hashBytes uint8) {
		if sampleLen == 0 || len(data) > 64<<10 {
			return
		}
		samples := slices.Collect(slices.Chunk(data, int(sampleLen)))
		o := Options{MaxDictSize: int(size), HashBytes: 4 + int(hashBytes%5), ZstdLevel: zstd.SpeedDefault}

		raw, err := BuildRawDict(samples, o)
		if err != nil {
			return
		}
		if len(raw) < 8 || len(raw) > o.MaxDictSize {
			t.Fatalf("got %d bytes, want 8 to %d", len(raw), o.MaxDictSize)
		}
		if d, err := BuildZstdDict(samples, o); err == nil {
			enc, err := zstd.NewWriter(nil, zstd.WithEncoderDict(d), zstd.WithEncoderConcurrency(1))
			if err != nil {
				t.Fatal(err)
			}
			defer enc.Close()
			dec, err := zstd.NewReader(nil, zstd.WithDecoderDicts(d), zstd.WithDecoderConcurrency(1))
			if err != nil {
				t.Fatal(err)
			}
			defer dec.Close()
			for _, b := range samples {
				if got, err := dec.DecodeAll(enc.EncodeAll(b, nil), nil); err != nil || !bytes.Equal(got, b) {
					t.Fatalf("zstd: got %q, %v, want %q", got, err, b)
				}
			}
		}
		if d, err := BuildS2Dict(samples, o); err == nil {
			d := s2.NewDict(d)
			for _, b := range samples {
				if got, err := d.Decode(nil, d.Encode(nil, b)); err != nil || !bytes.Equal(got, b) {
					t.Fatalf("s2: got %q, %v, want %q", got, err, b)
				}
			}
		}
	})
}
