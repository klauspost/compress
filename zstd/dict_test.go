package zstd

import (
	"bytes"
	"errors"
	"fmt"
	"io"
	"math"
	"math/bits"
	"math/rand"
	"os"
	"slices"
	"strings"
	"sync"
	"testing"

	"github.com/klauspost/compress/zip"
)

func TestDecoder_SmallDict(t *testing.T) {
	// All files have CRC
	zr := testCreateZipReader("testdata/dict-tests-small.zip", t)
	dicts := readDicts(t, zr)
	dec, err := NewReader(nil, WithDecoderConcurrency(1), WithDecoderDicts(dicts...))
	if err != nil {
		t.Fatal(err)
		return
	}
	defer dec.Close()
	for _, tt := range zr.File {
		if !strings.HasSuffix(tt.Name, ".zst") {
			continue
		}
		t.Run("decodeall-"+tt.Name, func(t *testing.T) {
			r, err := tt.Open()
			if err != nil {
				t.Fatal(err)
			}
			defer r.Close()
			in, err := io.ReadAll(r)
			if err != nil {
				t.Fatal(err)
			}
			got, err := dec.DecodeAll(in, nil)
			if err != nil {
				t.Fatal(err)
			}
			_, err = dec.DecodeAll(in, got[:0])
			if err != nil {
				t.Fatal(err)
			}
		})
	}
}

func buildDictLevelPathFixture() (samples [][]byte, history, src []byte) {
	history = bytes.Repeat([]byte("build dict common phrase alpha beta gamma delta "), 16)
	sample := func(suffix string) []byte {
		b := append([]byte(nil), history...)
		return append(b, suffix...)
	}
	samples = [][]byte{
		sample("city=honolulu email=a@example.com status=active"),
		sample("city=seattle email=b@example.com status=active"),
		sample("city=london email=c@example.com status=paused"),
		sample("city=honolulu email=d@example.com status=active"),
	}
	src = sample("city=honolulu email=roundtrip@example.com status=active")
	return samples, history, src
}

func TestBuildDictLevelPathsRoundTrip(t *testing.T) {
	samples, history, src := buildDictLevelPathFixture()
	for _, tt := range []struct {
		name  string
		level EncoderLevel
	}{
		{name: "default"},
		{name: "explicit", level: SpeedFastest},
	} {
		t.Run(tt.name, func(t *testing.T) {
			dict, err := BuildDict(BuildDictOptions{
				ID:       1,
				Contents: samples,
				History:  history,
				Offsets:  [3]int{1, 4, 8},
				Level:    tt.level,
			})
			if err != nil {
				t.Fatalf("BuildDict failed: %v", err)
			}

			enc, err := NewWriter(nil, WithEncoderDict(dict), WithEncoderLevel(SpeedFastest), WithEncoderConcurrency(1))
			if err != nil {
				t.Fatalf("NewWriter failed: %v", err)
			}
			defer enc.Close()
			encoded := enc.EncodeAll(src, nil)

			dec, err := NewReader(nil, WithDecoderDicts(dict), WithDecoderConcurrency(1))
			if err != nil {
				t.Fatalf("NewReader failed: %v", err)
			}
			defer dec.Close()
			decoded, err := dec.DecodeAll(encoded, nil)
			if err != nil {
				t.Fatalf("DecodeAll failed: %v", err)
			}
			if !bytes.Equal(decoded, src) {
				t.Fatalf("decoded output mismatch: got %q want %q", decoded, src)
			}
		})
	}
}

// Regression for https://github.com/klauspost/compress/issues/1179:
// a homogeneous corpus with default (zero) Offsets used to emit a dictionary
// whose recent-offsets table contained 0, which WithEncoderDict rejects.
func TestBuildDictHomogeneousCorpusValidOffsets(t *testing.T) {
	sample := func(seed int64) []byte {
		const boiler = `<div class="card-grid" data-template="responsive"><style>.card-grid{display:grid;gap:6px;background:#0a0a0a;padding:4px}.card-item{color:#333;display:grid}</style><script>(function(){var n=document.querySelectorAll('[data-src]');for(var i=0;i<n.length;i++){var u=n[i].getAttribute('data-src');}})();</script>`
		rng := rand.New(rand.NewSource(seed))
		var out strings.Builder
		out.WriteString(boiler)
		for i := range 8 {
			p := make([]byte, 32)
			rng.Read(p)
			out.WriteString(fmt.Sprintf(`{"url":"https://example.com/t?id=%d&p=%x"}`, i, p))
		}
		return []byte(out.String())
	}
	const sampleCount, historyLimit = 16, 8 << 10
	samples := make([][]byte, sampleCount)
	for i := range samples {
		samples[i] = sample(12000 + int64(i))
	}
	var hist []byte
	for _, s := range samples {
		if len(hist)+len(s) > historyLimit {
			break
		}
		hist = append(hist, s...)
	}

	dict, err := BuildDict(BuildDictOptions{
		ID:       1,
		Contents: samples,
		History:  hist,
		Level:    SpeedBetterCompression,
	})
	if err != nil {
		t.Fatalf("BuildDict failed: %v", err)
	}
	enc, err := NewWriter(nil, WithEncoderDict(dict))
	if err != nil {
		t.Fatalf("WithEncoderDict rejected dictionary: %v", err)
	}
	enc.Close()
	info, err := InspectDictionary(dict)
	if err != nil {
		t.Fatalf("InspectDictionary: %v", err)
	}
	for i, off := range info.Offsets() {
		if off <= 0 {
			t.Fatalf("offset[%d]=%d; want positive", i, off)
		}
		if off > info.ContentSize() {
			t.Fatalf("offset[%d]=%d > content size %d", i, off, info.ContentSize())
		}
	}
}

func TestBuildDictFullyMatchableCorpus(t *testing.T) {
	for _, pattern := range []string{"ABCDABCDABCDABCD", "AAAAAAAAAAAAAAAA"} {
		t.Run(pattern[:4], func(t *testing.T) {
			block := bytes.Repeat([]byte(pattern), 64)
			var contents [][]byte
			var history []byte
			for range 32 {
				contents = append(contents, block)
				history = append(history, block...)
			}
			dict, err := BuildDict(BuildDictOptions{
				ID:       1,
				Contents: contents,
				History:  history,
				Level:    SpeedDefault,
			})
			if err != nil {
				t.Fatal(err)
			}
			enc, err := NewWriter(nil, WithEncoderDict(dict), WithEncoderConcurrency(1))
			if err != nil {
				t.Fatal(err)
			}
			defer enc.Close()
			dec, err := NewReader(nil, WithDecoderDicts(dict), WithDecoderConcurrency(1))
			if err != nil {
				t.Fatal(err)
			}
			defer dec.Close()
			literals := []byte(strings.Repeat("ABDCBADC", 16) + "not in the history")
			for _, src := range [][]byte{block, literals} {
				roundTrip(t, dec, enc.EncodeAll(src, nil), src)
			}
		})
	}
}

// With ID 0, BuildDict derives the ID from the dictionary, outside the
// ranges the format reserves.
func TestBuildDictDerivedID(t *testing.T) {
	samples, history, _ := buildDictLevelPathFixture()
	build := func(id uint32, compat bool) []byte {
		t.Helper()
		d, err := BuildDict(BuildDictOptions{ID: id, Contents: samples, History: history, Offsets: [3]int{1, 4, 8}, CompatV155: compat})
		if err != nil {
			t.Fatal(err)
		}
		return d
	}
	dictID := func(d []byte) uint32 {
		t.Helper()
		i, err := InspectDictionary(d)
		if err != nil {
			t.Fatal(err)
		}
		return i.ID()
	}
	d := build(0, false)
	id := dictID(d)
	if id < 32768 || id >= 1<<31 {
		t.Errorf("ID %d is in a reserved range", id)
	}
	if explicit := build(1, false); !bytes.Equal(d[8:], explicit[8:]) {
		t.Error("ID 0 changed more than the ID")
	}
	// The same content with other tables gets another ID.
	if dictID(build(0, true)) == id {
		t.Errorf("ID %d for both", id)
	}
}

func TestBuildDictUnknownLevel(t *testing.T) {
	samples, history, _ := buildDictLevelPathFixture()
	for _, level := range []EncoderLevel{-1, speedLast} {
		_, err := BuildDict(BuildDictOptions{
			ID:       1,
			Contents: samples,
			History:  history,
			Level:    level,
		})
		if err == nil {
			t.Errorf("level %d: want error", level)
		}
	}
}

// BuildDict's history buffer holds the dictionary plus one block; samples
// that overflow it must work with histories shorter and longer than the window.
// A repetitive sample also has a match longer than any match length code covers.
func TestBuildDictLargeSamples(t *testing.T) {
	in, err := os.ReadFile("../testdata/Mark.Twain-Tom.Sawyer.txt")
	if err != nil {
		t.Fatal(err)
	}
	const sampleSize = 200 << 10
	for _, histSize := range []int{100 << 10, 140 << 10} {
		hist := in[:histSize]
		tail := in[len(in)-sampleSize:]
		for _, tt := range []struct {
			name    string
			samples [][]byte
		}{
			{"text", [][]byte{in[histSize : histSize+sampleSize], tail}},
			{"repeat", [][]byte{bytes.Repeat(in[histSize:histSize+64], sampleSize/64), tail}},
		} {
			for level := SpeedFastest; level < speedLast; level++ {
				t.Run(fmt.Sprintf("hist%dK-%s-%s", histSize>>10, tt.name, level), func(t *testing.T) {
					dict, err := BuildDict(BuildDictOptions{ID: 1, Contents: tt.samples, History: hist, Offsets: [3]int{1, 4, 8}, Level: level})
					if err != nil {
						t.Fatal(err)
					}
					enc, err := NewWriter(nil, WithEncoderDict(dict), WithEncoderLevel(level), WithEncoderConcurrency(1))
					if err != nil {
						t.Fatal(err)
					}
					defer enc.Close()
					dec, err := NewReader(nil, WithDecoderDicts(dict), WithDecoderConcurrency(1))
					if err != nil {
						t.Fatal(err)
					}
					defer dec.Close()
					got, err := dec.DecodeAll(enc.EncodeAll(tt.samples[0], nil), nil)
					if err != nil {
						t.Fatal(err)
					}
					if !bytes.Equal(got, tt.samples[0]) {
						t.Fatal("round trip mismatch")
					}
				})
			}
		}
	}
}

func TestBuildDictWorkspace(t *testing.T) {
	samples, history, _ := buildDictLevelPathFixture()
	other := bytes.Repeat([]byte("city=london email=c@example.com status=paused "), 8)
	var ws BuildDictWorkspace
	for level := range speedLast {
		var prev encoder
		for i, h := range [][]byte{history, history, other, history} {
			o := BuildDictOptions{ID: 1, Contents: samples, History: h, Offsets: [3]int{1, 4, 8}, Level: level}
			want, err := BuildDict(o)
			if err != nil {
				t.Fatal(err)
			}
			o.Workspace = &ws
			got, err := BuildDict(o)
			if err != nil {
				t.Fatal(err)
			}
			if !bytes.Equal(got, want) {
				t.Fatalf("level %d, build %d: workspace output differs", level, i)
			}
			if i == 0 {
				if ws.enc == nil {
					t.Fatalf("level %d: workspace encoder not initialized", level)
				}
				prev = ws.enc
			} else if ws.enc != prev {
				t.Fatalf("level %d, build %d: workspace replaced encoder", level, i)
			}
		}
	}
}

func BenchmarkBuildDictLevelPaths(b *testing.B) {
	samples, history, _ := buildDictLevelPathFixture()
	for _, tt := range []struct {
		name  string
		level EncoderLevel
	}{
		{name: "default"},
		{name: "explicit-fastest", level: SpeedFastest},
	} {
		b.Run(tt.name, func(b *testing.B) {
			_, err := BuildDict(BuildDictOptions{
				ID:       1,
				Contents: samples,
				History:  history,
				Offsets:  [3]int{1, 4, 8},
				Level:    tt.level,
			})
			if err != nil {
				b.Fatal(err)
			}
			b.ReportAllocs()
			b.ResetTimer()
			for i := 0; i < b.N; i++ {
				_, err := BuildDict(BuildDictOptions{
					ID:       1,
					Contents: samples,
					History:  history,
					Offsets:  [3]int{1, 4, 8},
					Level:    tt.level,
				})
				if err != nil {
					b.Fatal(err)
				}
			}
		})
	}
}

func BenchmarkBuildDictWorkspace(b *testing.B) {
	samples, history, _ := buildDictLevelPathFixture()
	other := bytes.Repeat([]byte("city=london email=c@example.com status=paused "), 8)
	histories := [][]byte{history, other}
	for level := SpeedFastest; level < speedLast; level++ {
		for _, reuse := range []bool{false, true} {
			name := level.String() + "/fresh"
			if reuse {
				name = level.String() + "/workspace"
			}
			b.Run(name, func(b *testing.B) {
				var ws BuildDictWorkspace
				o := BuildDictOptions{
					ID:       1,
					Contents: samples,
					History:  histories[0],
					Offsets:  [3]int{1, 4, 8},
					Level:    level,
				}
				if reuse {
					o.Workspace = &ws
				}
				if _, err := BuildDict(o); err != nil {
					b.Fatal(err)
				}
				b.ReportAllocs()
				i := 0
				for b.Loop() {
					o.History = histories[i&1]
					i++
					if _, err := BuildDict(o); err != nil {
						b.Fatal(err)
					}
				}
			})
		}
	}
}

func TestEncoder_SmallDict(t *testing.T) {
	// All files have CRC
	zr := testCreateZipReader("testdata/dict-tests-small.zip", t)
	var dicts [][]byte
	var encs []*Encoder
	var noDictEncs []*Encoder
	var encNames []string

	for _, tt := range zr.File {
		if !strings.HasSuffix(tt.Name, ".dict") {
			continue
		}
		func() {
			r, err := tt.Open()
			if err != nil {
				t.Fatal(err)
			}
			defer r.Close()
			in, err := io.ReadAll(r)
			if err != nil {
				t.Fatal(err)
			}
			dicts = append(dicts, in)
			for level := SpeedFastest; level < speedLast; level++ {
				if isRaceTest && level >= SpeedBestCompression {
					break
				}
				enc, err := NewWriter(nil, WithEncoderConcurrency(1), WithEncoderDict(in), WithEncoderLevel(level), WithWindowSize(1<<17))
				if err != nil {
					t.Fatal(err)
				}
				encs = append(encs, enc)
				encNames = append(encNames, fmt.Sprint("level-", level.String(), "-dict-", len(dicts)))

				enc, err = NewWriter(nil, WithEncoderConcurrency(1), WithEncoderLevel(level), WithWindowSize(1<<17))
				if err != nil {
					t.Fatal(err)
				}
				noDictEncs = append(noDictEncs, enc)
			}
		}()
	}
	dec, err := NewReader(nil, WithDecoderConcurrency(1), WithDecoderDicts(dicts...))
	if err != nil {
		t.Fatal(err)
		return
	}
	defer dec.Close()
	for i, tt := range zr.File {
		if testing.Short() && i > 100 {
			break
		}
		if !strings.HasSuffix(tt.Name, ".zst") {
			continue
		}
		r, err := tt.Open()
		if err != nil {
			t.Fatal(err)
		}
		defer r.Close()
		in, err := io.ReadAll(r)
		if err != nil {
			t.Fatal(err)
		}
		decoded, err := dec.DecodeAll(in, nil)
		if err != nil {
			t.Fatal(err)
		}
		if testing.Short() && len(decoded) > 1000 {
			continue
		}

		t.Run("encodeall-"+tt.Name, func(t *testing.T) {
			// Attempt to compress with all dicts
			var b []byte
			var tmp []byte
			for i := range encs {
				t.Run(encNames[i], func(t *testing.T) {
					// Encode twice to check restoration of the dictionary match table.
					for range 2 {
						b = encs[i].EncodeAll(decoded, b[:0])
						tmp, err = dec.DecodeAll(b, tmp[:0])
						if err != nil {
							t.Fatal(err)
						}
						if !bytes.Equal(tmp, decoded) {
							t.Fatal("output mismatch")
						}
					}

					tmp = noDictEncs[i].EncodeAll(decoded, tmp[:0])

					if strings.Contains(t.Name(), "dictplain") && strings.Contains(t.Name(), "dict-1") {
						t.Log("reference:", len(in), "no dict:", len(tmp), "with dict:", len(b), "SAVED:", len(tmp)-len(b))
						// Check that we reduced this significantly
						if len(b) > 250 {
							t.Error("output was bigger than expected")
						}
					}
				})
			}
		})
		t.Run("stream-"+tt.Name, func(t *testing.T) {
			// Attempt to compress with all dicts
			var tmp []byte
			for i := range encs {
				enc := encs[i]
				t.Run(encNames[i], func(t *testing.T) {
					var buf bytes.Buffer
					enc.ResetContentSize(&buf, int64(len(decoded)))
					_, err := enc.Write(decoded)
					if err != nil {
						t.Fatal(err)
					}
					err = enc.Close()
					if err != nil {
						t.Fatal(err)
					}
					tmp, err = dec.DecodeAll(buf.Bytes(), tmp[:0])
					if err != nil {
						t.Fatal(err)
					}
					if !bytes.Equal(tmp, decoded) {
						t.Fatal("output mismatch")
					}
					var buf2 bytes.Buffer
					noDictEncs[i].Reset(&buf2)
					noDictEncs[i].Write(decoded)
					noDictEncs[i].Close()

					if strings.Contains(t.Name(), "dictplain") && strings.Contains(t.Name(), "dict-1") {
						t.Log("reference:", len(in), "no dict:", buf2.Len(), "with dict:", buf.Len(), "SAVED:", buf2.Len()-buf.Len())
						// Check that we reduced this significantly
						if buf.Len() > 250 {
							t.Error("output was bigger than expected")
						}
					}
				})
			}
		})
	}
}

func TestEncoder_SmallDictFresh(t *testing.T) {
	// All files have CRC
	zr := testCreateZipReader("testdata/dict-tests-small.zip", t)
	var dicts [][]byte
	var encs []func() *Encoder
	var noDictEncs []*Encoder
	var encNames []string

	for _, tt := range zr.File {
		if !strings.HasSuffix(tt.Name, ".dict") {
			continue
		}
		func() {
			r, err := tt.Open()
			if err != nil {
				t.Fatal(err)
			}
			defer r.Close()
			in, err := io.ReadAll(r)
			if err != nil {
				t.Fatal(err)
			}
			dicts = append(dicts, in)
			for level := SpeedFastest; level < speedLast; level++ {
				if isRaceTest && level >= SpeedBestCompression {
					break
				}
				level := level
				encs = append(encs, func() *Encoder {
					enc, err := NewWriter(nil, WithEncoderConcurrency(1), WithEncoderDict(in), WithEncoderLevel(level), WithWindowSize(1<<17))
					if err != nil {
						t.Fatal(err)
					}
					return enc
				})
				encNames = append(encNames, fmt.Sprint("level-", level.String(), "-dict-", len(dicts)))

				enc, err := NewWriter(nil, WithEncoderConcurrency(1), WithEncoderLevel(level), WithWindowSize(1<<17))
				if err != nil {
					t.Fatal(err)
				}
				noDictEncs = append(noDictEncs, enc)
			}
		}()
	}
	dec, err := NewReader(nil, WithDecoderConcurrency(1), WithDecoderDicts(dicts...))
	if err != nil {
		t.Fatal(err)
		return
	}
	defer dec.Close()
	for i, tt := range zr.File {
		if testing.Short() && i > 100 {
			break
		}
		if !strings.HasSuffix(tt.Name, ".zst") {
			continue
		}
		r, err := tt.Open()
		if err != nil {
			t.Fatal(err)
		}
		defer r.Close()
		in, err := io.ReadAll(r)
		if err != nil {
			t.Fatal(err)
		}
		decoded, err := dec.DecodeAll(in, nil)
		if err != nil {
			t.Fatal(err)
		}
		if testing.Short() && len(decoded) > 1000 {
			continue
		}

		t.Run("encodeall-"+tt.Name, func(t *testing.T) {
			// Attempt to compress with all dicts
			var b []byte
			var tmp []byte
			for i := range encs {
				t.Run(encNames[i], func(t *testing.T) {
					enc := encs[i]()
					defer enc.Close()
					b = enc.EncodeAll(decoded, b[:0])
					tmp, err = dec.DecodeAll(in, tmp[:0])
					if err != nil {
						t.Fatal(err)
					}
					if !bytes.Equal(tmp, decoded) {
						t.Fatal("output mismatch")
					}

					tmp = noDictEncs[i].EncodeAll(decoded, tmp[:0])

					if strings.Contains(t.Name(), "dictplain") && strings.Contains(t.Name(), "dict-1") {
						t.Log("reference:", len(in), "no dict:", len(tmp), "with dict:", len(b), "SAVED:", len(tmp)-len(b))
						// Check that we reduced this significantly
						if len(b) > 250 {
							t.Error("output was bigger than expected")
						}
					}
				})
			}
		})
		t.Run("stream-"+tt.Name, func(t *testing.T) {
			// Attempt to compress with all dicts
			var tmp []byte
			for i := range encs {
				t.Run(encNames[i], func(t *testing.T) {
					enc := encs[i]()
					defer enc.Close()
					var buf bytes.Buffer
					enc.ResetContentSize(&buf, int64(len(decoded)))
					_, err := enc.Write(decoded)
					if err != nil {
						t.Fatal(err)
					}
					err = enc.Close()
					if err != nil {
						t.Fatal(err)
					}
					tmp, err = dec.DecodeAll(buf.Bytes(), tmp[:0])
					if err != nil {
						t.Fatal(err)
					}
					if !bytes.Equal(tmp, decoded) {
						t.Fatal("output mismatch")
					}
					var buf2 bytes.Buffer
					noDictEncs[i].Reset(&buf2)
					noDictEncs[i].Write(decoded)
					noDictEncs[i].Close()

					if strings.Contains(t.Name(), "dictplain") && strings.Contains(t.Name(), "dict-1") {
						t.Log("reference:", len(in), "no dict:", buf2.Len(), "with dict:", buf.Len(), "SAVED:", buf2.Len()-buf.Len())
						// Check that we reduced this significantly
						if buf.Len() > 250 {
							t.Error("output was bigger than expected")
						}
					}
				})
			}
		})
	}
}

func benchmarkEncodeAllLimitedBySize(b *testing.B, lowerLimit int, upperLimit int) {
	zr := testCreateZipReader("testdata/dict-tests-small.zip", b)
	t := testing.TB(b)

	var dicts [][]byte
	var encs []*Encoder
	var encNames []string

	for _, tt := range zr.File {
		if !strings.HasSuffix(tt.Name, ".dict") {
			continue
		}
		func() {
			r, err := tt.Open()
			if err != nil {
				t.Fatal(err)
			}
			defer r.Close()
			in, err := io.ReadAll(r)
			if err != nil {
				t.Fatal(err)
			}
			dicts = append(dicts, in)
			for level := SpeedFastest; level < speedLast; level++ {
				enc, err := NewWriter(nil, WithEncoderDict(in), WithEncoderLevel(level))
				if err != nil {
					t.Fatal(err)
				}
				encs = append(encs, enc)
				encNames = append(encNames, fmt.Sprint("level-", level.String(), "-dict-", len(dicts)))
			}
		}()
	}
	const nPer = int(speedLast - SpeedFastest)
	dec, err := NewReader(nil, WithDecoderConcurrency(1), WithDecoderDicts(dicts...))
	if err != nil {
		t.Fatal(err)
		return
	}
	defer dec.Close()

	tested := make(map[int]struct{})
	for j, tt := range zr.File {
		if !strings.HasSuffix(tt.Name, ".zst") {
			continue
		}
		r, err := tt.Open()
		if err != nil {
			t.Fatal(err)
		}
		defer r.Close()
		in, err := io.ReadAll(r)
		if err != nil {
			t.Fatal(err)
		}
		decoded, err := dec.DecodeAll(in, nil)
		if err != nil {
			t.Fatal(err)
		}

		// Only test each size once
		if _, ok := tested[len(decoded)]; ok {
			continue
		}
		tested[len(decoded)] = struct{}{}

		if len(decoded) < lowerLimit {
			continue
		}

		if upperLimit > 0 && len(decoded) > upperLimit {
			continue
		}

		for i := range encs {
			// Only do 1 dict (4 encoders) for now.
			if i == nPer-1 {
				break
			}
			// Attempt to compress with all dicts
			encIdx := (i + j*nPer) % len(encs)
			enc := encs[encIdx]
			b.Run(fmt.Sprintf("length-%d-%s", len(decoded), encNames[encIdx]), func(b *testing.B) {
				b.RunParallel(func(pb *testing.PB) {
					dst := make([]byte, 0, len(decoded)+10)
					b.SetBytes(int64(len(decoded)))
					b.ResetTimer()
					b.ReportAllocs()
					for pb.Next() {
						dst = enc.EncodeAll(decoded, dst[:0])
					}
				})
			})
		}
	}
}

func BenchmarkEncodeAllDict0_1024(b *testing.B) {
	benchmarkEncodeAllLimitedBySize(b, 0, 1024)
}

func BenchmarkEncodeAllDict1024_8192(b *testing.B) {
	benchmarkEncodeAllLimitedBySize(b, 1024, 8192)
}

func BenchmarkEncodeAllDict8192_16384(b *testing.B) {
	benchmarkEncodeAllLimitedBySize(b, 8192, 16384)
}

func BenchmarkEncodeAllDict16384_65536(b *testing.B) {
	benchmarkEncodeAllLimitedBySize(b, 16384, 65536)
}

func BenchmarkEncodeAllDict65536_0(b *testing.B) {
	benchmarkEncodeAllLimitedBySize(b, 65536, 0)
}

func TestDecoder_MoreDicts(t *testing.T) {
	// All files have CRC
	// https://files.klauspost.com/compress/zstd-dict-tests.zip
	fn := "testdata/zstd-dict-tests.zip"
	data, err := os.ReadFile(fn)
	if err != nil {
		t.Skip("extended dict test not found.")
	}
	zr, err := zip.NewReader(bytes.NewReader(data), int64(len(data)))
	if err != nil {
		t.Fatal(err)
	}

	var dicts [][]byte
	for _, tt := range zr.File {
		if !strings.HasSuffix(tt.Name, ".dict") {
			continue
		}
		func() {
			r, err := tt.Open()
			if err != nil {
				t.Fatal(err)
			}
			defer r.Close()
			in, err := io.ReadAll(r)
			if err != nil {
				t.Fatal(err)
			}
			dicts = append(dicts, in)
		}()
	}
	dec, err := NewReader(nil, WithDecoderConcurrency(1), WithDecoderDicts(dicts...))
	if err != nil {
		t.Fatal(err)
		return
	}
	defer dec.Close()
	for i, tt := range zr.File {
		if !strings.HasSuffix(tt.Name, ".zst") {
			continue
		}
		if testing.Short() && i > 50 {
			continue
		}
		t.Run("decodeall-"+tt.Name, func(t *testing.T) {
			r, err := tt.Open()
			if err != nil {
				t.Fatal(err)
			}
			defer r.Close()
			in, err := io.ReadAll(r)
			if err != nil {
				t.Fatal(err)
			}
			got, err := dec.DecodeAll(in, nil)
			if err != nil {
				t.Fatal(err)
			}
			_, err = dec.DecodeAll(in, got[:0])
			if err != nil {
				t.Fatal(err)
			}
		})
	}
}

func TestDecoder_MoreDicts2(t *testing.T) {
	// All files have CRC
	// https://files.klauspost.com/compress/zstd-dict-tests.zip
	fn := "testdata/zstd-dict-tests.zip"
	data, err := os.ReadFile(fn)
	if err != nil {
		t.Skip("extended dict test not found.")
	}
	zr, err := zip.NewReader(bytes.NewReader(data), int64(len(data)))
	if err != nil {
		t.Fatal(err)
	}

	var dicts [][]byte
	for _, tt := range zr.File {
		if !strings.HasSuffix(tt.Name, ".dict") {
			continue
		}
		func() {
			r, err := tt.Open()
			if err != nil {
				t.Fatal(err)
			}
			defer r.Close()
			in, err := io.ReadAll(r)
			if err != nil {
				t.Fatal(err)
			}
			dicts = append(dicts, in)
		}()
	}
	dec, err := NewReader(nil, WithDecoderConcurrency(2), WithDecoderDicts(dicts...))
	if err != nil {
		t.Fatal(err)
		return
	}
	defer dec.Close()
	for i, tt := range zr.File {
		if !strings.HasSuffix(tt.Name, ".zst") {
			continue
		}
		if testing.Short() && i > 50 {
			continue
		}
		t.Run("decodeall-"+tt.Name, func(t *testing.T) {
			r, err := tt.Open()
			if err != nil {
				t.Fatal(err)
			}
			defer r.Close()
			in, err := io.ReadAll(r)
			if err != nil {
				t.Fatal(err)
			}
			got, err := dec.DecodeAll(in, nil)
			if err != nil {
				t.Fatal(err)
			}
			_, err = dec.DecodeAll(in, got[:0])
			if err != nil {
				t.Fatal(err)
			}
		})
	}
}

func readDicts(tb testing.TB, zr *zip.Reader) [][]byte {
	var dicts [][]byte
	for _, tt := range zr.File {
		if !strings.HasSuffix(tt.Name, ".dict") {
			continue
		}
		func() {
			r, err := tt.Open()
			if err != nil {
				tb.Fatal(err)
			}
			defer r.Close()
			in, err := io.ReadAll(r)
			if err != nil {
				tb.Fatal(err)
			}
			dicts = append(dicts, in)
		}()
	}
	return dicts
}

// singleSymbolDict is the example dictionary of "Matches into a formatted
// dictionary header" in the reference decoder's decompressor_permissive.md.
// Its sequence tables each hold one symbol: literal length 0, offset code 0
// and match length 3.
var singleSymbolDict = []byte("\x37\xa4\x30\xec\x01\x00\x00\x00\x80\x10\xf0\x03\xf0\x03\xf0\x03" +
	"\x04\x00\x00\x00\x04\x00\x00\x00\x04\x00\x00\x00" + strings.Repeat("A", 16))

func TestEncoderSingleSymbolDict(t *testing.T) {
	dec, err := NewReader(nil, WithDecoderDicts(singleSymbolDict))
	if err != nil {
		t.Fatal(err)
	}
	defer dec.Close()
	text, err := os.ReadFile("../testdata/Mark.Twain-Tom.Sawyer.txt")
	if err != nil {
		t.Fatal(err)
	}
	for level := SpeedFastest; level < speedLast; level++ {
		enc, err := NewWriter(nil, WithEncoderDict(singleSymbolDict), WithEncoderLevel(level))
		if err != nil {
			t.Fatal(err)
		}
		for _, in := range []string{"AAAA", strings.Repeat("A", 100), strings.Repeat("AAAB", 100), string(text[:20000])} {
			got, err := dec.DecodeAll(enc.EncodeAll([]byte(in), nil), nil)
			if err != nil || string(got) != in {
				t.Errorf("level %v, %d bytes: round trip failed: %v", level, len(in), err)
			}
		}
		enc.Close()
	}
}

// Test decoding of zstd --patch-from output.
func TestDecoderRawDict(t *testing.T) {
	t.Parallel()

	dict, err := os.ReadFile("testdata/delta/source.txt")
	if err != nil {
		t.Fatal(err)
	}

	delta, err := os.Open("testdata/delta/target.txt.zst")
	if err != nil {
		t.Fatal(err)
	}
	defer delta.Close()

	dec, err := NewReader(delta, WithDecoderDictRaw(0, dict))
	if err != nil {
		t.Fatal(err)
	}

	out, err := io.ReadAll(dec)
	if err != nil {
		t.Fatal(err)
	}

	ref, err := os.ReadFile("testdata/delta/target.txt")
	if err != nil {
		t.Fatal(err)
	}

	if !bytes.Equal(out, ref) {
		t.Errorf("mismatch: got %q, wanted %q", out, ref)
	}
}

// Dictionaries have the sequence table limits of blocks: offset tables up
// to accuracy log 8. Encoders and decoders load them the same way.
func TestDictOffsetTableLog(t *testing.T) {
	dict := func(offsets string) []byte {
		return []byte("\x37\xa4\x30\xec\x01\x00\x00\x00\x80\x10" + offsets + "\x10\x3f\x10\x3f" +
			"\x04\x00\x00\x00\x04\x00\x00\x00\x04\x00\x00\x00" + strings.Repeat("A", 16))
	}
	// Offset tables of two symbols with equal probability.
	for _, tt := range []struct {
		name    string
		offsets string
		ok      bool
	}{
		{"log-8", "\x13\xf8\x0f", true},
		{"log-9", "\x14\xf0\x3f", false},
	} {
		t.Run(tt.name, func(t *testing.T) {
			dec, err := NewReader(nil, WithDecoderDicts(dict(tt.offsets)))
			if err == nil {
				dec.Close()
			}
			if (err == nil) != tt.ok {
				t.Errorf("WithDecoderDicts: got %v", err)
			}
			enc, err := NewWriter(nil, WithEncoderDict(dict(tt.offsets)))
			if err == nil {
				enc.Close()
			}
			if (err == nil) != tt.ok {
				t.Errorf("WithEncoderDict: got %v", err)
			}
		})
	}
}

// TestEncoderDictResetDifferentContent verifies that ResetWithOptions correctly
// handles switching between raw dicts that share the same ID but have different
// content lengths. Previously, the encoder cached dict tables by ID only, so a
// shorter dict reusing the same ID would leave stale table entries pointing
// beyond the new (shorter) history, causing an out-of-bounds panic in matchlen.
func TestEncoderDictResetDifferentContent(t *testing.T) {
	// Two raw dicts: same ID, different content lengths.
	longDict := make([]byte, 700)
	for i := range longDict {
		longDict[i] = byte(i * 3)
	}
	shortDict := make([]byte, 120)
	for i := range shortDict {
		shortDict[i] = byte(i * 7)
	}

	const dictID = 42
	// Payload reuses bytes from the tail of longDict (beyond shortDict's length).
	// This makes stale dict table entries match during encoding, triggering the
	// out-of-bounds access when the encoder uses the stale offset.
	payload := make([]byte, 200)
	copy(payload, longDict[500:])

	for level := SpeedFastest; level < speedLast; level++ {
		t.Run(level.String(), func(t *testing.T) {
			enc, err := NewWriter(nil, WithEncoderConcurrency(1), WithEncoderLevel(level), WithEncoderDictRaw(dictID, longDict))
			if err != nil {
				t.Fatal(err)
			}

			// Encode with long dict first to populate table entries at high offsets.
			enc.EncodeAll(payload, nil)

			// Switch to shorter dict with same ID. This must rebuild the tables.
			if err := enc.ResetWithOptions(nil, WithEncoderDictRaw(dictID, shortDict)); err != nil {
				t.Fatal(err)
			}
			compressed := enc.EncodeAll(payload, nil)

			// Verify round-trip with matching dict.
			dec, err := NewReader(nil, WithDecoderConcurrency(1), WithDecoderDictRaw(dictID, shortDict))
			if err != nil {
				t.Fatal(err)
			}
			defer dec.Close()
			got, err := dec.DecodeAll(compressed, nil)
			if err != nil {
				t.Fatal(err)
			}
			if !bytes.Equal(got, payload) {
				t.Errorf("round-trip mismatch: got %q, want %q", got, payload)
			}
		})
	}
}

// TestEncoderDictAddViaReset verifies that adding/removing a dict via
// ResetWithOptions works (requires recreating the encoder type).
func TestEncoderDictAddViaReset(t *testing.T) {
	dict := make([]byte, 120)
	for i := range dict {
		dict[i] = byte(i)
	}
	payload := []byte("hello world, this is a test payload!!")

	for level := SpeedFastest; level < speedLast; level++ {
		t.Run("nil-to-dict/"+level.String(), func(t *testing.T) {
			enc, err := NewWriter(nil, WithEncoderConcurrency(1), WithEncoderLevel(level))
			if err != nil {
				t.Fatal(err)
			}
			if err := enc.ResetWithOptions(nil, WithEncoderDictRaw(42, dict)); err != nil {
				t.Fatal(err)
			}
			compressed := enc.EncodeAll(payload, nil)

			dec, err := NewReader(nil, WithDecoderConcurrency(1), WithDecoderDictRaw(42, dict))
			if err != nil {
				t.Fatal(err)
			}
			defer dec.Close()
			got, err := dec.DecodeAll(compressed, nil)
			if err != nil {
				t.Fatal(err)
			}
			if !bytes.Equal(got, payload) {
				t.Errorf("round-trip mismatch: got %q, want %q", got, payload)
			}
		})

		t.Run("dict-to-nil/"+level.String(), func(t *testing.T) {
			enc, err := NewWriter(nil, WithEncoderConcurrency(1), WithEncoderLevel(level), WithEncoderDictRaw(42, dict))
			if err != nil {
				t.Fatal(err)
			}
			if err := enc.ResetWithOptions(nil, WithEncoderDictDelete()); err != nil {
				t.Fatal(err)
			}
			compressed := enc.EncodeAll(payload, nil)

			dec, err := NewReader(nil, WithDecoderConcurrency(1))
			if err != nil {
				t.Fatal(err)
			}
			defer dec.Close()
			got, err := dec.DecodeAll(compressed, nil)
			if err != nil {
				t.Fatal(err)
			}
			if !bytes.Equal(got, payload) {
				t.Errorf("round-trip mismatch: got %q, want %q", got, payload)
			}
		})

		t.Run("streaming-dict-to-nil/"+level.String(), func(t *testing.T) {
			var buf bytes.Buffer
			enc, err := NewWriter(&buf, WithEncoderConcurrency(2), WithEncoderLevel(level), WithEncoderDictRaw(42, dict))
			if err != nil {
				t.Fatal(err)
			}
			enc.Close()

			buf.Reset()
			if err := enc.ResetWithOptions(&buf, WithEncoderDictDelete()); err != nil {
				t.Fatal(err)
			}
			_, err = enc.Write(payload)
			if err != nil {
				t.Fatal(err)
			}
			if err := enc.Close(); err != nil {
				t.Fatal(err)
			}

			dec, err := NewReader(nil, WithDecoderConcurrency(1))
			if err != nil {
				t.Fatal(err)
			}
			defer dec.Close()
			got, err := dec.DecodeAll(buf.Bytes(), nil)
			if err != nil {
				t.Fatal(err)
			}
			if !bytes.Equal(got, payload) {
				t.Errorf("round-trip mismatch: got %q, want %q", got, payload)
			}
		})
	}
}

// TestDecoderDictHistory checks which dictionary bytes frames can match.
// The formatted dictionary is the example of "Matches into a formatted
// dictionary header" in the reference decoder's decompressor_permissive.md,
// with two-symbol FSE tables: a 28-byte header, then 16 bytes of content.
func TestDecoderDictHistory(t *testing.T) {
	content := strings.Repeat("A", 16)
	formatted := []byte("\x37\xa4\x30\xec\x01\x00\x00\x00\x80\x10\x10\x3f\x10\x3f\x10\x3f" +
		"\x04\x00\x00\x00\x04\x00\x00\x00\x04\x00\x00\x00" + content)
	// match returns a frame with dictionary ID id, none if 0, holding a
	// single block with no literals and one 4-byte match at offset off.
	match := func(id byte, off int) []byte {
		frame := []byte{0x28, 0xb5, 0x2f, 0xfd, 0, 0}
		if id != 0 {
			frame = []byte{0x28, 0xb5, 0x2f, 0xfd, 3, 0, id, 0, 0, 0}
		}
		// With RLE codes, the bitstream is just the offset value's extra bits
		// below the end mark, which is the offset value itself.
		v := off + 3
		return append(frame, 0x3d, 0, 0, 0, 1, 0x54, 0, byte(bits.Len(uint(v))-1), 1, byte(v))
	}
	tests := []struct {
		name   string
		opts   []DOption
		frames [][]byte
		want   string // empty when decoding must fail
		err    error  // the error, if a specific one
	}{
		{"content", []DOption{WithDecoderDicts(formatted)}, [][]byte{match(1, 16)}, "AAAA", nil},
		{"before-content", []DOption{WithDecoderDicts(formatted)}, [][]byte{match(1, 17)}, "", nil},
		{"magic", []DOption{WithDecoderDicts(formatted)}, [][]byte{match(1, 44)}, "", nil},
		{"raw-magic", []DOption{WithDecoderDictRaw(1, formatted)}, [][]byte{match(1, 44)}, string(formatted[:4]), nil},
		{"unknown-id", []DOption{WithDecoderDicts(formatted)}, [][]byte{match(2, 16)}, "", ErrUnknownDictionary},
		// A frame without ID doesn't use the dictionary of the previous frame.
		{"no-id", []DOption{WithDecoderDicts(formatted)}, [][]byte{match(1, 16), match(0, 16)}, "", nil},
		{"id-0", []DOption{WithDecoderDicts(formatted), WithDecoderDictRaw(0, []byte(strings.Repeat("B", 16)))},
			[][]byte{match(1, 16), match(0, 16)}, "AAAABBBB", nil},
	}
	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			check := func(what string, got []byte, err error) {
				t.Helper()
				if tt.want == "" {
					if err == nil || tt.err != nil && !errors.Is(err, tt.err) {
						t.Errorf("%s: got %q, %v, want an error", what, got, err)
					}
				} else if err != nil || string(got) != tt.want {
					t.Errorf("%s: got %q, %v, want %q", what, got, err, tt.want)
				}
			}
			in := bytes.Join(tt.frames, nil)
			for _, c := range []int{1, 4} {
				dec, err := NewReader(nil, append([]DOption{WithDecoderConcurrency(c)}, tt.opts...)...)
				if err != nil {
					t.Fatal(err)
				}
				got, err := dec.DecodeAll(in, nil)
				check(fmt.Sprintf("DecodeAll, concurrency %d", c), got, err)
				if err := dec.Reset(bytes.NewReader(in)); err != nil {
					t.Fatal(err)
				}
				got, err = io.ReadAll(dec)
				check(fmt.Sprintf("stream, concurrency %d", c), got, err)
				dec.Close()
			}
		})
	}
}

// TestSharedDecoderTrainedDictRace verifies concurrent DecodeAll on one Decoder
// that holds a trained dictionary does not race on dict.litEnc (gh-1180).
func TestSharedDecoderTrainedDictRace(t *testing.T) {
	weights := map[byte]int{'e': 40, 't': 20, 'a': 12, 'o': 8, 'i': 6, 'n': 5, 's': 4, 'h': 3, 'r': 2}
	var alphabet []byte
	for c, n := range weights {
		for range n {
			alphabet = append(alphabet, c)
		}
	}
	sample := func(rng *rand.Rand, n int) []byte {
		b := make([]byte, n)
		for i := range b {
			b[i] = alphabet[rng.Intn(len(alphabet))]
		}
		return b
	}

	rng := rand.New(rand.NewSource(2000))
	samples := make([][]byte, 2000)
	for i := range samples {
		samples[i] = sample(rng, 32+rng.Intn(200))
	}
	dict, err := BuildDict(BuildDictOptions{
		ID:       12345,
		Contents: samples,
		History:  sample(rng, 12<<10),
		Offsets:  [3]int{1, 4, 8},
	})
	if err != nil {
		t.Fatal(err)
	}

	enc, err := NewWriter(nil, WithEncoderDict(dict), WithEncoderConcurrency(1))
	if err != nil {
		t.Fatal(err)
	}
	nFrames := 400
	iters := 3000
	goroutines := 48
	if testing.Short() {
		nFrames = 80
		iters = 200
		goroutines = 8
	}
	frames := make([][]byte, nFrames)
	plains := make([][]byte, nFrames)
	for i := 0; i < nFrames; i++ {
		pt := sample(rng, 200+rng.Intn(800))
		frames[i] = enc.EncodeAll(pt, nil)
		plains[i] = pt
	}
	enc.Close()

	dec, err := NewReader(nil, WithDecoderDicts(dict))
	if err != nil {
		t.Fatal(err)
	}
	defer dec.Close()

	var wg sync.WaitGroup
	for g := 0; g < goroutines; g++ {
		wg.Add(1)
		go func(seed int) {
			defer wg.Done()
			r := rand.New(rand.NewSource(int64(seed)))
			for i := 0; i < iters; i++ {
				idx := r.Intn(len(frames))
				out, err := dec.DecodeAll(frames[idx], nil)
				if err != nil {
					t.Errorf("decode error: %v", err)
					return
				}
				if !bytes.Equal(out, plains[idx]) {
					t.Errorf("output mismatch")
					return
				}
			}
		}(g + 1)
	}
	wg.Wait()
}

// hideLen wraps a reader so the decoder cannot detect a *bytes.Reader and take
// the small-buffer sync path; this forces the concurrent streaming decode path.
type hideLen struct{ r io.Reader }

func (h hideLen) Read(p []byte) (int, error) { return h.r.Read(p) }

// TestDecoderDictReuseAfterLargeStream verifies that streaming-decoding a
// dictionary-compressed frame whose output exceeds the window does not corrupt
// the registered dictionary for later decodes on the same decoder.
func TestDecoderDictReuseAfterLargeStream(t *testing.T) {
	rng := rand.New(rand.NewSource(1))
	dictContent := make([]byte, 8<<10)
	rng.Read(dictContent)
	const dictID = 12345
	const windowSize = 256 << 10

	// The payload starts with the dictionary content (so the encoder emits a
	// match into the dictionary) and is long enough that decoded history
	// exceeds the window while compressed blocks are still being executed.
	payload := bytes.Repeat(dictContent, 2*windowSize/len(dictContent))

	enc, err := NewWriter(nil, WithEncoderDictRaw(dictID, dictContent), WithWindowSize(windowSize))
	if err != nil {
		t.Fatal(err)
	}
	frame := enc.EncodeAll(payload, nil)
	enc.Close()

	dec, err := NewReader(nil, WithDecoderDictRaw(dictID, dictContent))
	if err != nil {
		t.Fatal(err)
	}
	defer dec.Close()

	for i := range 3 {
		if err := dec.Reset(hideLen{bytes.NewReader(frame)}); err != nil {
			t.Fatalf("reset %d: %v", i, err)
		}
		got, err := io.ReadAll(dec)
		if err != nil {
			t.Fatalf("decode %d of a valid dictionary frame failed: %v", i, err)
		}
		if !bytes.Equal(got, payload) {
			t.Fatalf("decode %d: output mismatch: got %d bytes, want %d", i, len(got), len(payload))
		}
	}
}

// TestDecoderDictPastWindow checks that matches can reach the dictionary
// only until more than a window of the frame, here 1 KiB, was decoded.
func TestDecoderDictPastWindow(t *testing.T) {
	// frame returns a frame with raw blocks of the sizes in raw, then a block
	// with one 4-byte match at offset off.
	frame := func(off int, raw ...int) []byte {
		f := []byte{0x28, 0xb5, 0x2f, 0xfd, 3, 0, 1, 0, 0, 0}
		for _, n := range raw {
			f = append(f, byte(n<<3), byte(n>>5), byte(n>>13))
			f = append(f, bytes.Repeat([]byte("x"), n)...)
		}
		// With RLE codes, the bitstream is the offset value, its top bit the end mark.
		v := off + 3
		code := bits.Len(uint(v)) - 1
		bs := []byte{byte(v), byte(v >> 8)}[:code/8+1]
		f = append(f, byte((6+len(bs))<<3|5), 0, 0, 0, 1, 0x54, 0, byte(code), 1)
		return append(f, bs...)
	}
	x := strings.Repeat("x", 1024)
	tests := []struct {
		name string
		in   []byte
		want string // empty when decoding must fail
	}{
		{"within", frame(1000+16, 1000), x[:1000] + "AAAA"},
		{"at-window", frame(1024+16, 1024), x + "AAAA"},
		{"past-window", frame(1032+16, 1024, 8), ""},
		{"past-window-last", frame(1032+1, 1024, 8), ""},
		{"far", frame(2048+16, 1024, 1024), ""},
		{"history", frame(1024, 1024, 1024), x + x + "xxxx"},
		// Only output of the frame itself counts.
		{"second-frame", append(frame(1024, 1024, 1024), frame(1000+16, 1000)...), x + x + "xxxx" + x[:1000] + "AAAA"},
	}
	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			for _, c := range []int{1, 4} {
				dec, err := NewReader(nil, WithDecoderConcurrency(c), WithDecoderDictRaw(1, []byte(strings.Repeat("A", 16))))
				if err != nil {
					t.Fatal(err)
				}
				// check compares got with tt.want after prefix.
				check := func(what, prefix string, got []byte, err error) {
					t.Helper()
					if tt.want == "" && err == nil || tt.want != "" && (err != nil || string(got) != prefix+tt.want) {
						t.Errorf("%s, concurrency %d: got %d bytes, %v, want %d bytes", what, c, len(got), err, len(prefix+tt.want))
					}
				}
				got, err := dec.DecodeAll(tt.in, nil)
				check("DecodeAll", "", got, err)
				got, err = dec.DecodeAll(tt.in, []byte("dst"))
				check("DecodeAll to dst", "dst", got, err)
				if err := dec.Reset(bytes.NewReader(tt.in)); err != nil {
					t.Fatal(err)
				}
				got, err = io.ReadAll(dec)
				check("stream", "", got, err)
				dec.Close()
			}
		})
	}
}

func TestEncoderDictSeedsSequenceTables(t *testing.T) {
	initPredefined()
	zr := testCreateZipReader("testdata/dict-tests-small.zip", t)
	for _, tt := range zr.File {
		if !strings.HasSuffix(tt.Name, ".dict") {
			continue
		}
		r, err := tt.Open()
		if err != nil {
			t.Fatal(err)
		}
		in, err := io.ReadAll(r)
		r.Close()
		if err != nil {
			t.Fatal(err)
		}
		d, err := loadDict(in)
		if err != nil {
			t.Fatal(err)
		}
		var blk blockEnc
		blk.init()
		blk.initNewEncode()
		blk.coders.seedPrevFromDict(d)
		for _, tc := range []struct {
			name string
			enc  *fseEncoder
			dec  *fseDecoder
		}{
			{"ll", blk.coders.llPrev, d.llDec.fse},
			{"ml", blk.coders.mlPrev, d.mlDec.fse},
			{"of", blk.coders.ofPrev, d.ofDec.fse},
		} {
			t.Run(tt.Name+"/"+tc.name, func(t *testing.T) {
				if tc.enc.symbolLen != tc.dec.symbolLen || tc.enc.actualTableLog != tc.dec.actualTableLog {
					t.Fatalf("got symbolLen %d tableLog %d, want %d %d", tc.enc.symbolLen, tc.enc.actualTableLog, tc.dec.symbolLen, tc.dec.actualTableLog)
				}
				if tc.enc.norm != tc.dec.norm {
					t.Fatal("normalized counts differ from dictionary")
				}
				// A histogram shaped like the table must be encodable with it.
				hist := make([]uint32, tc.enc.symbolLen)
				for i, v := range tc.enc.norm[:tc.enc.symbolLen] {
					if v != 0 {
						hist[i] = 1
					}
				}
				if tc.enc.approxSize(hist) == math.MaxUint32 {
					t.Fatal("seeded table cannot be reused")
				}
			})
		}
	}
}

func TestEncoderChooseCompWithDictTables(t *testing.T) {
	initPredefined()
	zr := testCreateZipReader("testdata/dict-tests-small.zip", t)
	var d *dict
	for _, f := range zr.File {
		if f.Name != "d0.dict" {
			continue
		}
		r, err := f.Open()
		if err != nil {
			t.Fatal(err)
		}
		in, err := io.ReadAll(r)
		r.Close()
		if err != nil {
			t.Fatal(err)
		}
		d, err = loadDict(in)
		if err != nil {
			t.Fatal(err)
		}
	}
	if d == nil {
		t.Fatal("d0.dict not found")
	}
	for _, tc := range []struct {
		name   string
		table  tableIndex
		counts map[uint8]uint32
		margin uint32 // bytes
		want   seqCompMode
	}{
		// Final state flush makes the dictionary's larger table cost more.
		{"ml-flush", tableMatchLengths, map[uint8]uint32{9: 1, 10: 1}, 0, compModePredefined},
		{"of-flush", tableOffsets, map[uint8]uint32{8: 1, 15: 1}, 0, compModePredefined},
		// A new table beats a poorly fitting dictionary table on its exact header size.
		{"ll-new", tableLiteralLengths, map[uint8]uint32{3: 1, 4: 5}, 0, compModeFSE},
		{"of-new", tableOffsets, map[uint8]uint32{0: 5, 3: 1}, 0, compModeFSE},
		// Unless it saves less than the margin.
		{"ll-margin", tableLiteralLengths, map[uint8]uint32{3: 1, 4: 5}, 16, compModeRepeat},
		{"of-margin", tableOffsets, map[uint8]uint32{0: 5, 3: 1}, 16, compModeRepeat},
		// Here a new table saves 13 bytes, too many for a lower bound to decide.
		{"ll-above-margin", tableLiteralLengths, map[uint8]uint32{0: 40, 1: 30, 2: 20, 3: 10, 4: 50, 5: 5}, 8, compModeFSE},
		{"ll-below-margin", tableLiteralLengths, map[uint8]uint32{0: 40, 1: 30, 2: 20, 3: 10, 4: 50, 5: 5}, 16, compModeRepeat},
		// Within the margin, a predefined table smaller than the dictionary's wins.
		{"of-new-not-predef", tableOffsets, map[uint8]uint32{1: 2, 2: 17, 5: 17, 6: 51, 10: 10}, 0, compModeFSE},
		{"of-margin-predef", tableOffsets, map[uint8]uint32{1: 2, 2: 17, 5: 17, 6: 51, 10: 10}, 32, compModePredefined},
		// A fitting dictionary table is reused.
		{"ml-repeat", tableMatchLengths, map[uint8]uint32{3: 1, 6: 1}, 0, compModeRepeat},
		{"of-repeat", tableOffsets, map[uint8]uint32{10: 1, 11: 1}, 0, compModeRepeat},
	} {
		t.Run(tc.name, func(t *testing.T) {
			var blk blockEnc
			blk.init()
			blk.initNewEncode()
			blk.coders.seedPrevFromDict(d)
			blk.seqMargin = tc.margin * 8
			prev := map[tableIndex]*fseEncoder{
				tableLiteralLengths: blk.coders.llPrev,
				tableOffsets:        blk.coders.ofPrev,
				tableMatchLengths:   blk.coders.mlPrev,
			}[tc.table]

			cur := &fseEncoder{}
			h := cur.Histogram()
			var maxSym uint8
			var maxCount, total int
			for s, v := range tc.counts {
				h[s] = v
				maxSym = max(maxSym, s)
				maxCount = max(maxCount, int(v))
				total += int(v)
			}
			cur.HistogramFinished(maxSym, maxCount)
			_, got, _, err := blk.chooseComp(total, nil, cur, prev, &fsePredefEnc[tc.table], maxSym, maxEncTableLog)
			if err != nil {
				t.Fatal(err)
			}
			if got != tc.want {
				t.Fatalf("got mode %d, want %d", got, tc.want)
			}
		})
	}
}

// The first block of a dictionary frame keeps the dictionary's literal and
// sequence tables unless a new one saves the level's margin.
func TestEncoderDictMargin(t *testing.T) {
	dicts := readDicts(t, testCreateZipReader("testdata/dict-tests-small.zip", t))
	d, err := loadDict(dicts[0])
	if err != nil {
		t.Fatal(err)
	}
	text, err := os.ReadFile("../testdata/Mark.Twain-Tom.Sawyer.txt")
	if err != nil {
		t.Fatal(err)
	}
	src := text[:2048]
	noise := make([]byte, 512)
	rand.New(rand.NewSource(1)).Read(noise)
	dec, err := NewReader(nil, WithDecoderConcurrency(1), WithDecoderDicts(dicts[0]))
	if err != nil {
		t.Fatal(err)
	}
	defer dec.Close()
	for _, level := range []EncoderLevel{SpeedFastest, SpeedDefault, SpeedBetterCompression} {
		t.Run(level.String(), func(t *testing.T) {
			var o encoderOptions
			o.setDefault()
			o.level, o.dict = level, d
			e := o.encoder()
			encode := func(src []byte, noMargin bool) *blockEnc {
				e.Reset(d, false)
				blk := e.Block()
				if noMargin {
					blk.dictMargin = 0
				}
				e.Encode(blk, src)
				blk.last = true
				if err := blk.encode(src, false, false); err != nil {
					t.Fatal(err)
				}
				return blk
			}
			base := slices.Clone(encode(src, true).output)
			blk := encode(src, false)
			out, margin := blk.output, blk.dictMargin
			nBase, n := testNewTables(base), testNewTables(out)
			if nBase == 0 {
				t.Fatal("no new tables without a margin; the test needs other input")
			}
			if n >= nBase || len(out)-len(base) >= margin*(nBase-n) {
				t.Fatalf("margin %d: %d new tables, %d bytes; without margin %d tables, %d bytes", margin, n, len(out), nBase, len(base))
			}
			// The literal table doesn't flip for this input, so check that
			// the margin reaches it, with and without sequences. Without, the
			// literals are compressed as with WithAllLitEntropyCompression.
			if blk.litEnc.ReuseMargin != margin {
				t.Fatalf("literal margin %d, want %d", blk.litEnc.ReuseMargin, margin)
			}
			// The next block of the frame has no dictionary tables to keep.
			blk.reset(nil)
			blk.pushOffsets()
			e.Encode(blk, src)
			if err := blk.encode(src, false, false); err != nil {
				t.Fatal(err)
			}
			if blk.litEnc.ReuseMargin != 0 || blk.seqMargin != 0 {
				t.Fatalf("second block: margins %d and %d bits, want 0", blk.litEnc.ReuseMargin, blk.seqMargin)
			}
			if blk = encode(noise, false); len(blk.sequences) != 0 || blk.litEnc.ReuseMargin != margin {
				t.Fatalf("%d sequences, literal margin %d, want 0 and %d", len(blk.sequences), blk.litEnc.ReuseMargin, margin)
			}
			enc, err := NewWriter(nil, WithEncoderLevel(level), WithEncoderDict(dicts[0]), WithEncoderConcurrency(1))
			if err != nil {
				t.Fatal(err)
			}
			defer enc.Close()
			roundTrip(t, dec, enc.EncodeAll(src, nil), src)
			roundTrip(t, dec, enc.EncodeAll(noise, nil), noise)
		})
	}
}

// The streaming Writer's first block starts from the dictionary's tables,
// so it encodes like the block of EncodeAll.
func TestEncoderDictWriterFirstBlock(t *testing.T) {
	dicts := readDicts(t, testCreateZipReader("testdata/dict-tests-small.zip", t))
	text, err := os.ReadFile("../testdata/Mark.Twain-Tom.Sawyer.txt")
	if err != nil {
		t.Fatal(err)
	}
	src := text[:2048]
	d, err := loadDict(dicts[0])
	if err != nil {
		t.Fatal(err)
	}
	// fit has literals as the dictionary's Huffman table expects, and repeats.
	var bits [256]uint8
	d.litEnc.TableBits(&bits)
	var syms []byte
	maxBits := slices.Max(bits[:])
	for s, n := range bits {
		if n > 0 {
			syms = append(syms, bytes.Repeat([]byte{byte(s)}, 1<<(maxBits-n))...)
		}
	}
	rng := rand.New(rand.NewSource(1))
	var fit []byte
	for len(fit) < 3000 {
		if len(fit) > 64 && rng.Intn(32) == 0 {
			o := rng.Intn(len(fit) - 16)
			fit = append(fit, fit[o:o+16]...)
			continue
		}
		fit = append(fit, syms[rng.Intn(len(syms))])
	}
	dec, err := NewReader(nil, WithDecoderConcurrency(1), WithDecoderDicts(dicts[0]))
	if err != nil {
		t.Fatal(err)
	}
	defer dec.Close()
	// blocks returns the blocks of frame f, without their last flag.
	blocks := func(f []byte) [][]byte {
		var h Header
		if err := h.Decode(f); err != nil {
			t.Fatal(err)
		}
		var bs [][]byte
		for b := f[h.HeaderSize:]; len(b) >= 3; {
			hdr := uint32(b[0]) | uint32(b[1])<<8 | uint32(b[2])<<16
			n := int(hdr >> 3)
			if blockType(hdr>>1&3) == blockTypeRLE {
				n = 1
			}
			blk := slices.Clone(b[:3+n])
			blk[0] &^= 1
			bs = append(bs, blk)
			if hdr&1 != 0 {
				break
			}
			b = b[3+n:]
		}
		return bs
	}
	for level := SpeedFastest; level < speedLast; level++ {
		var tiny [2][]byte
		for _, conc := range []int{1, 2} {
			t.Run(fmt.Sprintf("%s/conc%d", level, conc), func(t *testing.T) {
				enc, err := NewWriter(nil, WithEncoderLevel(level), WithEncoderDict(dicts[0]), WithEncoderConcurrency(conc))
				if err != nil {
					t.Fatal(err)
				}
				defer enc.Close()
				// Flush writes each piece as a block, where Close alone would use EncodeAll.
				stream := func(pieces ...[]byte) []byte {
					var buf bytes.Buffer
					enc.Reset(&buf)
					for _, p := range pieces {
						if _, err := enc.Write(p); err != nil {
							t.Fatal(err)
						}
						if err := enc.Flush(); err != nil {
							t.Fatal(err)
						}
					}
					if err := enc.Close(); err != nil {
						t.Fatal(err)
					}
					roundTrip(t, dec, buf.Bytes(), bytes.Join(pieces, nil))
					return buf.Bytes()
				}
				// A tiny first block is stored raw, so the next block still
				// starts from the dictionary's tables. This must be the
				// writer's first frame, before its blocks have swapped roles.
				tiny[conc-1] = stream(src[:5], src)
				bs := blocks(stream(fit[:5], fit))
				if len(bs) < 2 || blockType(bs[0][0]>>1&3) != blockTypeRaw || literalsBlockType(bs[1][3]&3) != literalsBlockTreeless {
					t.Errorf("want a raw block, then one with the dictionary's literal table; got %d blocks", len(bs))
				}
				want := blocks(enc.EncodeAll(src, nil))[0]
				if got := blocks(stream(src))[0]; !bytes.Equal(got, want) {
					t.Errorf("first block is %d bytes, EncodeAll gives %d", len(got), len(want))
				}
			})
		}
		// With the same margin, as at concurrency 1.
		if !bytes.Equal(tiny[0], tiny[1]) {
			t.Errorf("%s: after a tiny first block, concurrency 1 and 2 encode differently", level)
		}
	}
}

// testNewTables returns how many Huffman and FSE tables block b defines.
func testNewTables(b []byte) int {
	if blockType(b[0]>>1&3) != blockTypeCompressed {
		return 0
	}
	b = b[3:]
	v := uint64(b[0]) | uint64(b[1])<<8 | uint64(b[2])<<16 | uint64(b[3])<<24 | uint64(b[4])<<32
	lt, sf := literalsBlockType(v&3), v>>2&3
	var hdr, size int
	switch {
	case lt <= literalsBlockRLE && sf == 1:
		hdr, size = 2, int(v>>4&0xfff)
	case lt <= literalsBlockRLE && sf == 3:
		hdr, size = 3, int(v>>4&0xfffff)
	case lt <= literalsBlockRLE:
		hdr, size = 1, int(v>>3&0x1f)
	case sf <= 1:
		hdr, size = 3, int(v>>14&0x3ff)
	case sf == 2:
		hdr, size = 4, int(v>>18&0x3fff)
	default:
		hdr, size = 5, int(v>>22&0x3ffff)
	}
	if lt == literalsBlockRLE {
		size = 1
	}
	n := 0
	if lt == literalsBlockCompressed {
		n++
	}
	b = b[hdr+size:]
	switch {
	case b[0] == 0:
		return n
	case b[0] < 128:
		b = b[1:]
	case b[0] < 255:
		b = b[2:]
	default:
		b = b[3:]
	}
	for _, shift := range []uint{6, 4, 2} {
		if seqCompMode(b[0]>>shift&3) == compModeFSE {
			n++
		}
	}
	return n
}

// testEncodeFrame encodes src as a frame with e and d, sizing tables for hint.
func testEncodeFrame(e encoder, d *dict, src []byte, hint int64) []byte {
	fh := frameHeader{ContentSize: uint64(len(src)), WindowSize: uint32(e.WindowSize(int64(len(src)))), DictID: d.ID()}
	e.WindowSize(hint)
	e.Reset(d, false)
	blk := e.Block()
	dst := fh.appendTo(nil)
	for len(src) > 0 {
		todo := src[:min(len(src), int(fh.WindowSize), maxCompressedBlockSize)]
		src = src[len(todo):]
		blk.pushOffsets()
		e.Encode(blk, todo)
		blk.last = len(src) == 0
		if err := blk.encode(todo, false, false); err != nil {
			panic(err)
		}
		dst = append(dst, blk.output...)
		blk.reset(nil)
	}
	return dst
}

// The ultra encoder saves the tables of a dictionary loaded twice with the
// same table size and restores them in later frames. Every frame of the same
// input and table size must encode alike, whatever the encoder did before.
func TestEncoderUltraDictTables(t *testing.T) {
	text, err := os.ReadFile("../testdata/Mark.Twain-Tom.Sawyer.txt")
	if err != nil {
		t.Fatal(err)
	}
	dA := &dict{id: 1, content: text[:160<<10], offsets: [3]int{1, 4, 8}}
	// Same ID, so only the pointer tells the dictionaries apart.
	dB := &dict{id: 1, content: text[160<<10 : 320<<10], offsets: [3]int{1, 4, 8}}
	// Fills over half of the hash table at the 1M window, which is saved whole.
	dR := &dict{id: 2, content: appendRandom(nil, rand.New(rand.NewSource(1)), 120<<10), offsets: [3]int{1, 4, 8}}
	// Matches near the end of the dictionaries, and beyond a 64K window.
	src := append(append([]byte{}, text[40<<10:42<<10]...), text[150<<10:152<<10]...)
	big := text[100<<10:]

	// The 64K window is smaller than the dictionaries and their trees.
	for _, window := range []int32{1 << 16, 1 << 20} {
		t.Run(fmt.Sprint("window", window>>10, "K"), func(t *testing.T) {
			newEnc := func() *ultraEncoder {
				return &ultraEncoder{fastBase: fastBase{maxMatchOff: window, bufferReset: math.MaxInt32 - 2*window}}
			}
			e := newEnc()
			check := func(name string, d *dict, in []byte, hint int64, want []byte) {
				t.Helper()
				got := testEncodeFrame(e, d, in, hint)
				opts := []DOption{WithDecoderConcurrency(1)}
				if d != nil {
					opts = append(opts, WithDecoderDictRaw(d.id, d.content))
				}
				dec, err := NewReader(nil, opts...)
				if err != nil {
					t.Fatal(err)
				}
				defer dec.Close()
				decoded, err := dec.DecodeAll(got, nil)
				if err != nil {
					t.Fatalf("%s: %v", name, err)
				}
				if !bytes.Equal(decoded, in) {
					t.Fatalf("%s: round trip mismatch", name)
				}
				if want != nil && !bytes.Equal(got, want) {
					t.Fatalf("%s: got %d bytes, want %d bytes as from a new encoder", name, len(got), len(want))
				}
			}
			hint := int64(len(src))
			wantA := testEncodeFrame(newEnc(), dA, src, hint)
			wantB := testEncodeFrame(newEnc(), dB, src, hint)
			wantL := testEncodeFrame(newEnc(), dA, src, 8<<20)
			srcR := append(append([]byte{}, dR.content[50<<10:52<<10]...), dR.content[110<<10:112<<10]...)
			wantR := testEncodeFrame(newEnc(), dR, srcR, hint)

			check("load", dA, src, hint, wantA)
			check("save", dA, src, hint, wantA)
			check("restore", dA, src, hint, wantA)
			check("no dict", nil, big, 0, nil)
			check("restore after no dict", dA, src, hint, wantA)
			check("same ID", dB, src, hint, wantB)
			check("dict multi block", dA, big, 0, nil)
			check("reload", dA, src, hint, wantA)
			check("save after multi block", dA, src, hint, wantA)
			check("restore after multi block", dA, src, hint, wantA)
			check("large tables", dA, src, 8<<20, wantL)
			check("reload on dirty tables", dA, src, hint, wantA)
			for _, name := range []string{"load", "save", "restore"} {
				check("random "+name, dR, srcR, hint, wantR)
			}

			// Overflow when the next frame starts.
			reset := e.bufferReset
			e.bufferReset = e.cur + int32(len(e.hist))
			check("clear", dA, src, hint, wantA)
			e.bufferReset = reset
			check("no dict", nil, big, 0, nil)
			check("save after clear", dA, src, hint, wantA)
			check("restore after clear", dA, src, hint, wantA)

			// Overflow before loading the dictionary.
			end := e.cur + int32(len(e.hist))
			e.bufferReset = end + int32(len(dA.content)+len(src))
			check("rebase", dA, src, hint, wantA)
			if e.cur >= end {
				t.Fatal("no rebase")
			}
			e.bufferReset = reset
			check("save after rebase", dA, src, hint, wantA)
			check("restore after rebase", dA, src, hint, wantA)
		})
	}
}

// Samples start with a match at Offsets[2], which ultra codes as a repeat
// code. BuildDict must count it as that offset, not Offsets[code-1].
func TestBuildDictRepeatOffsets(t *testing.T) {
	text, err := os.ReadFile("../testdata/Mark.Twain-Tom.Sawyer.txt")
	if err != nil {
		t.Fatal(err)
	}
	hist := text[:20<<10]
	var samples [][]byte
	for i := range 16 {
		s := bytes.Repeat(hist[len(hist)-7:], 3)
		samples = append(samples, append(s, text[(30+i)<<10:(31+i)<<10]...))
	}
	d, err := BuildDict(BuildDictOptions{ID: 1, Contents: samples, History: hist, Offsets: [3]int{1, 4, 7}, Level: SpeedUltraCompression})
	if err != nil {
		t.Fatal(err)
	}
	info, err := InspectDictionary(d)
	if err != nil {
		t.Fatal(err)
	}
	if got := info.Offsets()[0]; got != 7 {
		t.Errorf("most used offset %d, want 7", got)
	}
}

func TestDoubleFastEncoderDictDirtyShards(t *testing.T) {
	text, err := os.ReadFile("../testdata/Mark.Twain-Tom.Sawyer.txt")
	if err != nil {
		t.Fatal(err)
	}

	const window = 8 << 20
	for _, dictSize := range []int{16 << 10, 112 << 10} {
		t.Run(fmt.Sprintf("dict=%dKiB", dictSize>>10), func(t *testing.T) {
			d := &dict{id: 1, content: text[:dictSize], offsets: [3]int{1, 4, 8}}
			e := &doubleFastEncoderDict{}
			e.maxMatchOff = window
			e.bufferReset = math.MaxInt32 - 2*window

			check := func(name string) {
				t.Helper()
				if e.allDirty {
					t.Errorf("%s: allDirty = true, want false", name)
				}
				e.Reset(d, true)
				if !slices.Equal(e.table[:], e.dictTable) {
					t.Fatalf("%s: short table not restored to dictTable after Reset", name)
				}
				if !slices.Equal(e.longTable[:], e.dictLongTable) {
					t.Fatalf("%s: long table not restored to dictLongTable after Reset", name)
				}
			}

			// Single small block.
			e.Reset(d, true)
			e.Encode(e.Block(), text[len(text)-128:])
			check("single")

			// Multi-block frame with small blocks.
			e.Reset(d, false)
			blk := e.Block()
			for i := range 3 {
				start := len(text) - (3-i)*64
				e.Encode(blk, text[start:start+64])
				blk.reset(nil)
			}
			check("multiblock")
		})
	}
}

func TestFastBaseHistDictReuse(t *testing.T) {
	text, err := os.ReadFile("../testdata/Mark.Twain-Tom.Sawyer.txt")
	if err != nil {
		t.Fatal(err)
	}
	const window = 128 << 10
	d1 := &dict{id: 1, content: text[:32<<10], offsets: [3]int{1, 4, 8}}
	d2 := &dict{id: 2, content: text[40<<10 : 80<<10], offsets: [3]int{1, 4, 8}}
	b := &fastBase{maxMatchOff: window, bufferReset: math.MaxInt32 - 2*window, lowMem: true}

	b.resetBase(d1, true)
	if b.histDict != d1 || !bytes.Equal(b.hist, d1.content) {
		t.Fatal("initial reset did not load d1")
	}
	b.addBlock(text[100<<10 : 100<<10+1024])
	b.resetBase(d1, true)
	if b.histDict != d1 || !bytes.Equal(b.hist, d1.content) {
		t.Fatal("same-dict reset did not restore d1")
	}

	// Trigger addBlock move-down; histDict must invalidate.
	b.resetBase(d1, false)
	for len(b.hist)+maxCompressedBlockSize <= cap(b.hist) {
		b.addBlock(text[:maxCompressedBlockSize])
	}
	b.addBlock(text[:maxCompressedBlockSize])
	if b.histDict != nil {
		t.Fatal("histDict not invalidated on addBlock move-down")
	}
	b.resetBase(d1, true)
	if !bytes.Equal(b.hist, d1.content) {
		t.Fatal("d1 not restored after move-down")
	}

	b.resetBase(d2, true)
	if b.histDict != d2 || !bytes.Equal(b.hist, d2.content) {
		t.Fatal("dict swap failed")
	}
	b.resetBase(nil, true)
	if b.histDict != nil || len(b.hist) != 0 {
		t.Fatal("nil dict did not clear histDict")
	}

	b.resetBase(d1, true)
	prefix := make([]byte, 64, 128)
	b.resetBasePrefix(prefix)
	if b.histDict != nil {
		t.Fatal("resetBasePrefix did not invalidate histDict")
	}
	b.resetBase(d1, true)
	if b.histDict != d1 || !bytes.Equal(b.hist, d1.content) {
		t.Fatal("d1 not restored after resetBasePrefix")
	}
}

func TestDictEncoderDirtyRestore(t *testing.T) {
	initPredefined()
	text, err := os.ReadFile("../testdata/Mark.Twain-Tom.Sawyer.txt")
	if err != nil {
		t.Fatal(err)
	}
	const window = 8 << 20
	d1 := &dict{id: 1, content: text[:32<<10], offsets: [3]int{1, 4, 8}}
	d2 := &dict{id: 2, content: text[40<<10 : 56<<10], offsets: [3]int{1, 4, 8}}
	inputs := [][]byte{
		text[len(text)-8:],             // tiny (< minNonLiteralBlockSize)
		text[len(text)-256:],           // small (entry log / rehash)
		bytes.Repeat([]byte{'A'}, 128), // RLE
		text[100<<10 : 100<<10+20<<10], // medium (overflows entry log / >16 KiB)
		text[100<<10 : 100<<10+48<<10], // medium-large (<=64 KiB)
		text[100<<10 : 100<<10+80<<10], // >64 KiB (full copy fallback)
		text[len(text)-512:],           // small again after fallback
	}

	base := fastBase{maxMatchOff: window, bufferReset: math.MaxInt32 - 2*window}
	fast := &fastEncoderDict{fastEncoder: fastEncoder{fastBase: base}}
	dfast := &doubleFastEncoderDict{doubleFastEncoder: doubleFastEncoder{fastEncoder: fastEncoder{fastBase: base}}}
	better := &betterFastEncoderDict{betterFastEncoder: betterFastEncoder{fastBase: base}}
	best := &bestFastEncoder{fastBase: base}

	cases := []struct {
		name     string
		enc      encoder
		tablesOK func() bool
		extra    func(t *testing.T)
	}{
		{
			name:     "fast",
			enc:      fast,
			tablesOK: func() bool { return slices.Equal(fast.table[:], fast.dictTable) },
		},
		{
			name: "doubleFast",
			enc:  dfast,
			tablesOK: func() bool {
				return slices.Equal(dfast.table[:], dfast.dictTable) && slices.Equal(dfast.longTable[:], dfast.dictLongTable)
			},
		},
		{
			name: "better",
			enc:  better,
			tablesOK: func() bool {
				return slices.Equal(better.table[:], better.dictTable) && slices.Equal(better.longTable[:], better.dictLongTable)
			},
		},
		{
			name: "best",
			enc:  best,
			tablesOK: func() bool {
				return slices.Equal(best.table[:], best.dictTable) && slices.Equal(best.longTable[:], best.dictLongTable)
			},
			extra: func(t *testing.T) {
				// Multi-block stream and ResetPrefix must restore cleanly.
				best.Reset(d1, false)
				blk := best.Block()
				best.Encode(blk, inputs[1])
				blk.reset(nil)
				best.Encode(blk, inputs[2])
				best.Reset(d1, true)
				if !slices.Equal(best.table[:], best.dictTable) || !slices.Equal(best.longTable[:], best.dictLongTable) {
					t.Fatal("tables not restored after multi-block")
				}
				prefix := make([]byte, 64, 128)
				copy(prefix, text[:64])
				best.ResetPrefix(prefix)
				best.Reset(d1, true)
				if !slices.Equal(best.table[:], best.dictTable) || !slices.Equal(best.longTable[:], best.dictLongTable) {
					t.Fatal("tables not restored after ResetPrefix")
				}
				const w = 32 << 10
				mb := &bestFastEncoder{fastBase: fastBase{maxMatchOff: w, bufferReset: math.MaxInt32 - 2*w, lowMem: true}}
				mb.Reset(d1, false)
				for i := range 5 {
					blk := mb.Block()
					blk.reset(nil)
					mb.Encode(blk, text[(64+32*i)<<10:(96+32*i)<<10])
				}
				mb.Reset(d1, true)
				if !slices.Equal(mb.table[:], mb.dictTable) || !slices.Equal(mb.longTable[:], mb.dictLongTable) {
					t.Fatal("tables not restored after history move-down")
				}
			},
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			for _, d := range []*dict{d1, d2, d1} {
				for i, in := range inputs {
					tc.enc.Reset(d, true)
					tc.enc.Encode(tc.enc.Block(), in)
					tc.enc.Reset(d, true)
					if !tc.tablesOK() {
						t.Fatalf("input %d: tables not restored", i)
					}
				}
			}
			tc.enc.Reset(nil, true)
			tc.enc.Encode(tc.enc.Block(), inputs[1])
			tc.enc.Reset(d1, true)
			if !tc.tablesOK() {
				t.Fatal("tables not restored after Reset(nil)")
			}
			if tc.extra != nil {
				tc.extra(t)
			}
		})
	}
}

func TestEncoder_DictSmallAndLargeBlocks(t *testing.T) {
	text, err := os.ReadFile("../testdata/Mark.Twain-Tom.Sawyer.txt")
	if err != nil {
		t.Fatal(err)
	}
	for len(text) < 256<<10 {
		text = append(text, text...)
	}
	makeDict := func(id uint32, off int) []byte {
		t.Helper()
		d, err := BuildDict(BuildDictOptions{
			ID:       id,
			Contents: [][]byte{text[off+16<<10 : off+20<<10], text[off+20<<10 : off+24<<10], text[off+24<<10 : off+28<<10]},
			History:  text[off : off+16<<10],
			Offsets:  [3]int{1, 4, 8},
		})
		if err != nil {
			t.Fatal(err)
		}
		return d
	}
	d1, d2, rawDict := makeDict(1, 0), makeDict(2, 32<<10), text[:8<<10]

	dec, err := NewReader(nil, WithDecoderConcurrency(1), WithDecoderDicts(d1, d2))
	if err != nil {
		t.Fatal(err)
	}
	defer dec.Close()
	decRaw, err := NewReader(nil, WithDecoderConcurrency(1), WithDecoderDictRaw(0, rawDict))
	if err != nil {
		t.Fatal(err)
	}
	defer decRaw.Close()

	sizes := []int{0, 1, 15, 16, 64, 1 << 10, 5872, 16 << 10, (64 << 10) - 1, 64 << 10, (64 << 10) + 1, 128 << 10, 256 << 10}
	streamSizes := []int{0, 15, 1 << 10, (64 << 10) - 1, 64 << 10, (64 << 10) + 1, 128 << 10, 256 << 10}

	for level := SpeedFastest; level < speedLast; level++ {
		if isRaceTest && level >= SpeedBestCompression && testing.Short() {
			break
		}
		t.Run(level.String(), func(t *testing.T) {
			enc, err := NewWriter(nil, WithEncoderLevel(level), WithEncoderDict(d1), WithEncoderConcurrency(1))
			if err != nil {
				t.Fatal(err)
			}
			defer enc.Close()

			// Boundary sizes, determinism, and small <-> large transitions.
			for _, sz := range sizes {
				in := text[:sz]
				out1 := enc.EncodeAll(in, nil)
				out2 := enc.EncodeAll(in, nil)
				if !bytes.Equal(out1, out2) {
					t.Fatalf("non-deterministic EncodeAll at len=%d", sz)
				}
				roundTrip(t, dec, out1, in)
			}
			for _, sz := range []int{64, (64 << 10) + 1, 5872, 128 << 10, 16, 64 << 10, 1 << 10} {
				roundTrip(t, dec, enc.EncodeAll(text[:sz], nil), text[:sz])
			}

			// Multi-block streaming across 64 KiB and 128 KiB boundaries.
			var buf1, buf2 bytes.Buffer
			for _, sz := range streamSizes {
				in := text[:sz]
				for _, dst := range []*bytes.Buffer{&buf1, &buf2} {
					dst.Reset()
					enc.Reset(dst)
					for rem := in; len(rem) > 0; {
						n := min(len(rem), 30000)
						if _, err := enc.Write(rem[:n]); err != nil {
							t.Fatal(err)
						}
						rem = rem[n:]
					}
					if err := enc.Close(); err != nil {
						t.Fatal(err)
					}
				}
				if !bytes.Equal(buf1.Bytes(), buf2.Bytes()) {
					t.Fatalf("non-deterministic streaming at len=%d", sz)
				}
				roundTrip(t, dec, buf1.Bytes(), in)
			}

			// Dict lifecycle: d1 -> nil -> d2 -> d1.
			for _, step := range []struct {
				opt EOption
				szs []int
			}{
				{WithEncoderDictDelete(), []int{4 << 10, 70 << 10}},
				{WithEncoderDict(d2), []int{4 << 10}},
				{WithEncoderDict(d1), []int{4 << 10}},
			} {
				if err := enc.ResetWithOptions(nil, step.opt); err != nil {
					t.Fatal(err)
				}
				for _, sz := range step.szs {
					roundTrip(t, dec, enc.EncodeAll(text[:sz], nil), text[:sz])
				}
			}

			// Options matrix: small window, lowMem, concurrency 4, raw ID-0 dict.
			for _, oc := range []struct {
				name string
				opts []EOption
				d    *Decoder
			}{
				{"win16k", []EOption{WithEncoderDict(d1), WithWindowSize(16 << 10), WithEncoderConcurrency(1)}, dec},
				{"lowmem", []EOption{WithEncoderDict(d1), WithLowerEncoderMem(true), WithEncoderConcurrency(1)}, dec},
				{"conc4", []EOption{WithEncoderDict(d1), WithEncoderConcurrency(4)}, dec},
				{"rawID0", []EOption{WithEncoderDictRaw(0, rawDict), WithEncoderConcurrency(1)}, decRaw},
			} {
				e, err := NewWriter(nil, append([]EOption{WithEncoderLevel(level)}, oc.opts...)...)
				if err != nil {
					t.Fatalf("%s: %v", oc.name, err)
				}
				for _, sz := range []int{16, 4 << 10, (64 << 10) + 1, 1 << 10} {
					roundTrip(t, oc.d, e.EncodeAll(text[:sz], nil), text[:sz])
				}
				e.Close()
			}
		})
	}
}

func roundTrip(t *testing.T, d *Decoder, encoded, want []byte) {
	t.Helper()
	got, err := d.DecodeAll(encoded, nil)
	if err != nil {
		t.Fatalf("DecodeAll(len=%d): %v", len(want), err)
	}
	if !bytes.Equal(got, want) {
		t.Fatalf("roundtrip mismatch for len=%d", len(want))
	}
}

func makeShortMatchCorpus(tokenLen, count int) (hist, src []byte) {
	rng := rand.New(rand.NewSource(int64(tokenLen*100 + count)))
	tok := make([]byte, tokenLen)
	for i := range count {
		for j := range tok {
			tok[j] = byte(0x21 + rng.Intn(0x5e))
		}
		hist = append(hist, byte(0x80+rng.Intn(0x40)))
		if i&1 == 1 {
			hist = append(hist, byte(0x80+rng.Intn(0x40)))
		}
		hist = append(append(hist, tok...), byte(0x80+rng.Intn(0x40)))
		src = append(append(append(src, byte(0xc0+rng.Intn(0x40))), tok...), byte(0xc0+rng.Intn(0x40)))
	}
	return hist, append(src, make([]byte, 16)...)
}

func TestDoubleFastEncoderDictShortMatches(t *testing.T) {
	must := func(err error) {
		t.Helper()
		if err != nil {
			t.Fatal(err)
		}
	}
	d5, src5 := makeShortMatchCorpus(5, 48)
	d6, src6 := makeShortMatchCorpus(6, 48)
	d7, src7 := makeShortMatchCorpus(7, 48)
	dec, err := NewReader(nil, WithDecoderConcurrency(1), WithDecoderDictRaw(5, d5), WithDecoderDictRaw(6, d6), WithDecoderDictRaw(7, d7))
	must(err)
	defer dec.Close()
	enc, err := NewWriter(nil, WithEncoderLevel(SpeedDefault), WithEncoderConcurrency(1), WithEncoderDictRaw(5, d5))
	must(err)
	defer enc.Close()

	// Exercise 5/6/7-byte dict matches and lifecycle (d5 -> nil -> d5 -> d6 -> d7 -> d5).
	for i, tc := range []struct {
		opt       EOption
		src       []byte
		wantMatch bool
	}{
		{nil, src5, true},
		{WithEncoderDictDelete(), src5, false},
		{WithEncoderDictRaw(5, d5), src5, true},
		{WithEncoderDictRaw(6, d6), src6, true},
		{WithEncoderDictRaw(7, d7), src7, true},
		{WithEncoderDictRaw(5, d5), src5, true},
	} {
		if tc.opt != nil {
			must(enc.ResetWithOptions(nil, tc.opt))
		}
		out := enc.EncodeAll(tc.src, nil)
		roundTrip(t, dec, out, tc.src)
		if tc.wantMatch && len(out) >= len(tc.src)-64 {
			t.Fatalf("step %d: short dict match missed (%d >= %d-64)", i, len(out), len(tc.src))
		}
	}

	// Edge dictionary lengths, direct Reset(nil)->Reset(d) reuse, and len==8 5-byte windows.
	var o encoderOptions
	o.setDefault()
	o.level = SpeedDefault
	for _, dictLen := range []int{0, 4, 7, 8, 9, 16, 64 << 10} {
		rng := rand.New(rand.NewSource(int64(dictLen + 1)))
		dictContent, src := make([]byte, dictLen), make([]byte, 64)
		for i := range dictContent {
			dictContent[i] = byte(0x21 + rng.Intn(0x5e))
		}
		for i := range src {
			src[i] = byte(0xc0 + rng.Intn(0x40))
		}
		if dictLen >= 5 {
			copy(src[8:], dictContent[dictLen-5:])
		}
		must(enc.ResetWithOptions(nil, WithEncoderDictRaw(1, dictContent)))
		must(dec.ResetWithOptions(nil, WithDecoderDictRaw(1, dictContent)))
		roundTrip(t, dec, enc.EncodeAll(src, nil), src)
		roundTrip(t, dec, enc.EncodeAll(src, nil), src)
		if dictLen < 8 {
			roundTrip(t, dec, enc.EncodeAll(src5, nil), src5)
			roundTrip(t, dec, enc.EncodeAll(d5, nil), d5)
		}
		if dictLen == 8 {
			raw := &dict{id: 1, content: dictContent, offsets: [3]int{1, 4, 8}}
			o.dict = raw
			de := o.encoder()
			de.Reset(raw, true)
			de.Reset(nil, true) // dictChanged == false && allDirty == true on next Reset(raw)
			for off := 0; off <= 3; off++ {
				copy(src[8:], dictContent[off:off+5])
				de.Reset(raw, true)
				blk := de.Block()
				de.Encode(blk, src)
				if len(blk.sequences) == 0 {
					t.Fatalf("dictLen=8: window [%d:%d] produced 0 sequences", off, off+5)
				}
			}
		}
	}

	// Verify dictLongTable indexes offset 0 and the main loop when dictTable is overwritten.
	longDict := []byte("ABCDE111_FGHIJ222_ABCDE999_FGHIJ999_")
	longSrc := []byte("\xc0\xc1\xc2\xc3\xc4\xc5\xc6\xc7ABCDE111\xc8\xc9\xca\xcb\xcc\xcd\xce\xcfFGHIJ222\xd0\xd1\xd2\xd3\xd4\xd5\xd6\xd7\xd8\xd9\xda\xdb\xdc\xdd\xde\xdf")
	must(enc.ResetWithOptions(nil, WithEncoderDictRaw(1, longDict)))
	must(dec.ResetWithOptions(nil, WithDecoderDictRaw(1, longDict)))
	roundTrip(t, dec, enc.EncodeAll(longSrc, nil), longSrc)
	rawLong := &dict{id: 1, content: longDict, offsets: [3]int{1, 4, 8}}
	o.dict = rawLong
	de := o.encoder()
	de.Reset(rawLong, true)
	blk := de.Block()
	de.Encode(blk, longSrc)
	if len(blk.sequences) != 2 || blk.sequences[0].matchLen+zstdMinMatch < 8 || blk.sequences[1].matchLen+zstdMinMatch < 8 {
		t.Fatalf("dictLongTable missed 8-byte match: %+v", blk.sequences)
	}
}
