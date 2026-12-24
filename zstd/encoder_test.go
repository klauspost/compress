// Copyright 2019+ Klaus Post. All rights reserved.
// License information can be found in the LICENSE file.
// Based on work by Yann Collet, released under BSD License.

package zstd

import (
	"bytes"
	"errors"
	"fmt"
	"io"
	"math/rand"
	"os"
	"path/filepath"
	"reflect"
	"runtime"
	"slices"
	"strings"
	"sync"
	"sync/atomic"
	"testing"
	"testing/iotest"
	"testing/synctest"
	"time"
	"weak"

	"github.com/klauspost/compress/huff0"
	"github.com/klauspost/compress/internal/cpuinfo"
	"github.com/klauspost/compress/internal/silesiatest"
	"github.com/klauspost/compress/zip"
	"github.com/klauspost/compress/zstd/internal/xxhash"
)

var testWindowSizes = []int{MinWindowSize, 1 << 16, 1 << 22, 1 << 24}

// The ultra level is slow, so it gets a reduced test matrix.
var (
	ultraTestWindowSizes = []int{1 << 16, 8 << 20}
	ultraTestOpts        = map[string]bool{"default": true, "lowmem": true, "nolit": true, "1seg": true, "conc": true}
)

type testEncOpt struct {
	name  string
	level EncoderLevel
	o     []EOption
}

// testWindows returns the window sizes to test level with.
func testWindows(level EncoderLevel) []int {
	if level == SpeedUltraCompression {
		return ultraTestWindowSizes
	}
	return testWindowSizes
}

func getEncOpts(cMax int) []testEncOpt {
	var o []testEncOpt
	for level := speedNotSet + 1; level < speedLast; level++ {
		if isRaceTest && level >= SpeedBestCompression {
			break
		}
		for conc := 1; conc <= 4; conc *= 2 {
			if level == SpeedUltraCompression && conc > 2 {
				break
			}
			for _, wind := range testWindows(level) {
				addOpt := func(name string, options ...EOption) {
					if level == SpeedUltraCompression && !ultraTestOpts[name] {
						return
					}
					opts := append([]EOption(nil), WithEncoderLevel(level), WithEncoderConcurrency(conc), WithWindowSize(wind))
					name = fmt.Sprintf("%s-c%d-w%dk-%s", level.String(), conc, wind/1024, name)
					o = append(o, testEncOpt{name: name, level: level, o: append(opts, options...)})
				}
				addOpt("default")
				if testing.Short() {
					break
				}
				addOpt("nocrc", WithEncoderCRC(false))
				addOpt("lowmem", WithLowerEncoderMem(true))
				addOpt("alllit", WithAllLitEntropyCompression(true))
				addOpt("nolit", WithNoEntropyCompression(true))
				addOpt("pad1k", WithEncoderPadding(1024))
				addOpt("zerof", WithZeroFrames(true))
				addOpt("1seg", WithSingleSegment(true))
				addOpt("conc", WithConcurrentBlocks(true))
			}
			if testing.Short() && conc == 2 {
				break
			}
			if conc >= cMax {
				break
			}
		}
	}
	return o
}

func TestEncoder_EncodeAllSimple(t *testing.T) {
	in, err := os.ReadFile("testdata/z000028")
	if err != nil {
		t.Fatal(err)
	}
	dec, err := NewReader(nil)
	if err != nil {
		t.Fatal(err)
	}
	defer dec.Close()

	in = append(in, in...)
	for _, opts := range getEncOpts(4) {
		t.Run(opts.name, func(t *testing.T) {
			runtime.GC()
			e, err := NewWriter(nil, opts.o...)
			if err != nil {
				t.Fatal(err)
			}
			defer e.Close()
			start := time.Now()
			dst := e.EncodeAll(in, nil)
			//t.Log("Simple Encoder len", len(in), "-> zstd len", len(dst))
			mbpersec := (float64(len(in)) / (1024 * 1024)) / (float64(time.Since(start)) / (float64(time.Second)))
			t.Logf("Encoded %d bytes with %.2f MB/s", len(in), mbpersec)

			decoded, err := dec.DecodeAll(dst, nil)
			if err != nil {
				t.Error(err, len(decoded))
			}
			if !bytes.Equal(decoded, in) {
				os.WriteFile("testdata/"+t.Name()+"-z000028.got", decoded, os.ModePerm)
				os.WriteFile("testdata/"+t.Name()+"-z000028.want", in, os.ModePerm)
				t.Fatal("Decoded does not match")
			}
			//t.Log("Encoded content matched")
		})
	}
}

func TestEncoder_EncodeAllConcurrent(t *testing.T) {
	in, err := os.ReadFile("testdata/z000028")
	if err != nil {
		t.Fatal(err)
	}
	in = append(in, in...)

	// When running race no more than 8k goroutines allowed.
	n := 400 / runtime.GOMAXPROCS(0)
	if testing.Short() {
		n = 20 / runtime.GOMAXPROCS(0)
	}
	dec, err := NewReader(nil)
	if err != nil {
		t.Fatal(err)
	}
	defer dec.Close()
	for _, opts := range getEncOpts(2) {
		t.Run(opts.name, func(t *testing.T) {
			rng := rand.New(rand.NewSource(0x1337))
			e, err := NewWriter(nil, opts.o...)
			if err != nil {
				t.Fatal(err)
			}
			defer e.Close()
			n := n
			if opts.level == SpeedUltraCompression {
				n = min(n, 8)
			}
			var wg sync.WaitGroup
			wg.Add(n)
			for i := 0; i < n; i++ {
				in := in[rng.Int()&1023:]
				in = in[:rng.Intn(len(in))]
				go func() {
					defer wg.Done()
					dst := e.EncodeAll(in, nil)
					if len(dst) > e.MaxEncodedSize(len(in)) {
						t.Errorf("max encoded size for %v: got: %d, want max: %d", len(in), len(dst), e.MaxEncodedSize(len(in)))
					}
					//t.Log("Simple Encoder len", len(in), "-> zstd len", len(dst))
					decoded, err := dec.DecodeAll(dst, nil)
					if err != nil {
						t.Error(err, len(decoded))
					}
					if !bytes.Equal(decoded, in) {
						//os.WriteFile("testdata/"+t.Name()+"-z000028.got", decoded, os.ModePerm)
						//os.WriteFile("testdata/"+t.Name()+"-z000028.want", in, os.ModePerm)
						t.Error("Decoded does not match")
						return
					}
				}()
			}
			wg.Wait()
			//t.Log("Encoded content matched.", n, "goroutines")
		})
	}
}

func TestEncoder_EncodeAllEncodeXML(t *testing.T) {
	f, err := os.Open("testdata/xml.zst")
	if err != nil {
		t.Fatal(err)
	}
	defer f.Close()

	dec, err := NewReader(f)
	if err != nil {
		t.Fatal(err)
	}
	defer dec.Close()
	in, err := io.ReadAll(dec)
	if err != nil {
		t.Fatal(err)
	}
	if testing.Short() {
		in = in[:10000]
	}

	for level := speedNotSet + 1; level < speedLast; level++ {
		t.Run(level.String(), func(t *testing.T) {
			if isRaceTest && level >= SpeedBestCompression {
				t.SkipNow()
			}
			in := in
			if level == SpeedUltraCompression {
				in = in[:min(len(in), 512<<10)]
			}
			e, err := NewWriter(nil, WithEncoderLevel(level))
			if err != nil {
				t.Fatal(err)
			}
			defer e.Close()
			start := time.Now()
			dst := e.EncodeAll(in, nil)
			if len(dst) > e.MaxEncodedSize(len(in)) {
				t.Errorf("max encoded size for %v: got: %d, want max: %d", len(in), len(dst), e.MaxEncodedSize(len(in)))
			}
			//t.Log("Simple Encoder len", len(in), "-> zstd len", len(dst))
			mbpersec := (float64(len(in)) / (1024 * 1024)) / (float64(time.Since(start)) / (float64(time.Second)))
			t.Logf("Encoded %d bytes with %.2f MB/s", len(in), mbpersec)

			decoded, err := dec.DecodeAll(dst, nil)
			if err != nil {
				t.Error(err, len(decoded))
			}
			if !bytes.Equal(decoded, in) {
				os.WriteFile("testdata/"+t.Name()+"-xml.got", decoded, os.ModePerm)
				t.Error("Decoded does not match")
				return
			}
			//t.Log("Encoded content matched")
		})
	}
}

// TestEncoderLongOffsetSequence makes a sequence with more than 56 extra
// bits (32K+ literals, 64K+ match, offset over 2^26), which the sequence
// encoder has to split.
func TestEncoderLongOffsetSequence(t *testing.T) {
	if testing.Short() || isRaceTest {
		t.Skip("large input")
	}
	const window = 1 << 27
	rng := rand.New(rand.NewSource(1))
	a := make([]byte, 100_000)
	rng.Read(a)
	lits := make([]byte, 32_800)
	rng.Read(lits)
	// Start the literals on a block boundary so the sequence fits in one
	// block, and end with a short match: the last sequence is encoded apart.
	in := make([]byte, 513*maxCompressedBlockSize, 513*maxCompressedBlockSize+len(lits)+98_100)
	copy(in, a)
	in = append(in, lits...)
	in = append(in, a[:98_000]...)
	in = append(in, lits[:100]...)

	dec, err := NewReader(nil, WithDecoderMaxWindow(window))
	if err != nil {
		t.Fatal(err)
	}
	defer dec.Close()
	for level := speedNotSet + 1; level < speedLast; level++ {
		t.Run(level.String(), func(t *testing.T) {
			enc, err := NewWriter(nil, WithEncoderLevel(level), WithWindowSize(window), WithEncoderConcurrency(1))
			if err != nil {
				t.Fatal(err)
			}
			defer enc.Close()
			got, err := dec.DecodeAll(enc.EncodeAll(in, nil), nil)
			if err != nil {
				t.Fatal(err)
			}
			if !bytes.Equal(got, in) {
				t.Fatal("decoded does not match")
			}
		})
	}
}

func appendRandom(dst []byte, rng *rand.Rand, n int) []byte {
	dst = append(dst, make([]byte, n)...)
	rng.Read(dst[len(dst)-n:])
	return dst
}

// appendPeriodic appends n bytes that repeat the previous period bytes,
// with about one random change per period.
func appendPeriodic(dst []byte, rng *rand.Rand, n, period int) []byte {
	for range n {
		c := dst[len(dst)-period]
		if rng.Intn(period) == 0 {
			c = byte(rng.Intn(256))
		}
		dst = append(dst, c)
	}
	return dst
}

// TestEncoderInPlace checks that encoding blocks where they are gives the
// same output as copying them into the history, also after the copy has moved
// the window down.
func TestEncoderInPlace(t *testing.T) {
	initPredefined()
	const block = 64 << 10
	n := 2 << 20
	if testing.Short() {
		n = 512 << 10
	}
	rng := rand.New(rand.NewSource(1))
	src := appendRandom(nil, rng, 4<<10)
	for len(src) < n {
		// Short and long distances, some past the 256 KiB window.
		dist := 1 + rng.Intn(min(len(src), 64<<10<<rng.Intn(5)))
		src = appendPeriodic(src, rng, rng.Intn(4<<10), dist)
		src = appendRandom(src, rng, rng.Intn(1<<10))
	}
	for _, level := range []EncoderLevel{SpeedFastest, SpeedDefault, SpeedBetterCompression, SpeedBestCompression, SpeedUltraCompression} {
		for _, lowMem := range []bool{false, true} {
			t.Run(fmt.Sprintf("%v-lowmem-%v", level, lowMem), func(t *testing.T) {
				var o encoderOptions
				o.setDefault()
				o.level, o.windowSize, o.lowMem = level, 256<<10, lowMem
				ref, enc := o.encoder(), o.encoder()
				ref.Reset(nil, false)
				enc.Reset(nil, false)
				enc.inPlace(src[:0])
				for i := 0; i < len(src); i += block {
					b := src[i:min(i+block, len(src))]
					var out [2][]byte
					for j, e := range [2]encoder{ref, enc} {
						blk := e.Block()
						blk.pushOffsets()
						e.Encode(blk, b)
						blk.last = i+block >= len(src)
						if err := blk.encode(b, false, true); err != nil {
							t.Fatal(err)
						}
						out[j] = bytes.Clone(blk.output)
						blk.reset(nil)
					}
					if !bytes.Equal(out[0], out[1]) {
						t.Fatalf("block at %d differs", i)
					}
				}
			})
		}
	}
}

// withMaxInPlaceLen temporarily sets maxInPlaceLen for a test; callers must not use t.Parallel.
func withMaxInPlaceLen(t *testing.T, limit int) {
	t.Helper()
	orig := maxInPlaceLen
	maxInPlaceLen = limit
	t.Cleanup(func() { maxInPlaceLen = orig })
}

// TestEncodeAllInPlace checks that multi-block EncodeAll produces bit-exact
// output when encoding in place, never retains caller src in pooled encoders,
// and handles dictionaries, low-mem, cap fallback, reuse, and mid-frame rebases.
func TestEncodeAllInPlace(t *testing.T) {
	const window = 128 << 10
	rng := rand.New(rand.NewSource(1))
	comp := appendRandom(nil, rng, 4<<10)
	for len(comp) < 384<<10 {
		dist := 1 + rng.Intn(min(len(comp), 64<<10<<rng.Intn(3)))
		comp = appendPeriodic(comp, rng, rng.Intn(4<<10), dist)
		comp = appendRandom(comp, rng, rng.Intn(1<<10))
	}
	incomp := appendRandom(nil, rng, 256<<10)
	small := comp[:4<<10]
	dict := readDicts(t, testCreateZipReader("testdata/dict-tests-small.zip", t))[0]
	levels := []EncoderLevel{SpeedFastest, SpeedDefault, SpeedBetterCompression, SpeedBestCompression, SpeedUltraCompression}

	dec, err := NewReader(nil, WithDecoderDicts(dict))
	if err != nil {
		t.Fatal(err)
	}
	defer dec.Close()

	newEnc := func(t *testing.T, opts ...EOption) *Encoder {
		t.Helper()
		e, err := NewWriter(nil, opts...)
		if err != nil {
			t.Fatal(err)
		}
		t.Cleanup(func() { e.Close() })
		return e
	}

	checkNoRetain := func(t *testing.T, e *Encoder, src []byte, wantNoHist bool) {
		t.Helper()
		enc, _ := e.encoders.Get()
		defer e.encoders.Put(enc)
		base, _ := encoderBase(enc, false)
		if base.inp || base.own != nil {
			t.Fatalf("pooled encoder still in-place: inp=%v own!=nil:%v", base.inp, base.own != nil)
		}
		if wantNoHist && cap(base.hist) != 0 {
			t.Fatalf("in-place EncodeAll allocated hist cap=%d, want 0", cap(base.hist))
		}
		if cap(base.hist) > 0 && len(src) > 0 && &base.hist[:1][0] == &src[0] {
			t.Fatal("pooled encoder hist aliases caller src")
		}
		if blk := enc.Block(); blk != nil && blk.wr.out != nil {
			t.Fatalf("pooled encoder bitWriter retains output slice (cap=%d)", cap(blk.wr.out))
		}
	}

	cases := []struct {
		name                         string
		lowMem, crc, useDict, incomp bool
	}{
		{name: "default", crc: true},
		{name: "lowmem", lowMem: true},
		{name: "dict", crc: true, useDict: true},
		{name: "incomp", crc: true, incomp: true},
	}

	for _, level := range levels {
		t.Run(level.String(), func(t *testing.T) {
			for _, tc := range cases {
				t.Run(tc.name, func(t *testing.T) {
					src := comp
					if tc.incomp {
						src = incomp
					}
					opts := []EOption{
						WithEncoderConcurrency(1), WithEncoderLevel(level), WithWindowSize(window),
						WithLowerEncoderMem(tc.lowMem), WithEncoderCRC(tc.crc),
					}
					if tc.useDict {
						opts = append(opts, WithEncoderDict(dict))
					}

					e := newEnc(t, opts...)
					got := e.EncodeAll(src, nil)
					checkNoRetain(t, e, src, !tc.useDict)
					if decoded, err := dec.DecodeAll(got, nil); err != nil || !bytes.Equal(decoded, src) {
						t.Fatalf("round-trip failed: err=%v equal=%v", err, bytes.Equal(decoded, src))
					}
					withMaxInPlaceLen(t, 0)
					if want := newEnc(t, opts...).EncodeAll(src, nil); !bytes.Equal(got, want) {
						t.Fatalf("in-place (%d bytes) != copying fallback (%d bytes)", len(got), len(want))
					}
				})
			}

			t.Run("reuse", func(t *testing.T) {
				e := newEnc(t, WithEncoderConcurrency(1), WithEncoderLevel(level), WithWindowSize(window))
				var dst []byte
				for i, src := range [][]byte{small, comp, small, incomp, comp} {
					dst = e.EncodeAll(src, dst[:0])
					if got, err := dec.DecodeAll(dst, nil); err != nil || !bytes.Equal(got, src) {
						t.Fatalf("call %d round-trip failed: err=%v", i, err)
					}
					checkNoRetain(t, e, src, false)
				}
			})

			t.Run("cap-fallback", func(t *testing.T) {
				opts := []EOption{WithEncoderConcurrency(1), WithEncoderLevel(level), WithWindowSize(window)}
				want := newEnc(t, opts...).EncodeAll(comp, nil)
				withMaxInPlaceLen(t, 3*window+len(comp))
				e := newEnc(t, opts...)
				got := e.EncodeAll(comp, nil)
				enc, _ := e.encoders.Get()
				base, _ := encoderBase(enc, false)
				histCap := cap(base.hist)
				e.encoders.Put(enc)
				if histCap == 0 {
					t.Fatal("expected copying fallback to allocate hist")
				}
				checkNoRetain(t, e, comp, false)
				if !bytes.Equal(got, want) {
					t.Fatal("cap-fallback output differs from in-place")
				}
			})

			t.Run("mid-frame-rebase", func(t *testing.T) {
				const w = 64 << 10
				src := comp[:256<<10]
				opts := []EOption{WithEncoderConcurrency(1), WithEncoderLevel(level), WithWindowSize(w)}
				want := newEnc(t, opts...).EncodeAll(src, nil)
				e := newEnc(t, opts...)
				e.init.Do(e.initialize)
				enc, _ := e.encoders.Get()
				// 512 KiB ensures both non-ultra and ultra (which parses its first
				// block twice) cross bufferReset mid-frame with len(hist) > 0.
				base, _ := encoderBase(enc, false)
				base.bufferReset = 512 << 10
				e.encoders.Put(enc)

				var dst []byte
				for i := range 3 {
					dst = e.EncodeAll(src, dst[:0])
					if !bytes.Equal(dst, want) {
						t.Fatalf("call %d output differs after mid-frame rebase", i)
					}
					checkNoRetain(t, e, src, true)
				}
			})
		})
	}
}

func TestEncodeAllDoesNotRetainDst(t *testing.T) {
	rng := rand.New(rand.NewSource(42))
	compressible := bytes.Repeat([]byte("the quick brown fox jumps over the lazy dog 0123456789\n"), 200)
	incompressible := make([]byte, 8<<10)
	rng.Read(incompressible)
	rle := bytes.Repeat([]byte{'A'}, 8<<10)
	multiBlock := bytes.Repeat(compressible, 20) // > 128 KiB
	dict := readDicts(t, testCreateZipReader("testdata/dict-tests-small.zip", t))[0]

	levels := []EncoderLevel{
		SpeedFastest,
		SpeedDefault,
		SpeedBetterCompression,
		SpeedBestCompression,
		SpeedUltraCompression,
	}

	cases := []struct {
		name         string
		src          []byte
		lowMem, dict bool
		prefixLen    int
	}{
		{"single_compressible", compressible, false, false, 0},
		{"single_prefix", compressible, false, false, 64},
		{"single_incompressible", incompressible, false, false, 0},
		{"single_rle", rle, false, false, 0},
		{"single_lowmem", compressible, true, false, 0},
		{"single_dict", compressible, false, true, 0},
		{"multi_block", multiBlock, false, false, 0},
	}

	for _, level := range levels {
		t.Run(level.String(), func(t *testing.T) {
			for _, tc := range cases {
				t.Run(tc.name, func(t *testing.T) {
					opts := []EOption{
						WithEncoderConcurrency(1),
						WithEncoderLevel(level),
						WithLowerEncoderMem(tc.lowMem),
					}
					if tc.dict {
						opts = append(opts, WithEncoderDict(dict))
					}
					e, err := NewWriter(nil, opts...)
					if err != nil {
						t.Fatal(err)
					}
					defer e.Close()

					// Allocate a caller-owned buffer larger than the encoded frame so
					// EncodeAll appends in place without reallocating dst.
					var wp weak.Pointer[byte]
					var backingPtr *byte
					func() {
						backing := make([]byte, 1<<20)
						backingPtr = &backing[0]
						wp = weak.Make(backingPtr)
						dst := backing[:tc.prefixLen]
						out := e.EncodeAll(tc.src, dst)
						if len(out) <= tc.prefixLen {
							t.Fatalf("empty encoded output: len=%d", len(out))
						}
						if &out[0] != backingPtr {
							t.Fatal("expected EncodeAll to reuse caller dst backing array")
						}
					}()

					// Deterministic check: inspect pooled worker state directly.
					enc, _ := e.encoders.Get()
					blk := enc.Block()
					wrOut := blk.wr.out
					blkOut := blk.output
					e.encoders.Put(enc)

					if wrOut != nil {
						t.Fatalf("pooled encoder bitWriter retains output slice (cap=%d)", cap(wrOut))
					}
					if cap(blkOut) > 0 && &blkOut[:1][0] == backingPtr {
						t.Fatal("pooled encoder blk.output aliases caller dst")
					}

					// Verify GC can actually reclaim the caller's backing array while e stays alive.
					backingPtr = nil
					for range 10 {
						runtime.GC()
						if wp.Value() == nil {
							break
						}
					}
					if wp.Value() != nil {
						t.Fatal("caller dst backing array was retained after EncodeAll and GC")
					}
					runtime.KeepAlive(e)
				})
			}

			// Steady-state EncodeAll with a reusable dst must stay 0 allocs/op.
			if !isRaceTest && (level == SpeedDefault || level == SpeedBestCompression) {
				t.Run("zero_allocs", func(t *testing.T) {
					e, err := NewWriter(nil, WithEncoderConcurrency(1), WithEncoderLevel(level))
					if err != nil {
						t.Fatal(err)
					}
					defer e.Close()
					dst := make([]byte, 0, e.MaxEncodedSize(len(compressible)))
					dst = e.EncodeAll(compressible, dst[:0])
					allocs := testing.AllocsPerRun(10, func() {
						dst = e.EncodeAll(compressible, dst[:0])
					})
					if allocs != 0 {
						t.Fatalf("EncodeAll allocs = %.0f, want 0", allocs)
					}
				})
			}
		})
	}
}

// encoderBase returns the shared state of enc and, when collectPos is true,
// the positions in its match tables.
func encoderBase(enc encoder, collectPos bool) (*fastBase, []int32) {
	var pos []int32
	switch e := enc.(type) {
	case *fastEncoder:
		if collectPos {
			for _, v := range e.table {
				pos = append(pos, v.offset)
			}
		}
		return &e.fastBase, pos
	case *fastEncoderDict:
		if collectPos {
			panic(fmt.Sprintf("collectPos not supported for %T", enc))
		}
		return &e.fastBase, nil
	case *doubleFastEncoder:
		if collectPos {
			for _, v := range e.table {
				pos = append(pos, v.offset)
			}
			for _, v := range e.longTable {
				pos = append(pos, v.offset)
			}
		}
		return &e.fastBase, pos
	case *doubleFastEncoderDict:
		if collectPos {
			panic(fmt.Sprintf("collectPos not supported for %T", enc))
		}
		return &e.fastBase, nil
	case *betterFastEncoder:
		if collectPos {
			for _, v := range e.table {
				pos = append(pos, v.offset)
			}
			for _, v := range e.longTable {
				pos = append(pos, v.offset, v.prev)
			}
		}
		return &e.fastBase, pos
	case *betterFastEncoderDict:
		if collectPos {
			panic(fmt.Sprintf("collectPos not supported for %T", enc))
		}
		return &e.fastBase, nil
	case *bestFastEncoder:
		if collectPos {
			for _, v := range e.table {
				pos = append(pos, v.offset, v.prev)
			}
			for _, v := range e.longTable {
				pos = append(pos, v.offset, v.prev)
			}
		}
		return &e.fastBase, pos
	case *ultraEncoder:
		if collectPos {
			panic(fmt.Sprintf("collectPos not supported for %T", enc))
		}
		return &e.fastBase, nil
	}
	panic(fmt.Sprintf("unexpected encoder %T", enc))
}

// TestEncoderPrefixRestart encodes a job in place whose history ends at the
// position limit. The next prefix is shorter than the window, so shifting
// the tables would keep entries from just before it, and positions must
// restart instead. Ultra starts frames above all old positions instead.
func TestEncoderPrefixRestart(t *testing.T) {
	initPredefined()
	const window, prefix, job, block = 64 << 10, 32 << 10, 256 << 10, 64 << 10
	rng := rand.New(rand.NewSource(1))
	src := appendRandom(nil, rng, 4<<10)
	for len(src) < prefix+job+block {
		src = appendPeriodic(src, rng, rng.Intn(4<<10), 1+rng.Intn(min(len(src), window)))
		src = appendRandom(src, rng, rng.Intn(1<<10))
	}
	for _, level := range []EncoderLevel{SpeedFastest, SpeedDefault, SpeedBetterCompression, SpeedBestCompression} {
		t.Run(level.String(), func(t *testing.T) {
			var o encoderOptions
			o.setDefault()
			o.level, o.windowSize = level, window
			enc := o.encoder()
			base, _ := encoderBase(enc, false)
			// A new encoder puts the first prefix at the window, so this
			// job's history ends at the limit.
			base.bufferReset = window + prefix + job
			encode := func(hist, blocks []byte) {
				enc.ResetPrefix(hist)
				blk := enc.Block()
				for i := 0; i < len(blocks); i += block {
					blk.pushOffsets()
					enc.Encode(blk, blocks[i:min(i+block, len(blocks))])
					blk.reset(nil)
				}
			}
			encode(src[:prefix:prefix+job], src[prefix:prefix+job])
			enc.inPlace(nil)
			end := prefix + job
			encode(src[job:end:end+block], src[end:end+block])
			_, pos := encoderBase(enc, true)
			for _, p := range pos {
				if p > base.cur-base.maxMatchOff && p < base.cur {
					t.Fatalf("position %d is within the window before the history at %d", p, base.cur)
				}
			}
		})
	}
}

func TestDoubleFastResetPrefixShortMatches(t *testing.T) {
	initPredefined()
	must := func(err error) {
		t.Helper()
		if err != nil {
			t.Fatal(err)
		}
	}
	const window = 64 << 10
	var o encoderOptions
	o.setDefault()
	o.level, o.windowSize = SpeedDefault, window
	enc := o.encoder()

	for _, tokenLen := range []int{5, 6, 7} {
		prefix, src := makeShortMatchCorpus(tokenLen, 48)
		buf := append(append([]byte(nil), prefix...), src...)
		enc.ResetPrefix(buf[:len(prefix):len(buf)])
		blk := enc.Block()
		blk.pushOffsets()
		enc.Encode(blk, buf[len(prefix):])
		if len(blk.sequences) < 12 {
			t.Fatalf("match%d: got %d sequences, want >= 12", tokenLen, len(blk.sequences))
		}
		enc.inPlace(nil)
	}

	dec, err := NewReader(nil, WithDecoderConcurrency(1))
	must(err)
	defer dec.Close()

	// Input must exceed jobSize so job 1 invokes ResetPrefix with job 0's overlap.
	prefix, src := makeShortMatchCorpus(5, 64)
	w, err := NewWriter(nil, WithEncoderLevel(SpeedDefault), WithEncoderConcurrency(2), WithConcurrentBlocks(true), WithWindowSize(16<<10))
	must(err)
	defer w.Close()
	pad := appendRandom(nil, rand.New(rand.NewSource(99)), w.o.jobSize()-len(prefix))
	compress := func(in []byte) []byte {
		var out bytes.Buffer
		w.Reset(&out)
		_, err := w.Write(in)
		must(err)
		must(w.Close())
		return out.Bytes()
	}
	inMatch := append(append(append([]byte(nil), pad...), prefix...), src...)
	inNoMatch := append(append(append([]byte(nil), prefix...), pad...), src...)
	outMatch, outNoMatch := compress(inMatch), compress(inNoMatch)
	roundTrip(t, dec, outMatch, inMatch)
	if len(outMatch) >= len(outNoMatch)-64 {
		t.Fatalf("concurrent-blocks did not match prefix across jobs: match=%d noMatch=%d", len(outMatch), len(outNoMatch))
	}

	hdr := (frameHeader{WindowSize: window}).appendTo(nil)
	for _, prefixLen := range []int{0, 4, 7, 8, 9, 10, 11, 16, 64 << 10} {
		buf := appendRandom(nil, rand.New(rand.NewSource(int64(prefixLen+7))), prefixLen+64)
		if prefixLen == 10 {
			copy(buf[prefixLen+4:], buf[2:10])
			clear(buf[prefixLen+22:]) // ensure block compresses so roundTrip catches wrong offset
		} else if prefixLen >= 8 {
			off := (prefixLen - 8) &^ 3
			copy(buf[prefixLen+4:], buf[off:off+5])
		}
		prefix, src := buf[:prefixLen:len(buf)], buf[prefixLen:]
		enc.ResetPrefix(prefix)
		blk := enc.Block()
		blk.pushOffsets()
		enc.Encode(blk, src)
		if prefixLen == 10 && (len(blk.sequences) == 0 || blk.sequences[0].litLen != 4 || blk.sequences[0].matchLen+zstdMinMatch < 8) {
			t.Fatalf("prefixLen=10: missed 8-byte match at prefix[2:10]: %+v", blk.sequences)
		} else if prefixLen >= 8 && len(blk.sequences) == 0 {
			t.Fatalf("prefixLen=%d: expected prefix match, got 0 sequences", prefixLen)
		}
		blk.last = true
		must(blk.encode(src, false, true))
		base, pos := encoderBase(enc, true)
		for _, p := range pos {
			if (p > base.cur-base.maxMatchOff && p < base.cur) || p >= base.cur+int32(len(buf)) {
				t.Fatalf("prefixLen=%d: invalid table offset %d", prefixLen, p)
			}
		}
		must(dec.ResetWithOptions(nil, WithDecoderDictRaw(0, prefix)))
		roundTrip(t, dec, append(bytes.Clone(hdr), blk.output...), src)
		enc.inPlace(nil)
	}
}

// TestEncoderUltraBlockReps checks that ultra starts blocks after the first
// without repeat offsets: the decoder only learns the offsets of a block if
// the block is written with its sequences, which is decided after parsing.
func TestEncoderUltraBlockReps(t *testing.T) {
	// The window limits blocks to 64 KiB.
	const block = 64 << 10
	rng := rand.New(rand.NewSource(1))
	// Each random block ends in a short match too costly to code, so the
	// block is written raw. The next block repeats its offset after one literal.
	var in []byte
	for range 2 {
		in = appendRandom(in, rng, block-20)
		for range 8 {
			in = append(in, in[len(in)-1000])
		}
		in = appendRandom(in, rng, 13)
		for range 200 {
			in = append(in, in[len(in)-1000])
		}
		in = appendRandom(in, rng, block-201)
	}
	dec, err := NewReader(nil)
	if err != nil {
		t.Fatal(err)
	}
	defer dec.Close()
	newEnc := func(t *testing.T, opts ...EOption) *Encoder {
		e, err := NewWriter(nil, append([]EOption{WithEncoderLevel(SpeedUltraCompression), WithWindowSize(block)}, opts...)...)
		if err != nil {
			t.Fatal(err)
		}
		return e
	}
	stream := func(t *testing.T, e *Encoder, in []byte) []byte {
		var buf bytes.Buffer
		e.Reset(&buf)
		if _, err := e.Write(in); err != nil {
			t.Fatal(err)
		}
		if err := e.Close(); err != nil {
			t.Fatal(err)
		}
		return buf.Bytes()
	}
	check := func(t *testing.T, enc, want []byte) {
		t.Helper()
		got, err := dec.DecodeAll(enc, nil)
		if err != nil {
			t.Fatal(err)
		}
		if !bytes.Equal(got, want) {
			t.Fatal("decoded does not match")
		}
	}
	// The rule is only tested when a raw block is followed by sequences.
	checkRaw := func(t *testing.T, enc, want []byte) {
		t.Helper()
		check(t, enc, want)
		lt, seqs := blockTypes(t, enc, true)
		for i := 1; i < len(lt); i++ {
			if lt[i-1] == -1 && seqs[i] {
				return
			}
		}
		t.Fatalf("no raw block before sequences: literal types %v, sequences %v", lt, seqs)
	}
	t.Run("sync", func(t *testing.T) {
		checkRaw(t, stream(t, newEnc(t, WithEncoderConcurrency(1)), in), in)
	})
	t.Run("async", func(t *testing.T) {
		checkRaw(t, stream(t, newEnc(t, WithEncoderConcurrency(2)), in), in)
	})
	t.Run("encodeall", func(t *testing.T) {
		checkRaw(t, newEnc(t).EncodeAll(in, nil), in)
	})
	t.Run("jobs", func(t *testing.T) {
		// Two jobs.
		in := bytes.Repeat(in, 3)
		checkRaw(t, stream(t, newEnc(t, WithEncoderConcurrency(2), WithConcurrentBlocks(true)), in), in)
	})
	t.Run("jobs-reuse", func(t *testing.T) {
		// Two empty jobs leave both pooled encoders reset for a frame but
		// unused, so the next stream's second job gets one whichever worker
		// takes an encoder first.
		e := newEnc(t, WithEncoderConcurrency(2), WithConcurrentBlocks(true), WithZeroFrames(true))
		for range 2 {
			check(t, stream(t, e, nil), nil)
			if e.state.jobs.jobSeq != 1 {
				t.Fatal("no job for the empty stream")
			}
		}
		// The first job ends with periodic data, the second starts with a run.
		in := appendRandom(nil, rng, e.o.jobSize()-block)
		in = appendPeriodic(in, rng, block, 37)
		in = append(in, 'x')
		in = append(in, bytes.Repeat([]byte{'a'}, 300)...)
		in = appendRandom(in, rng, 1000)
		check(t, stream(t, e, in), in)
	})
}

// forEachEncoder replaces each free encoder of e with what f returns for it.
// It takes them all before putting any back, as the pool hands out the last
// one put back.
func forEachEncoder(e *Encoder, f func(encoder) encoder) {
	e.init.Do(e.initialize)
	encs := make([]encoder, 0, e.encoders.Len())
	for range e.encoders.Len() {
		enc, _ := e.encoders.Get()
		encs = append(encs, enc)
	}
	for _, enc := range encs {
		e.encoders.Put(f(enc))
	}
}

// setUltraBufferReset sets the position limit of e's ultra encoders.
func setUltraBufferReset(e *Encoder, limit int32) {
	forEachEncoder(e, func(enc encoder) encoder {
		enc.(*ultraEncoder).bufferReset = limit
		return enc
	})
	e.state.encoder.(*ultraEncoder).bufferReset = limit
}

// TestEncoderUltraRebase lowers the position limit of ultra encoders, so they
// clear their tables between frames and rebase them within frames.
// Positions are only compared to each other, so the output must not change.
func TestEncoderUltraRebase(t *testing.T) {
	const window = 64 << 10
	rng := rand.New(rand.NewSource(1))
	// Random runs and copies of earlier data from up to a window back.
	in := make([]byte, 0, 1<<20)
	for len(in) < cap(in) {
		n := min(16+rng.Intn(2048), cap(in)-len(in))
		if len(in) < window || rng.Intn(4) == 0 {
			in = appendRandom(in, rng, n)
			continue
		}
		for i := len(in) - 1 - rng.Intn(window-1); n > 0; n-- {
			in = append(in, in[i])
			i++
		}
	}
	dec, err := NewReader(nil)
	if err != nil {
		t.Fatal(err)
	}
	defer dec.Close()

	// check runs f with opts, then again for each position limit,
	// and checks that the outputs are equal and decode to want.
	check := func(t *testing.T, dec *Decoder, limits []int32, want []byte, f func(e *Encoder) []byte, opts ...EOption) {
		t.Helper()
		var ref []byte
		for i, limit := range append([]int32{0}, limits...) {
			e, err := NewWriter(io.Discard, append([]EOption{WithEncoderLevel(SpeedUltraCompression)}, opts...)...)
			if err != nil {
				t.Fatal(err)
			}
			if limit > 0 {
				setUltraBufferReset(e, limit)
			}
			got := f(e)
			if i == 0 {
				ref = got
				continue
			}
			if !bytes.Equal(got, ref) {
				t.Fatalf("limit %d changed the output: %d bytes, want %d", limit, len(got), len(ref))
			}
			dgot, err := dec.DecodeAll(got, nil)
			if err != nil {
				t.Fatal(err)
			}
			if !bytes.Equal(dgot, want) {
				t.Fatal("decoded does not match")
			}
		}
	}
	// The first limit is reached within frames that start at unaligned
	// positions. The second limit resets most frames and rebases almost every block.
	limits := []int32{512 << 10, 256 << 10}
	// sizes are frame or write sizes on both sides of the block size.
	sizes := []int{1 << 10, 100 << 10, 700 << 10, 7, window, window + 1, 300 << 10}
	split := func(b []byte, f func(i int, b []byte)) {
		for i := 0; len(b) > 0; i++ {
			n := min(sizes[i%len(sizes)], len(b))
			f(i, b[:n])
			b = b[n:]
		}
	}
	t.Run("stream", func(t *testing.T) {
		check(t, dec, limits, in, func(e *Encoder) []byte {
			var buf bytes.Buffer
			split(in, func(_ int, b []byte) {
				e.Reset(&buf)
				if _, err := e.Write(b); err != nil {
					t.Fatal(err)
				}
				if err := e.Close(); err != nil {
					t.Fatal(err)
				}
			})
			return buf.Bytes()
		}, WithWindowSize(window), WithEncoderConcurrency(1))
	})
	t.Run("encodeall", func(t *testing.T) {
		check(t, dec, limits, in, func(e *Encoder) []byte {
			var out []byte
			split(in, func(_ int, b []byte) { out = e.EncodeAll(b, out) })
			return out
		}, WithWindowSize(window), WithEncoderConcurrency(1))
	})
	t.Run("dict", func(t *testing.T) {
		// Each frame is a prefix of src, which starts with copies from the dictionary.
		dict, src := in[:window], in[window:]
		dec, err := NewReader(nil, WithDecoderDictRaw(1, dict))
		if err != nil {
			t.Fatal(err)
		}
		defer dec.Close()
		var want []byte
		split(src, func(_ int, b []byte) { want = append(want, src[:len(b)]...) })
		check(t, dec, limits, want, func(e *Encoder) []byte {
			var out []byte
			split(src, func(_ int, b []byte) { out = e.EncodeAll(src[:len(b)], out) })
			return out
		}, WithWindowSize(window), WithEncoderConcurrency(1), WithEncoderDictRaw(1, dict))
	})
	t.Run("jobs", func(t *testing.T) {
		check(t, dec, limits, in, func(e *Encoder) []byte {
			var buf bytes.Buffer
			e.Reset(&buf)
			split(in, func(i int, b []byte) {
				if _, err := e.Write(b); err != nil {
					t.Fatal(err)
				}
				if i%3 == 2 {
					if err := e.Flush(); err != nil {
						t.Fatal(err)
					}
				}
			})
			if err := e.Close(); err != nil {
				t.Fatal(err)
			}
			return buf.Bytes()
		}, WithWindowSize(window), WithEncoderConcurrency(2), WithConcurrentBlocks(true))
	})
	t.Run("window", func(t *testing.T) {
		// The window spans both frames, so a rebase in the second frame
		// keeps all of it. The limit is reached in the first copy of the
		// second frame, so the second copy matches data from before the rebase.
		frames := [][]byte{in[:512<<10], bytes.Repeat(appendRandom(nil, rng, 256<<10), 2)}
		var spy *ultraRebaseSpy
		var size int
		check(t, dec, []int32{1 << 20}, bytes.Join(frames, nil), func(e *Encoder) []byte {
			e.init.Do(e.initialize)
			enc, _ := e.encoders.Get()
			spy = &ultraRebaseSpy{ultraEncoder: enc.(*ultraEncoder)}
			e.encoders.Put(spy)
			out := e.EncodeAll(frames[0], nil)
			spy.rebased = false
			n := len(out)
			out = e.EncodeAll(frames[1], out)
			size = len(out) - n
			return out
		}, WithWindowSize(1<<28), WithLowerEncoderMem(true), WithEncoderConcurrency(1))
		if !spy.rebased {
			t.Fatal("no rebase within the second frame")
		}
		if size > len(frames[1])*9/16 {
			t.Fatalf("second frame is %d bytes; was the repeat found?", size)
		}
	})
}

// ultraRebaseSpy records whether a block after the first lowered positions.
type ultraRebaseSpy struct {
	*ultraEncoder
	rebased bool
}

func (s *ultraRebaseSpy) Encode(blk *blockEnc, src []byte) {
	first := len(s.hist) == 0
	pos := s.cur + int32(len(s.hist))
	s.ultraEncoder.Encode(blk, src)
	// After the first block, positions grow by len(src) unless rebased.
	s.rebased = s.rebased || !first && s.cur+int32(len(s.hist)) < pos+int32(len(src))
}

// TestEncoderUltraFresh encodes the first frame of new ultra encoders from data
// whose lookups mostly find empty table entries, which read as position 0.
func TestEncoderUltraFresh(t *testing.T) {
	rng := rand.New(rand.NewSource(1))
	in := appendRandom(nil, rng, 300<<10)
	for i := 64; i < len(in)-16; i += 1 + rng.Intn(1024) {
		copy(in[i:i+3+rng.Intn(12)], in[rng.Intn(i-16):])
	}
	dec, err := NewReader(nil)
	if err != nil {
		t.Fatal(err)
	}
	defer dec.Close()
	for _, size := range []int{9, 1000, 16<<10 + 1, 200 << 10, len(in)} {
		for _, stream := range []bool{false, true} {
			t.Run(fmt.Sprint(size, "-stream-", stream), func(t *testing.T) {
				in := in[:size]
				var buf bytes.Buffer
				e, err := NewWriter(&buf, WithEncoderLevel(SpeedUltraCompression), WithEncoderConcurrency(1))
				if err != nil {
					t.Fatal(err)
				}
				if stream {
					if _, err := e.Write(in); err != nil {
						t.Fatal(err)
					}
					if err := e.Close(); err != nil {
						t.Fatal(err)
					}
				} else {
					buf.Write(e.EncodeAll(in, nil))
				}
				got, err := dec.DecodeAll(buf.Bytes(), nil)
				if err != nil {
					t.Fatal(err)
				}
				if !bytes.Equal(got, in) {
					t.Fatal("decoded does not match")
				}
			})
		}
	}
}

// TestEncoderUltraChanges encodes input whose statistics change within a block.
// Where ultra rescales its statistics must depend only on the encoder, since an
// async stream parses a block before the block before it is written.
func TestEncoderUltraChanges(t *testing.T) {
	f, err := os.Open("testdata/xml.zst")
	if err != nil {
		t.Fatal(err)
	}
	defer f.Close()
	dec, err := NewReader(f)
	if err != nil {
		t.Fatal(err)
	}
	defer dec.Close()
	in, err := io.ReadAll(dec)
	if err != nil {
		t.Fatal(err)
	}
	// The last block is not full.
	in = in[:768<<10-1000]
	if (&ultraWork{}).splitAt(in[4<<17:5<<17]) == 1<<17 {
		t.Fatal("the fifth block does not change")
	}
	var want []byte
	for _, path := range []string{"encodeall", "sync", "async"} {
		t.Run(path, func(t *testing.T) {
			conc := 2
			if path == "sync" {
				conc = 1
			}
			e, err := NewWriter(nil, WithEncoderLevel(SpeedUltraCompression), WithEncoderConcurrency(conc))
			if err != nil {
				t.Fatal(err)
			}
			var comp []byte
			if path == "encodeall" {
				comp = e.EncodeAll(in, nil)
			} else {
				var buf bytes.Buffer
				e.ResetContentSize(&buf, int64(len(in)))
				if _, err := e.Write(in); err != nil {
					t.Fatal(err)
				}
				if err := e.Close(); err != nil {
					t.Fatal(err)
				}
				comp = buf.Bytes()
			}
			if len(comp) > e.MaxEncodedSize(len(in)) {
				t.Fatalf("%d bytes, more than MaxEncodedSize", len(comp))
			}
			got, err := dec.DecodeAll(comp, nil)
			if err != nil {
				t.Fatal(err)
			}
			if !bytes.Equal(got, in) {
				t.Fatal("decoded does not match")
			}
			// Only the frame headers differ.
			var h Header
			if err := h.Decode(comp); err != nil {
				t.Fatal(err)
			}
			if want == nil {
				want = comp[h.HeaderSize:]
			} else if !bytes.Equal(comp[h.HeaderSize:], want) {
				t.Fatal("blocks differ from the first path")
			}
		})
	}
}

func TestEncoderRegression(t *testing.T) {
	defer timeout(4 * time.Minute)()
	data, err := os.ReadFile("testdata/comp-crashers.zip")
	if err != nil {
		t.Fatal(err)
	}
	// We can't close the decoder.
	dec, err := NewReader(nil)
	if err != nil {
		t.Error(err)
		return
	}
	defer dec.Close()
	ultraRuns := 0
	for _, opts := range getEncOpts(2) {
		// One configuration covers the slow ultra level.
		if opts.level == SpeedUltraCompression {
			if ultraRuns++; ultraRuns > 1 {
				continue
			}
		}
		t.Run(opts.name, func(t *testing.T) {
			zr, err := zip.NewReader(bytes.NewReader(data), int64(len(data)))
			if err != nil {
				t.Fatal(err)
			}
			enc, err := NewWriter(
				nil,
				opts.o...,
			)
			if err != nil {
				t.Fatal(err)
			}
			defer enc.Close()

			for i, tt := range zr.File {
				if !strings.HasSuffix(t.Name(), "") {
					continue
				}
				if testing.Short() && i > 10 {
					break
				}

				t.Run(tt.Name, func(t *testing.T) {
					r, err := tt.Open()
					if err != nil {
						t.Error(err)
						return
					}
					in, err := io.ReadAll(r)
					if err != nil {
						t.Error(err)
					}
					if opts.level == SpeedUltraCompression && len(in) > 256<<10 {
						t.SkipNow()
					}
					encoded := enc.EncodeAll(in, nil)
					if len(encoded) > enc.MaxEncodedSize(len(in)) {
						t.Errorf("max encoded size for %v: got: %d, want max: %d", len(in), len(encoded), enc.MaxEncodedSize(len(in)))
					}
					// Usually too small...
					got, err := dec.DecodeAll(encoded, make([]byte, 0, len(in)))
					if err != nil {
						t.Logf("error: %v\nwant: %v\ngot:  %v", err, len(in), len(got))
						t.Fatal(err)
					}
					// Use the Writer
					var dst bytes.Buffer
					enc.ResetContentSize(&dst, int64(len(in)))
					_, err = enc.Write(in)
					if err != nil {
						t.Error(err)
					}
					err = enc.Close()
					if err != nil {
						t.Error(err)
					}
					err = enc.Close()
					if err != nil {
						t.Error(err)
					}
					_, err = enc.Write([]byte{1, 2, 3, 4})
					if !errors.Is(err, ErrEncoderClosed) {
						t.Errorf("unexpected error: %v", err)
					}
					encoded = dst.Bytes()
					if len(encoded) > enc.MaxEncodedSize(len(in)) {
						t.Errorf("max encoded size for %v: got: %d, want max: %d", len(in), len(encoded), enc.MaxEncodedSize(len(in)))
					}
					got, err = dec.DecodeAll(encoded, make([]byte, 0, len(in)/2))
					if err != nil {
						t.Logf("error: %v\nwant: %v\ngot:  %v", err, len(in), len(got))
						t.Error(err)
					}
				})
			}
		})
	}
}

func TestEncoder_EncodeAllTwain(t *testing.T) {
	in, err := os.ReadFile("../testdata/Mark.Twain-Tom.Sawyer.txt")
	if err != nil {
		t.Fatal(err)
	}
	testWindowSizes := testWindowSizes
	if testing.Short() {
		testWindowSizes = []int{1 << 20}
	}

	dec, err := NewReader(nil)
	if err != nil {
		t.Fatal(err)
	}
	defer dec.Close()

	for level := speedNotSet + 1; level < speedLast; level++ {
		t.Run(level.String(), func(t *testing.T) {
			if isRaceTest && level >= SpeedBestCompression {
				t.SkipNow()
			}
			for _, windowSize := range testWindowSizes {
				t.Run(fmt.Sprintf("window:%d", windowSize), func(t *testing.T) {
					e, err := NewWriter(nil, WithEncoderLevel(level), WithWindowSize(windowSize))
					if err != nil {
						t.Fatal(err)
					}
					defer e.Close()
					start := time.Now()
					dst := e.EncodeAll(in, nil)
					t.Log("Simple Encoder len", len(in), "-> zstd len", len(dst))
					mbpersec := (float64(len(in)) / (1024 * 1024)) / (float64(time.Since(start)) / (float64(time.Second)))
					t.Logf("Encoded %d bytes with %.2f MB/s", len(in), mbpersec)

					decoded, err := dec.DecodeAll(dst, nil)
					if err != nil {
						t.Error(err, len(decoded))
					}
					if !bytes.Equal(decoded, in) {
						os.WriteFile("testdata/"+t.Name()+"-Mark.Twain-Tom.Sawyer.txt.got", decoded, os.ModePerm)
						t.Fatal("Decoded does not match")
					}
					t.Log("Encoded content matched")
				})
			}
		})
	}
}

func TestEncoder_EncodeRLE(t *testing.T) {
	in := make([]byte, 1<<20)
	testWindowSizes := testWindowSizes
	if testing.Short() {
		testWindowSizes = []int{1 << 20}
	}

	dec, err := NewReader(nil)
	if err != nil {
		t.Fatal(err)
	}
	defer dec.Close()

	for level := speedNotSet + 1; level < speedLast; level++ {
		t.Run(level.String(), func(t *testing.T) {
			if isRaceTest && level >= SpeedBestCompression {
				t.SkipNow()
			}
			for _, windowSize := range testWindowSizes {
				t.Run(fmt.Sprintf("window:%d", windowSize), func(t *testing.T) {
					e, err := NewWriter(nil, WithEncoderLevel(level), WithWindowSize(windowSize))
					if err != nil {
						t.Fatal(err)
					}
					defer e.Close()
					start := time.Now()
					dst := e.EncodeAll(in, nil)
					t.Log("Simple Encoder len", len(in), "-> zstd len", len(dst))
					mbpersec := (float64(len(in)) / (1024 * 1024)) / (float64(time.Since(start)) / (float64(time.Second)))
					t.Logf("Encoded %d bytes with %.2f MB/s", len(in), mbpersec)

					decoded, err := dec.DecodeAll(dst, nil)
					if err != nil {
						t.Error(err, len(decoded))
					}
					if !bytes.Equal(decoded, in) {
						os.WriteFile("testdata/"+t.Name()+"-RLE.got", decoded, os.ModePerm)
						t.Fatal("Decoded does not match")
					}
					t.Log("Encoded content matched")
					// Ultra parses these blocks, so its output must be turned back into RLE blocks.
					if level == SpeedUltraCompression && len(dst) > 18+4*len(in)/e.o.blockSize {
						t.Errorf("got %d bytes, want RLE blocks", len(dst))
					}
				})
			}
		})
	}
}

// In these streams a block builds a literal table but stores its literals raw,
// and the next block would reuse the table the decoder never got.
func TestEncoderFlushRawLiterals(t *testing.T) {
	streams := [][]string{
		{"ahbkkdaflabkbbecakeiaaddaaaaacjaajadbbfalbkmfaamalfkja", "mmiijagdaafcbaajcmjdbalcmgbcagafbijfakbabgcfdkcaeldgfik", "akecbajaaaaahfabgahc", "jkcbaemekbmibgaffdegkdlifhaabiaaca", "bcjihjimfaemceeamhkabgebaaacaaaafaaback"},
		{"kbeaelahfejbdfeediaenceadfdgijlbfbabbndikkdal", "jmgcahcbkffagbdbccnoejcdlemeahaana", "aaealoaanmkabahkbfgmdccgcagnacfjafa", "onfaneoanaghbacbeckanaeacomfchfgabadgnhnieeliggccginaaoelgkbdelnaheaciaakibbakafihbadkdkdlhcibgibldkaanhe", "ahcehdkdlnbjgaacdonlkmabhbhaajacehjcokaf"},
	}
	dec, err := NewReader(nil)
	if err != nil {
		t.Fatal(err)
	}
	defer dec.Close()
	var buf bytes.Buffer
	enc, err := NewWriter(&buf, WithEncoderLevel(SpeedBetterCompression))
	if err != nil {
		t.Fatal(err)
	}
	for i, pieces := range streams {
		buf.Reset()
		enc.Reset(&buf)
		var in []byte
		for _, p := range pieces {
			in = append(in, p...)
			if _, err := enc.Write([]byte(p)); err != nil {
				t.Fatal(err)
			}
			if err := enc.Flush(); err != nil {
				t.Fatal(err)
			}
		}
		if err := enc.Close(); err != nil {
			t.Fatal(err)
		}
		got, err := dec.DecodeAll(buf.Bytes(), nil)
		if err != nil {
			t.Errorf("stream %d: %v", i, err)
		} else if !bytes.Equal(got, in) {
			t.Errorf("stream %d: decoded does not match", i)
		}
	}
}

// TestEncoderLiteralsBound encodes blocks of literals that huff0 codes to 5
// bytes less, which a 5-byte literals header and the sequence count make 1 byte
// larger than raw: more than a full block may hold.
func TestEncoderLiteralsBound(t *testing.T) {
	dec, err := NewReader(nil)
	if err != nil {
		t.Fatal(err)
	}
	defer dec.Close()
	for _, level := range []EncoderLevel{SpeedBestCompression, SpeedUltraCompression} {
		// A full block, and a full block of a 32 KiB window.
		for _, n := range []int{maxCompressedBlockSize, 32 << 10} {
			in := huffTunedLits(t, n, level == SpeedUltraCompression)
			for _, stream := range []bool{false, true} {
				t.Run(fmt.Sprint(level, "-", n, "-", stream), func(t *testing.T) {
					opts := []EOption{WithEncoderLevel(level), WithEncoderConcurrency(2)}
					if n < maxCompressedBlockSize {
						opts = append(opts, WithWindowSize(n))
					}
					var buf bytes.Buffer
					enc, err := NewWriter(&buf, opts...)
					if err != nil {
						t.Fatal(err)
					}
					out := enc.EncodeAll(in, nil)
					if stream {
						enc.Write(in)
						if err := enc.Close(); err != nil {
							t.Fatal(err)
						}
						out = buf.Bytes()
					}
					var h Header
					if err := h.Decode(out); err != nil || !h.FirstBlock.OK {
						t.Fatal("no first block:", err)
					}
					// Compressed, the block is 1 byte too large, so it must be raw.
					// It also fails if the tuning no longer matches the encoder.
					if h.FirstBlock.Compressed {
						t.Errorf("block of %d bytes is compressed to %d bytes, want raw", n, h.FirstBlock.CompressedSize)
					}
					got, err := dec.DecodeAll(out, nil)
					if err != nil {
						t.Fatal(err)
					}
					if !bytes.Equal(got, in) {
						t.Fatal("decoded does not match")
					}
				})
			}
		}
	}
}

// huffTunedLits returns n bytes that huff0 codes to n-5 bytes in 4 streams.
// No 3 bytes repeat, so no encoder finds a match.
func huffTunedLits(t *testing.T, n int, optimalDepth bool) []byte {
	t.Helper()
	rng := rand.New(rand.NewSource(int64(n)))
	b := make([]byte, n)
	seen := make([]bool, 1<<24)
	key := func(i int) int { return int(b[i])<<16 | int(b[i+1])<<8 | int(b[i+2]) }
	// Symbols 0 and 1 are rare, so more of them make the output smaller.
	sym := func(rare bool) byte {
		if rare {
			return byte(rng.Intn(2))
		}
		return byte(2 + rng.Intn(254))
	}
	for i := range b {
		for b[i] = sym(rng.Intn(100) < 4); i >= 2 && seen[key(i-2)]; {
			b[i] = sym(rng.Intn(100) < 4)
		}
		if i >= 2 {
			seen[key(i-2)] = true
		}
	}
	// mark marks the 3 bytes from each of b[lo:hi+1], or fails if one repeats.
	mark := func(lo, hi int) bool {
		for j := lo; j <= hi; j++ {
			if seen[key(j)] {
				for k := lo; k < j; k++ {
					seen[key(k)] = false
				}
				return false
			}
			seen[key(j)] = true
		}
		return true
	}
	for range 1000 {
		diff := 64
		out, _, err := huff0.Compress4X(b, &huff0.Scratch{OptimalDepth: optimalDepth})
		if err == nil {
			diff = len(out) - (n - 5)
		}
		if diff == 0 {
			return b
		}
		for range 4 * max(diff, -diff) {
			i := rng.Intn(n)
			for (b[i] < 2) == (diff > 0) {
				i = (i + 1) % n
			}
			lo, hi := max(i-2, 0), min(i, n-3)
			for j := lo; j <= hi; j++ {
				seen[key(j)] = false
			}
			old := b[i]
			if b[i] = sym(diff > 0); !mark(lo, hi) {
				b[i] = old
				mark(lo, hi)
			}
		}
	}
	t.Fatalf("found no %d bytes that huff0 codes to %d bytes", n, n-5)
	return nil
}

// TestEncoderKeepLiteralTable checks that best and ultra keep the decoder's
// literal table after a block whose new table is not written. In "lits", the
// second block builds a table but stores its literals raw, and the third
// reuses the table of the first. In "block", ultra builds a table for the
// first block but stores the block raw, so the second needs a table of its own.
func TestEncoderKeepLiteralTable(t *testing.T) {
	rng := rand.New(rand.NewSource(3))
	in := make([]byte, 0, 3<<10)
	for range 1 << 10 {
		in = append(in, 'a'+byte(rng.Intn(16)))
	}
	// No 3 bytes repeat in the second block, so it is all literals.
	seen := map[[3]byte]bool{}
	for i := 2; i < len(in); i++ {
		seen[[3]byte(in[i-2:i+1])] = true
	}
	for len(in) < 2<<10 {
		c := byte(rng.Intn(256))
		if rng.Float64() < 0.53 {
			c = byte(rng.Intn(64))
		}
		if g := [3]byte{in[len(in)-2], in[len(in)-1], c}; !seen[g] {
			seen[g] = true
			in = append(in, c)
		}
	}
	for range 1 << 10 {
		in = append(in, 'a'+byte(rng.Intn(16)))
	}
	// Best and ultra differ in OptimalDepth.
	for _, depth := range []bool{false, true} {
		if out, _, err := huff0.Compress4X(in[1<<10:2<<10], &huff0.Scratch{OptimalDepth: depth}); err != nil || len(out) >= 1<<10 {
			t.Fatal("the second block no longer gets a new literal table:", len(out), err)
		}
	}
	// Ultra codes the first block with a new literal table and a short match,
	// which together are larger than the raw block.
	rng = rand.New(rand.NewSource(0))
	var block []byte
	for len(block) < 1000 {
		c := byte(rng.Intn(256))
		if rng.Intn(100) < 22 {
			c = 'a' + byte(rng.Intn(16))
		}
		block = append(block, c)
	}
	for range 7 {
		block = append(block, block[len(block)-500])
	}
	block = appendRandom(block, rng, 1<<10-len(block))
	for range 1 << 10 {
		block = append(block, block[rng.Intn(1<<10)])
	}
	dec, err := NewReader(nil)
	if err != nil {
		t.Fatal(err)
	}
	defer dec.Close()
	for _, tc := range []struct {
		name   string
		in     []byte
		levels []EncoderLevel
		want   []int
	}{
		{"lits", in, []EncoderLevel{SpeedBestCompression, SpeedUltraCompression}, []int{int(literalsBlockCompressed), -1, int(literalsBlockTreeless)}},
		{"block", block, []EncoderLevel{SpeedUltraCompression}, []int{-1, int(literalsBlockCompressed)}},
	} {
		for _, level := range tc.levels {
			// 0 is EncodeAll.
			for _, conc := range []int{0, 1, 2} {
				t.Run(fmt.Sprint(tc.name, "-", level, "-", conc), func(t *testing.T) {
					var buf bytes.Buffer
					enc, err := NewWriter(&buf, WithEncoderLevel(level), WithWindowSize(1<<10), WithEncoderConcurrency(max(conc, 1)))
					if err != nil {
						t.Fatal(err)
					}
					out := enc.EncodeAll(tc.in, nil)
					if conc > 0 {
						enc.Write(tc.in)
						if err := enc.Close(); err != nil {
							t.Fatal(err)
						}
						out = buf.Bytes()
					}
					got, err := dec.DecodeAll(out, nil)
					if err != nil {
						t.Fatal(err)
					}
					if !bytes.Equal(got, tc.in) {
						t.Fatal("decoded does not match")
					}
					if lt := literalTypes(t, out); len(lt) < len(tc.want) || !slices.Equal(lt[:len(tc.want)], tc.want) {
						t.Fatalf("literal types %v, want %v first", lt, tc.want)
					}
				})
			}
		}
	}
}

// literalTypes returns the literals section type of each block in the frame
// comp, or -1 for a raw block and -2 for an RLE block.
func literalTypes(t *testing.T, comp []byte) []int {
	t.Helper()
	types, _ := blockTypes(t, comp, false)
	return types
}

// blockTypes returns literalTypes and, with seqs, whether each block has
// sequences. Finding them decodes the literals, so the frame must not use a dictionary.
func blockTypes(t *testing.T, comp []byte, seqs bool) ([]int, []bool) {
	t.Helper()
	dec, err := NewReader(nil, WithDecoderConcurrency(1))
	if err != nil {
		t.Fatal(err)
	}
	defer dec.Close()
	block, _ := dec.decoders.Get()
	defer dec.decoders.Put(block)
	frame := block.localFrame
	frame.bBuf = comp
	frame.history.reset()
	if err := frame.reset(&frame.bBuf); err != nil {
		t.Fatal(err)
	}
	var types []int
	var hasSeqs []bool
	for {
		if err := block.reset(frame.rawInput, frame.WindowSize); err != nil {
			t.Fatal(err)
		}
		lt := -1
		switch block.Type {
		case blockTypeCompressed:
			lt = int(block.data[0] & 3)
		case blockTypeRLE:
			lt = -2
		}
		types = append(types, lt)
		if seqs {
			var rem []byte
			if block.Type == blockTypeCompressed {
				// Every block, since treeless literals use an earlier table.
				if rem, err = block.decodeLiterals(block.data, &frame.history); err != nil {
					t.Fatal(err)
				}
			}
			// The sequences section starts with 0 if there are none.
			hasSeqs = append(hasSeqs, len(rem) > 0 && rem[0] != 0)
		}
		if block.Last {
			return types, hasSeqs
		}
	}
}

// splitTestBlock builds a block from sequences, and where to cut it.
type splitTestBlock struct {
	src, lits []byte
	seqs      []seq
	cuts      []int
	rep       [3]uint32 // repeat offsets of the parse
}

// add appends lits and a match of n bytes at offset off, coded as offBase:
// off+3 or a repeat code.
func (b *splitTestBlock) add(t *testing.T, lits []byte, off uint32, n int, offBase uint32) {
	t.Helper()
	ll0 := len(lits) == 0
	if offBase <= 3 && repOffset(b.rep, offBase, ll0) != off || offBase > 3 && offBase != off+3 {
		t.Fatalf("offBase %d is not offset %d", offBase, off)
	}
	b.rep = ultraNewRep(b.rep, offBase, ll0)
	b.addLits(lits)
	for range n {
		b.src = append(b.src, b.src[len(b.src)-int(off)])
	}
	b.seqs = append(b.seqs, seq{litLen: uint32(len(lits)), matchLen: uint32(n - zstdMinMatch), offset: offBase})
}

// addLits appends literals after the last sequence.
func (b *splitTestBlock) addLits(lits []byte) {
	b.src = append(b.src, lits...)
	b.lits = append(b.lits, lits...)
}

// cut starts a part.
func (b *splitTestBlock) cut() {
	b.cuts = append(b.cuts, len(b.seqs))
}

// encode encodes the block with blk, cut into parts if split is set.
func (b *splitTestBlock) encode(t *testing.T, blk *blockEnc, split, last bool) []byte {
	t.Helper()
	blk.reset(nil)
	blk.literals = append(blk.literals, b.lits...)
	blk.sequences = append(blk.sequences, b.seqs...)
	blk.size, blk.last = len(b.src), last
	blk.postSplit, blk.testCuts = split, nil
	if split {
		blk.testCuts = b.cuts
	}
	if err := blk.encode(b.src, false, true); err != nil {
		t.Fatal(err)
	}
	return blk.output
}

// TestEncoderSplitParts writes a block as compressed, raw and RLE parts. The
// decoder only gets the repeat offsets of compressed parts, so repeat codes
// after the others are written as offsets.
func TestEncoderSplitParts(t *testing.T) {
	rng := rand.New(rand.NewSource(1))
	text := func(n int) []byte {
		b := make([]byte, n)
		for i := range b {
			b[i] = 'a' + byte(rng.Intn(16))
		}
		return b
	}
	b := splitTestBlock{rep: [3]uint32{1, 4, 8}}
	b.add(t, text(400), 100, 20, 103)
	for i := range 40 {
		b.add(t, text(20), 100, 8+i%5, 1)
	}
	b.cut()
	// Raw.
	b.add(t, appendRandom(nil, rng, 3000), 1234, 4, 1237)
	b.cut()
	// The decoder has neither offset 1 from the block start nor 1234
	// as these repeat codes.
	b.add(t, text(10), 1, 6, 3)
	b.add(t, nil, 1234, 6, 1)
	for range 40 {
		b.add(t, text(20), 1234, 8, 1)
	}
	b.cut()
	// RLE.
	b.add(t, []byte{'z'}, 1, 1000, 4)
	b.cut()
	// The decoder does not have offset 1.
	b.add(t, text(10), 1, 5, 1)
	b.add(t, text(20), 1234, 8, 2)
	for range 40 {
		b.add(t, text(20), 1234, 8, 1)
	}
	b.addLits(text(30))

	var blk blockEnc
	blk.init()
	blk.initNewEncode()
	blk.highRatio, blk.ultra = true, true
	// Encoders leave the repeat offsets after the parse.
	blk.startReps, blk.recentOffsets = [3]uint32{1, 4, 8}, b.rep
	comp := frameHeader{ContentSize: uint64(len(b.src)), WindowSize: 1 << 20}.appendTo(nil)
	comp = append(comp, b.encode(t, &blk, true, true)...)
	dec, err := NewReader(nil)
	if err != nil {
		t.Fatal(err)
	}
	defer dec.Close()
	got, err := dec.DecodeAll(comp, nil)
	if err != nil {
		t.Fatal(err)
	}
	if !bytes.Equal(got, b.src) {
		t.Fatal("decoded does not match")
	}
	if lt := literalTypes(t, comp); len(lt) != 5 || lt[0] < 0 || lt[1] != -1 || lt[2] < 0 || lt[3] != -2 || lt[4] < 0 {
		t.Fatalf("literal types %v, want parts compressed, raw, compressed, RLE, compressed", lt)
	}
	if n := len(blk.split.offsets); n != 3 {
		t.Fatalf("%d repeat codes written as offsets, want 3", n)
	}
}

// TestEncoderSplitBound writes a block whose parts would be larger than a raw
// block, so it is written whole. Neither it nor the next block may use the
// tables of the parts.
func TestEncoderSplitBound(t *testing.T) {
	rng := rand.New(rand.NewSource(1))
	text := func(n int, from byte) []byte {
		b := make([]byte, n)
		for i := range b {
			b[i] = from + byte(rng.Intn(16))
		}
		return b
	}
	// Each block gets new tables.
	tables := func(t *testing.T, rep [3]uint32, from byte, ml int) *splitTestBlock {
		b := &splitTestBlock{rep: rep}
		b.add(t, text(200, from), 50, ml, 53)
		for i := range 60 {
			b.add(t, text(5, from), 50, ml+i%3, 1)
		}
		return b
	}
	// newFrame: the block starts a frame, after one with other tables.
	// rewrite: some parts write repeat codes as offsets.
	for _, tc := range []struct{ newFrame, rewrite bool }{{false, false}, {true, false}, {false, true}} {
		newFrame := tc.newFrame
		t.Run(fmt.Sprintf("%+v", tc), func(t *testing.T) {
			var blk blockEnc
			blk.init()
			blk.initNewEncode()
			blk.highRatio, blk.ultra = true, true
			blk.startReps = [3]uint32{1, 4, 8}
			a := tables(t, blk.startReps, 'a', 12)
			comp := append([]byte{}, a.encode(t, &blk, false, false)...)
			// c is like the first part of b, or like a in a new frame.
			c := tables(t, [3]uint32{}, 'Q', 4)
			if newFrame {
				blk.initNewEncode()
				comp = comp[:0]
				c, a.src = tables(t, [3]uint32{}, 'a', 12), nil
			}
			blk.startReps = [3]uint32{}
			b := tables(t, blk.startReps, 'Q', 4)
			// Raw parts, 3 bytes larger each. As one block, their sequences
			// fit the tables of the first part, and their literals no table.
			for i := range 400 {
				b.cut()
				b.add(t, appendRandom(nil, rng, 20), 50, 4+i%3, 1)
				if tc.rewrite && i%10 == 0 {
					// The next part writes its repeat code of 40 as an offset,
					// since the decoder lacks 40. As one block, the repeat code
					// after it would then not refer to 50.
					b.add(t, appendRandom(nil, rng, 20), 40, 4, 43)
					b.cut()
					b.add(t, appendRandom(nil, rng, 20), 40, 4, 1)
					b.add(t, nil, 50, 4, 1)
				}
			}
			out := b.encode(t, &blk, true, false)
			if len(out) > len(b.src)+3 {
				t.Fatalf("%d bytes block is %d bytes", len(b.src), len(out))
			}
			comp = append(comp, out...)
			comp = append(comp, c.encode(t, &blk, false, true)...)
			src := slices.Concat(a.src, b.src, c.src)
			comp = append(frameHeader{ContentSize: uint64(len(src)), WindowSize: 1 << 20}.appendTo(nil), comp...)
			dec, err := NewReader(nil)
			if err != nil {
				t.Fatal(err)
			}
			defer dec.Close()
			got, err := dec.DecodeAll(comp, nil)
			if err != nil {
				t.Fatal(err)
			}
			if !bytes.Equal(got, src) {
				t.Fatal("decoded does not match")
			}
			// b is one block.
			want := 3
			if newFrame {
				want = 2
			}
			if n := len(literalTypes(t, comp)); n != want {
				t.Fatalf("%d blocks, want %d", n, want)
			}
		})
	}
}

// splitSpy turns on the post-block splitter for every block of an encoder.
// With every > 0, it cuts blocks into parts of that many sequences instead.
type splitSpy struct {
	encoder
	every int
}

func (s *splitSpy) Encode(blk *blockEnc, src []byte) {
	s.encoder.Encode(blk, src)
	s.cut(blk)
}

func (s *splitSpy) EncodeNoHist(blk *blockEnc, src []byte) {
	s.encoder.EncodeNoHist(blk, src)
	s.cut(blk)
}

func (s *splitSpy) cut(blk *blockEnc) {
	blk.postSplit, blk.testCuts = true, nil
	if s.every <= 0 {
		return
	}
	blk.testCuts = []int{}
	for c := s.every; c < len(blk.sequences); c += s.every {
		blk.testCuts = append(blk.testCuts, c)
	}
}

// setSplitSpy makes the encoders of e split blocks, and cut them every
// every sequences. Streams must call it after each Reset.
func setSplitSpy(e *Encoder, every int) {
	e.init.Do(e.initialize)
	spy := func(enc encoder) encoder {
		if s, ok := enc.(*splitSpy); ok {
			s.every = every
			return s
		}
		return &splitSpy{encoder: enc, every: every}
	}
	forEachEncoder(e, spy)
	if e.state.encoder != nil {
		e.state.encoder = spy(e.state.encoder)
	}
}

// TestEncoderPostSplit splits blocks on every path. Best does not split by
// itself. Its parse uses no repeat codes before the third sequence of a
// block, so its parts can start with unknown repeat offsets.
func TestEncoderPostSplit(t *testing.T) {
	f, err := os.Open("testdata/xml.zst")
	if err != nil {
		t.Fatal(err)
	}
	defer f.Close()
	dec, err := NewReader(f)
	if err != nil {
		t.Fatal(err)
	}
	defer dec.Close()
	in, err := io.ReadAll(dec)
	if err != nil {
		t.Fatal(err)
	}
	// Two jobs with concurrent blocks.
	in = in[:768<<10]
	dict := readDicts(t, testCreateZipReader("testdata/dict-tests-small.zip", t))[0]
	for _, level := range []EncoderLevel{SpeedBestCompression, SpeedUltraCompression} {
		for _, path := range []string{"encodeall", "sync", "async", "jobs", "dict"} {
			t.Run(fmt.Sprint(level, "-", path), func(t *testing.T) {
				opts := []EOption{WithEncoderLevel(level), WithEncoderConcurrency(2)}
				switch path {
				case "sync":
					opts = append(opts, WithEncoderConcurrency(1))
				case "jobs":
					// Jobs of 512 KiB.
					opts = append(opts, WithConcurrentBlocks(true), WithWindowSize(128<<10))
				case "dict":
					opts = append(opts, WithEncoderDict(dict))
				}
				e, err := NewWriter(nil, opts...)
				if err != nil {
					t.Fatal(err)
				}
				var buf bytes.Buffer
				e.Reset(&buf)
				if level == SpeedBestCompression {
					setSplitSpy(e, 0)
				}
				var comp []byte
				if path == "encodeall" || path == "dict" {
					comp = e.EncodeAll(in, nil)
				} else {
					if _, err := e.Write(in); err != nil {
						t.Fatal(err)
					}
					if err := e.Close(); err != nil {
						t.Fatal(err)
					}
					comp = buf.Bytes()
					if path == "jobs" && e.state.jobs.jobSeq != 2 {
						t.Fatalf("%d jobs, want 2", e.state.jobs.jobSeq)
					}
				}
				dec, err := NewReader(nil, WithDecoderDicts(dict))
				if err != nil {
					t.Fatal(err)
				}
				defer dec.Close()
				got, err := dec.DecodeAll(comp, nil)
				if err != nil {
					t.Fatal(err)
				}
				if !bytes.Equal(got, in) {
					t.Fatal("decoded does not match")
				}
				// Six blocks and maybe an empty last one, unless split.
				if n := len(literalTypes(t, comp)); n <= 7 {
					t.Fatalf("%d blocks; no block was split", n)
				}
			})
		}
	}
}

func TestEncoder_EncodeAllPi(t *testing.T) {
	in, err := os.ReadFile("../testdata/pi.txt")
	if err != nil {
		t.Fatal(err)
	}
	testWindowSizes := testWindowSizes
	if testing.Short() {
		testWindowSizes = []int{1 << 20}
	}

	dec, err := NewReader(nil)
	if err != nil {
		t.Fatal(err)
	}
	defer dec.Close()

	for level := speedNotSet + 1; level < speedLast; level++ {
		t.Run(level.String(), func(t *testing.T) {
			if isRaceTest && level >= SpeedBestCompression {
				t.SkipNow()
			}
			for _, windowSize := range testWindowSizes {
				t.Run(fmt.Sprintf("window:%d", windowSize), func(t *testing.T) {
					e, err := NewWriter(nil, WithEncoderLevel(level), WithWindowSize(windowSize))
					if err != nil {
						t.Fatal(err)
					}
					defer e.Close()
					start := time.Now()
					dst := e.EncodeAll(in, nil)
					t.Log("Simple Encoder len", len(in), "-> zstd len", len(dst))
					mbpersec := (float64(len(in)) / (1024 * 1024)) / (float64(time.Since(start)) / (float64(time.Second)))
					t.Logf("Encoded %d bytes with %.2f MB/s", len(in), mbpersec)

					decoded, err := dec.DecodeAll(dst, nil)
					if err != nil {
						t.Error(err, len(decoded))
					}
					if !bytes.Equal(decoded, in) {
						os.WriteFile("testdata/"+t.Name()+"-pi.txt.got", decoded, os.ModePerm)
						t.Fatal("Decoded does not match")
					}
					t.Log("Encoded content matched")
				})
			}
		})
	}
}

func TestWithEncoderPadding(t *testing.T) {
	n := 100
	if testing.Short() {
		n = 2
	}
	rng := rand.New(rand.NewSource(0x1337))
	d, err := NewReader(nil)
	if err != nil {
		t.Fatal(err)
	}
	defer d.Close()

	for i := 0; i < n; i++ {
		padding := (rng.Int() & 0xfff) + 1
		src := make([]byte, (rng.Int()&0xfffff)+1)
		for i := range src {
			src[i] = uint8(rng.Uint32()) & 7
		}
		e, err := NewWriter(nil, WithEncoderPadding(padding), WithEncoderCRC(rng.Uint32()&1 == 0))
		if err != nil {
			t.Fatal(err)
		}
		// Test the added padding is invisible.
		dst := e.EncodeAll(src, nil)
		if len(dst)%padding != 0 {
			t.Fatalf("wanted size to be multiple of %d, got size %d with remainder %d", padding, len(dst), len(dst)%padding)
		}
		got, err := d.DecodeAll(dst, nil)
		if err != nil {
			t.Fatal(err)
		}
		if !bytes.Equal(src, got) {
			t.Fatal("output mismatch")
		}
		// Test when we supply data as well.
		dst = e.EncodeAll(src, make([]byte, rng.Int()&255))
		if len(dst)%padding != 0 {
			t.Fatalf("wanted size to be multiple of %d, got size %d with remainder %d", padding, len(dst), len(dst)%padding)
		}

		// Test using the writer.
		var buf bytes.Buffer
		e.ResetContentSize(&buf, int64(len(src)))
		_, err = io.Copy(e, bytes.NewBuffer(src))
		if err != nil {
			t.Fatal(err)
		}
		err = e.Close()
		if err != nil {
			t.Fatal(err)
		}
		dst = buf.Bytes()
		if len(dst)%padding != 0 {
			t.Fatalf("wanted size to be multiple of %d, got size %d with remainder %d", padding, len(dst), len(dst)%padding)
		}
		// Test the added padding is invisible.
		got, err = d.DecodeAll(dst, nil)
		if err != nil {
			t.Fatal(err)
		}
		if !bytes.Equal(src, got) {
			t.Fatal("output mismatch")
		}
		// Try after reset
		buf.Reset()
		e.Reset(&buf)
		_, err = io.Copy(e, bytes.NewBuffer(src))
		if err != nil {
			t.Fatal(err)
		}
		err = e.Close()
		if err != nil {
			t.Fatal(err)
		}
		dst = buf.Bytes()
		if len(dst)%padding != 0 {
			t.Fatalf("wanted size to be multiple of %d, got size %d with remainder %d", padding, len(dst), len(dst)%padding)
		}
		// Test the added padding is invisible.
		got, err = d.DecodeAll(dst, nil)
		if err != nil {
			t.Fatal(err)
		}
		if !bytes.Equal(src, got) {
			t.Fatal("output mismatch")
		}
	}
}
func TestEncoder_EncoderXML(t *testing.T) {
	testEncoderRoundtrip(t, "./testdata/xml.zst", []byte{0x56, 0x54, 0x69, 0x8e, 0x40, 0x50, 0x11, 0xe})
	testEncoderRoundtripWriter(t, "./testdata/xml.zst", []byte{0x56, 0x54, 0x69, 0x8e, 0x40, 0x50, 0x11, 0xe})
}

func TestEncoder_EncoderTwain(t *testing.T) {
	testEncoderRoundtrip(t, "../testdata/Mark.Twain-Tom.Sawyer.txt", []byte{0x12, 0x1f, 0x12, 0x70, 0x79, 0x37, 0x1f, 0xc6})
	testEncoderRoundtripWriter(t, "../testdata/Mark.Twain-Tom.Sawyer.txt", []byte{0x12, 0x1f, 0x12, 0x70, 0x79, 0x37, 0x1f, 0xc6})
}

func TestEncoder_EncoderPi(t *testing.T) {
	testEncoderRoundtrip(t, "../testdata/pi.txt", []byte{0xe7, 0xe5, 0x25, 0x39, 0x92, 0xc7, 0x4a, 0xfb})
	testEncoderRoundtripWriter(t, "../testdata/pi.txt", []byte{0xe7, 0xe5, 0x25, 0x39, 0x92, 0xc7, 0x4a, 0xfb})
}

func TestEncoder_EncoderSilesia(t *testing.T) {
	testEncoderRoundtrip(t, "testdata/silesia.tar", []byte{0xa5, 0x5b, 0x5e, 0xe, 0x5e, 0xea, 0x51, 0x6b})
	testEncoderRoundtripWriter(t, "testdata/silesia.tar", []byte{0xa5, 0x5b, 0x5e, 0xe, 0x5e, 0xea, 0x51, 0x6b})
}

func TestEncoder_EncoderSimple(t *testing.T) {
	testEncoderRoundtrip(t, "testdata/z000028", []byte{0x8b, 0x2, 0x37, 0x70, 0x92, 0xb, 0x98, 0x95})
	testEncoderRoundtripWriter(t, "testdata/z000028", []byte{0x8b, 0x2, 0x37, 0x70, 0x92, 0xb, 0x98, 0x95})
}

func TestEncoder_EncoderHTML(t *testing.T) {
	testEncoderRoundtrip(t, "../testdata/html.txt", []byte{0x35, 0xa9, 0x5c, 0x37, 0x20, 0x9e, 0xc3, 0x37})
	testEncoderRoundtripWriter(t, "../testdata/html.txt", []byte{0x35, 0xa9, 0x5c, 0x37, 0x20, 0x9e, 0xc3, 0x37})
}

func TestEncoder_EncoderEnwik9(t *testing.T) {
	//testEncoderRoundtrip(t, "./testdata/enwik9.zst", []byte{0x28, 0xfa, 0xf4, 0x30, 0xca, 0x4b, 0x64, 0x12})
	//testEncoderRoundtripWriter(t, "./testdata/enwik9.zst", []byte{0x28, 0xfa, 0xf4, 0x30, 0xca, 0x4b, 0x64, 0x12})
}

// test roundtrip using io.ReaderFrom interface.
func testEncoderRoundtrip(t *testing.T, file string, wantCRC []byte) {
	for _, opt := range getEncOpts(1) {
		t.Run(opt.name, func(t *testing.T) {
			opt := opt
			//t.Parallel()
			f, err := os.Open(file)
			if err != nil {
				if os.IsNotExist(err) {
					t.Skip("No input file:", file)
					return
				}
				t.Fatal(err)
			}
			defer f.Close()
			if stat, err := f.Stat(); testing.Short() && err == nil {
				if stat.Size() > 10000 {
					t.SkipNow()
				}
			}
			input := io.Reader(f)
			if strings.HasSuffix(file, ".zst") {
				dec, err := NewReader(f)
				if err != nil {
					t.Fatal(err)
				}
				input = dec
				defer dec.Close()
			}
			wantCRC := wantCRC
			if opt.level == SpeedUltraCompression {
				// The slow ultra level only encodes a prefix.
				b, err := io.ReadAll(io.LimitReader(input, 512<<10))
				if err != nil {
					t.Fatal(err)
				}
				input = bytes.NewReader(b)
				d := xxhash.New()
				d.Write(b)
				wantCRC = d.Sum(nil)
			}

			pr, pw := io.Pipe()
			dec2, err := NewReader(pr)
			if err != nil {
				t.Fatal(err)
			}
			defer dec2.Close()

			enc, err := NewWriter(pw, opt.o...)
			if err != nil {
				t.Fatal(err)
			}
			defer enc.Close()
			var wantSize int64
			start := time.Now()
			go func() {
				n, err := enc.ReadFrom(input)
				if err != nil {
					t.Error(err)
					return
				}
				wantSize = n
				err = enc.Close()
				if err != nil {
					t.Error(err)
					return
				}
				pw.Close()
			}()
			var gotSize int64

			// Check CRC
			d := xxhash.New()
			if true {
				gotSize, err = io.Copy(d, dec2)
			} else {
				fout, err := os.Create(file + ".got")
				if err != nil {
					t.Fatal(err)
				}
				gotSize, err = io.Copy(io.MultiWriter(fout, d), dec2)
				if err != nil {
					t.Fatal(err)
				}
			}
			if wantSize != gotSize {
				t.Errorf("want size (%d) != got size (%d)", wantSize, gotSize)
			}
			if err != nil {
				t.Fatal(err)
			}
			if gotCRC := d.Sum(nil); len(wantCRC) > 0 && !bytes.Equal(gotCRC, wantCRC) {
				t.Errorf("crc mismatch %#v (want) != %#v (got)", wantCRC, gotCRC)
			} else if len(wantCRC) != 8 {
				t.Logf("Unable to verify CRC: %#v", gotCRC)
			} else {
				t.Logf("CRC Verified: %#v", gotCRC)
			}
			t.Log("Encoder len", wantSize)
			mbpersec := (float64(wantSize) / (1024 * 1024)) / (float64(time.Since(start)) / (float64(time.Second)))
			t.Logf("Encoded+Decoded %d bytes with %.2f MB/s", wantSize, mbpersec)
		})
	}
}

type writerWrapper struct {
	w io.Writer
}

func (w writerWrapper) Write(p []byte) (n int, err error) {
	return w.w.Write(p)
}

// test roundtrip using plain io.Writer interface.
func testEncoderRoundtripWriter(t *testing.T, file string, wantCRC []byte) {
	f, err := os.Open(file)
	if err != nil {
		if os.IsNotExist(err) {
			t.Skip("No input file:", file)
			return
		}
		t.Fatal(err)
	}
	defer f.Close()
	if stat, err := f.Stat(); testing.Short() && err == nil {
		if stat.Size() > 10000 {
			t.SkipNow()
		}
	}
	input := io.Reader(f)
	if strings.HasSuffix(file, ".zst") {
		dec, err := NewReader(f)
		if err != nil {
			t.Fatal(err)
		}
		input = dec
		defer dec.Close()
	}

	pr, pw := io.Pipe()
	dec2, err := NewReader(pr)
	if err != nil {
		t.Fatal(err)
	}
	defer dec2.Close()

	enc, err := NewWriter(pw, WithEncoderCRC(true))
	if err != nil {
		t.Fatal(err)
	}
	defer enc.Close()
	encW := writerWrapper{w: enc}
	var wantSize int64
	start := time.Now()
	go func() {
		n, err := io.CopyBuffer(encW, input, make([]byte, 1337))
		if err != nil {
			t.Error(err)
			return
		}
		wantSize = n
		err = enc.Close()
		if err != nil {
			t.Error(err)
			return
		}
		pw.Close()
	}()
	var gotSize int64

	// Check CRC
	d := xxhash.New()
	if true {
		gotSize, err = io.Copy(d, dec2)
	} else {
		fout, err := os.Create(file + ".got")
		if err != nil {
			t.Fatal(err)
		}
		gotSize, err = io.Copy(io.MultiWriter(fout, d), dec2)
		if err != nil {
			t.Fatal(err)
		}
	}
	if wantSize != gotSize {
		t.Errorf("want size (%d) != got size (%d)", wantSize, gotSize)
	}
	if err != nil {
		t.Fatal(err)
	}
	if gotCRC := d.Sum(nil); len(wantCRC) > 0 && !bytes.Equal(gotCRC, wantCRC) {
		t.Errorf("crc mismatch %#v (want) != %#v (got)", wantCRC, gotCRC)
	} else if len(wantCRC) != 8 {
		t.Logf("Unable to verify CRC: %#v", gotCRC)
	} else {
		t.Logf("CRC Verified: %#v", gotCRC)
	}
	t.Log("Fast Encoder len", wantSize)
	mbpersec := (float64(wantSize) / (1024 * 1024)) / (float64(time.Since(start)) / (float64(time.Second)))
	t.Logf("Encoded+Decoded %d bytes with %.2f MB/s", wantSize, mbpersec)
}

func TestEncoder_EncodeAllSilesia(t *testing.T) {
	if testing.Short() {
		t.SkipNow()
	}
	in, err := os.ReadFile("testdata/silesia.tar")
	if err != nil {
		if os.IsNotExist(err) {
			t.Skip("Missing testdata/silesia.tar")
			return
		}
		t.Fatal(err)
	}

	var e Encoder
	start := time.Now()
	dst := e.EncodeAll(in, nil)
	t.Log("Fast Encoder len", len(in), "-> zstd len", len(dst))
	mbpersec := (float64(len(in)) / (1024 * 1024)) / (float64(time.Since(start)) / (float64(time.Second)))
	t.Logf("Encoded %d bytes with %.2f MB/s", len(in), mbpersec)

	dec, err := NewReader(nil, WithDecoderMaxMemory(220<<20))
	if err != nil {
		t.Fatal(err)
	}
	defer dec.Close()
	decoded, err := dec.DecodeAll(dst, nil)
	if err != nil {
		t.Error(err, len(decoded))
	}
	if !bytes.Equal(decoded, in) {
		os.WriteFile("testdata/"+t.Name()+"-silesia.tar.got", decoded, os.ModePerm)
		t.Fatal("Decoded does not match")
	}
	t.Log("Encoded content matched")
}

// TestSilesiaRoundTrip round-trips testdata/silesia.tar at each level through
// the streaming Writer and Reader and through EncodeAll and DecodeAll.
func TestSilesiaRoundTrip(t *testing.T) {
	in := silesiatest.Tar(t)
	dec, err := NewReader(nil)
	if err != nil {
		t.Fatal(err)
	}
	defer dec.Close()
	for level := SpeedFastest; level < speedLast; level++ {
		t.Run(level.String(), func(t *testing.T) {
			in := in
			if level == SpeedUltraCompression {
				in = in[:min(len(in), 32<<20)]
			}
			var buf bytes.Buffer
			w, err := NewWriter(&buf, WithEncoderLevel(level))
			if err != nil {
				t.Fatal(err)
			}
			if _, err := io.Copy(w, bytes.NewReader(in)); err != nil {
				t.Fatal(err)
			}
			if err := w.Close(); err != nil {
				t.Fatal(err)
			}
			r, err := NewReader(&buf)
			if err != nil {
				t.Fatal(err)
			}
			got, err := io.ReadAll(r)
			r.Close()
			if err != nil {
				t.Fatal("Reader:", err)
			}
			if !bytes.Equal(got, in) {
				t.Fatal("Writer/Reader: output differs from input")
			}

			enc, err := NewWriter(nil, WithEncoderLevel(level))
			if err != nil {
				t.Fatal(err)
			}
			comp := enc.EncodeAll(in, nil)
			enc.Close()
			got, err = dec.DecodeAll(comp, got[:0])
			if err != nil {
				t.Fatal("DecodeAll:", err)
			}
			if !bytes.Equal(got, in) {
				t.Fatal("EncodeAll/DecodeAll: output differs from input")
			}
		})
	}
}

func TestEncoderReadFrom(t *testing.T) {
	buffer := bytes.NewBuffer(nil)
	encoder, err := NewWriter(buffer)
	if err != nil {
		t.Fatal(err)
	}
	if _, err := encoder.ReadFrom(strings.NewReader("0")); err != nil {
		t.Fatal(err)
	}
	if err := encoder.Close(); err != nil {
		t.Fatal(err)
	}

	dec, _ := NewReader(nil)
	toDec := buffer.Bytes()
	toDec = append(toDec, toDec...)
	decoded, err := dec.DecodeAll(toDec, nil)
	if err != nil {
		t.Fatal(err)
	}

	if !bytes.Equal([]byte("00"), decoded) {
		t.Logf("encoded: % x\n", buffer.Bytes())
		t.Fatalf("output mismatch, got %s", string(decoded))
	}
	dec.Close()
}

// headerWriter accepts the first write, the frame header, and fails the rest.
type headerWriter struct{ wrote bool }

func (w *headerWriter) Write(p []byte) (int, error) {
	if w.wrote {
		return 0, errors.New("write failed")
	}
	w.wrote = true
	return len(p), nil
}

// A failed read in ReadFrom is kept as the error, also while the block
// before it is being encoded and stores a failed write of the block before
// that. Run with -race.
func TestEncoderReadFromErrorWhileEncoding(t *testing.T) {
	errRead := errors.New("read failed")
	enc, err := NewWriter(&headerWriter{}, WithEncoderConcurrency(2))
	if err != nil {
		t.Fatal(err)
	}
	// Two blocks, then the error.
	r := io.MultiReader(bytes.NewReader(make([]byte, 2*maxCompressedBlockSize)), iotest.ErrReader(errRead))
	if _, err := enc.ReadFrom(r); !errors.Is(err, errRead) {
		t.Fatalf("ReadFrom: got %v, want %v", err, errRead)
	}
	if err := enc.Close(); !errors.Is(err, errRead) {
		t.Errorf("Close: got %v, want %v", err, errRead)
	}
}

func TestInterleavedWriteReadFrom(t *testing.T) {
	var encoded bytes.Buffer

	enc, err := NewWriter(&encoded)
	if err != nil {
		t.Fatal(err)
	}

	if _, err := enc.Write([]byte("write1")); err != nil {
		t.Fatal(err)
	}
	if _, err := enc.Write([]byte("write2")); err != nil {
		t.Fatal(err)
	}
	if _, err := enc.ReadFrom(strings.NewReader("readfrom1")); err != nil {
		t.Fatal(err)
	}
	if _, err := enc.Write([]byte("write3")); err != nil {
		t.Fatal(err)
	}

	if err := enc.Close(); err != nil {
		t.Fatal(err)
	}

	dec, err := NewReader(&encoded)
	if err != nil {
		t.Fatal(err)
	}
	defer dec.Close()

	gotb, err := io.ReadAll(dec)
	if err != nil {
		t.Fatal(err)
	}
	got := string(gotb)

	if want := "write1write2readfrom1write3"; got != want {
		t.Errorf("got decoded %q, want %q", got, want)
	}
}

func TestEncoder_EncodeAllEmpty(t *testing.T) {
	if testing.Short() {
		t.SkipNow()
	}
	var in []byte

	for _, opt := range getEncOpts(1) {
		t.Run(opt.name, func(t *testing.T) {
			e, err := NewWriter(nil, opt.o...)
			if err != nil {
				t.Fatal(err)
			}
			defer e.Close()
			dst := e.EncodeAll(in, nil)
			t.Log("Block Encoder len", len(in), "-> zstd len", len(dst), dst)

			dec, err := NewReader(nil, WithDecoderMaxMemory(220<<20))
			if err != nil {
				t.Fatal(err)
			}
			defer dec.Close()
			decoded, err := dec.DecodeAll(dst, nil)
			if err != nil {
				t.Error(err, len(decoded))
			}
			if !bytes.Equal(decoded, in) {
				t.Fatal("Decoded does not match")
			}

			// Test buffer writer.
			var buf bytes.Buffer
			e.Reset(&buf)
			err = e.Close()
			if err != nil {
				t.Fatal(err)
			}
			dst = buf.Bytes()
			t.Log("Buffer Encoder len", len(in), "-> zstd len", len(dst))

			decoded, err = dec.DecodeAll(dst, nil)
			if err != nil {
				t.Error(err, len(decoded))
			}
			if !bytes.Equal(decoded, in) {
				t.Fatal("Decoded does not match")
			}

			t.Log("Encoded content matched")
		})
	}
}

func TestEncoder_EncodeAllEnwik9(t *testing.T) {
	if testing.Short() {
		t.SkipNow()
	}
	file := "testdata/enwik9.zst"
	f, err := os.Open(file)
	if err != nil {
		if os.IsNotExist(err) {
			t.Skip("To run extended tests, download http://mattmahoney.net/dc/enwik9.zip unzip it \n" +
				"compress it with 'zstd -15 -T0 enwik9' and place it in " + file)
		}
	}
	defer f.Close()

	dec, err := NewReader(f)
	if err != nil {
		t.Fatal(err)
	}
	defer dec.Close()
	in, err := io.ReadAll(dec)
	if err != nil {
		t.Fatal(err)
	}

	start := time.Now()
	e, err := NewWriter(nil)
	dst := e.EncodeAll(in, nil)
	if err != nil {
		t.Fatal(err)
	}
	t.Log("Simple Encoder len", len(in), "-> zstd len", len(dst))
	mbpersec := (float64(len(in)) / (1024 * 1024)) / (float64(time.Since(start)) / (float64(time.Second)))
	t.Logf("Encoded %d bytes with %.2f MB/s", len(in), mbpersec)
	decoded, err := dec.DecodeAll(dst, nil)
	if err != nil {
		t.Error(err, len(decoded))
	}
	if !bytes.Equal(decoded, in) {
		os.WriteFile("testdata/"+t.Name()+"-enwik9.got", decoded, os.ModePerm)
		t.Fatal("Decoded does not match")
	}
	t.Log("Encoded content matched")
}

func TestEncoder_EncoderStreamEnwik9(t *testing.T) {
	if testing.Short() {
		t.SkipNow()
	}
	file := "testdata/enwik9.zst"
	f, err := os.Open(file)
	if err != nil {
		if os.IsNotExist(err) {
			t.Skip("To run extended tests, download http://mattmahoney.net/dc/enwik9.zip unzip it \n" +
				"compress it with 'zstd -15 -T0 enwik9' and place it in " + file)
		}
	}
	defer f.Close()

	dec, err := NewReader(f)
	if err != nil {
		t.Fatal(err)
	}
	defer dec.Close()
	in, err := io.ReadAll(dec)
	if err != nil {
		t.Fatal(err)
	}

	start := time.Now()
	var dst bytes.Buffer
	e, err := NewWriter(&dst)
	if err != nil {
		t.Fatal(err)
	}
	_, err = io.Copy(e, bytes.NewBuffer(in))
	if err != nil {
		t.Fatal(err)
	}
	e.Close()
	t.Log("Full Encoder len", len(in), "-> zstd len", dst.Len())
	mbpersec := (float64(len(in)) / (1024 * 1024)) / (float64(time.Since(start)) / (float64(time.Second)))
	t.Logf("Encoded %d bytes with %.2f MB/s", len(in), mbpersec)
	if false {
		decoded, err := dec.DecodeAll(dst.Bytes(), nil)
		if err != nil {
			t.Error(err, len(decoded))
		}
		if !bytes.Equal(decoded, in) {
			os.WriteFile("testdata/"+t.Name()+"-enwik9.got", decoded, os.ModePerm)
			t.Fatal("Decoded does not match")
		}
		t.Log("Encoded content matched")
	}
}

func BenchmarkEncoder_EncodeAllXML(b *testing.B) {
	f, err := os.Open("testdata/xml.zst")
	if err != nil {
		b.Fatal(err)
	}
	defer f.Close()

	dec, err := NewReader(f)
	if err != nil {
		b.Fatal(err)
	}
	in, err := io.ReadAll(dec)
	if err != nil {
		b.Fatal(err)
	}
	dec.Close()

	enc, _ := NewWriter(nil, WithEncoderConcurrency(1))
	dst := enc.EncodeAll(in, nil)
	wantSize := len(dst)
	//b.Log("Output size:", len(dst))
	b.ResetTimer()
	b.ReportAllocs()
	b.SetBytes(int64(len(in)))
	for i := 0; i < b.N; i++ {
		dst := enc.EncodeAll(in, dst[:0])
		if len(dst) != wantSize {
			b.Fatal(len(dst), "!=", wantSize)
		}
	}
}

func BenchmarkEncoder_EncodeAllSimple(b *testing.B) {
	in, err := os.ReadFile("testdata/z000028")
	if err != nil {
		b.Fatal(err)
	}

	for level := speedNotSet + 1; level < speedLast; level++ {
		b.Run(level.String(), func(b *testing.B) {
			enc, err := NewWriter(nil, WithEncoderConcurrency(1), WithEncoderLevel(level))
			if err != nil {
				b.Fatal(err)
			}
			defer enc.Close()
			dst := enc.EncodeAll(in, nil)
			wantSize := len(dst)
			b.ResetTimer()
			b.ReportAllocs()
			b.SetBytes(int64(len(in)))
			for i := 0; i < b.N; i++ {
				dst := enc.EncodeAll(in, dst[:0])
				if len(dst) != wantSize {
					b.Fatal(len(dst), "!=", wantSize)
				}
			}
		})
	}
}

func BenchmarkEncoder_EncodeAllSimple4K(b *testing.B) {
	in, err := os.ReadFile("testdata/z000028")
	if err != nil {
		b.Fatal(err)
	}
	in = in[:4096]

	for level := speedNotSet + 1; level < speedLast; level++ {
		b.Run(level.String(), func(b *testing.B) {
			enc, err := NewWriter(nil, WithEncoderConcurrency(1), WithEncoderLevel(level))
			if err != nil {
				b.Fatal(err)
			}
			defer enc.Close()
			dst := enc.EncodeAll(in, nil)
			wantSize := len(dst)
			b.ResetTimer()
			b.ReportAllocs()
			b.SetBytes(int64(len(in)))
			for i := 0; i < b.N; i++ {
				dst := enc.EncodeAll(in, dst[:0])
				if len(dst) != wantSize {
					b.Fatal(len(dst), "!=", wantSize)
				}
			}
		})
	}
}

func BenchmarkEncoder_EncodeAllHTML(b *testing.B) {
	in, err := os.ReadFile("../testdata/html.txt")
	if err != nil {
		b.Fatal(err)
	}

	enc, _ := NewWriter(nil, WithEncoderConcurrency(1))
	dst := enc.EncodeAll(in, nil)
	wantSize := len(dst)
	b.ResetTimer()
	b.ReportAllocs()
	b.SetBytes(int64(len(in)))
	for i := 0; i < b.N; i++ {
		dst := enc.EncodeAll(in, dst[:0])
		if len(dst) != wantSize {
			b.Fatal(len(dst), "!=", wantSize)
		}
	}
}

func BenchmarkEncoder_EncodeAllTwain(b *testing.B) {
	in, err := os.ReadFile("../testdata/Mark.Twain-Tom.Sawyer.txt")
	if err != nil {
		b.Fatal(err)
	}

	enc, _ := NewWriter(nil, WithEncoderConcurrency(1))
	dst := enc.EncodeAll(in, nil)
	wantSize := len(dst)
	b.ResetTimer()
	b.ReportAllocs()
	b.SetBytes(int64(len(in)))
	for i := 0; i < b.N; i++ {
		dst := enc.EncodeAll(in, dst[:0])
		if len(dst) != wantSize {
			b.Fatal(len(dst), "!=", wantSize)
		}
	}
}

func BenchmarkEncoder_EncodeAllPi(b *testing.B) {
	in, err := os.ReadFile("../testdata/pi.txt")
	if err != nil {
		b.Fatal(err)
	}

	enc, _ := NewWriter(nil, WithEncoderConcurrency(1))
	dst := enc.EncodeAll(in, nil)
	wantSize := len(dst)
	b.ResetTimer()
	b.ReportAllocs()
	b.SetBytes(int64(len(in)))
	for i := 0; i < b.N; i++ {
		dst := enc.EncodeAll(in, dst[:0])
		if len(dst) != wantSize {
			b.Fatal(len(dst), "!=", wantSize)
		}
	}
}

// BenchmarkEncoderCorpus encodes the files in the directory named by
// ZSTD_CORPUS with EncodeAll on one goroutine at every level, CRC off.
// Files ending in .zst are skipped. The compression ratio is reported.
func BenchmarkEncoderCorpus(b *testing.B) {
	dir := os.Getenv("ZSTD_CORPUS")
	if dir == "" {
		b.Skip("ZSTD_CORPUS not set")
	}
	ents, err := os.ReadDir(dir)
	if err != nil {
		b.Fatal(err)
	}
	for _, e := range ents {
		name := e.Name()
		if e.IsDir() || strings.HasSuffix(name, ".zst") {
			continue
		}
		in, err := os.ReadFile(filepath.Join(dir, name))
		if err != nil {
			b.Fatal(err)
		}
		b.Run(name, func(b *testing.B) {
			for level := speedNotSet + 1; level < speedLast; level++ {
				b.Run(level.String(), func(b *testing.B) {
					enc, err := NewWriter(nil, WithEncoderConcurrency(1), WithEncoderLevel(level), WithEncoderCRC(false))
					if err != nil {
						b.Fatal(err)
					}
					defer enc.Close()
					dst := enc.EncodeAll(in, nil)
					b.SetBytes(int64(len(in)))
					b.ReportAllocs()
					b.ResetTimer()
					for i := 0; i < b.N; i++ {
						dst = enc.EncodeAll(in, dst[:0])
					}
					b.ReportMetric(float64(len(in))/float64(len(dst)), "ratio")
				})
			}
		})
	}
}

func BenchmarkRandom4KEncodeAllFastest(b *testing.B) {
	rng := rand.New(rand.NewSource(1))
	data := make([]byte, 4<<10)
	for i := range data {
		data[i] = uint8(rng.Intn(256))
	}
	enc, _ := NewWriter(nil, WithEncoderLevel(SpeedFastest), WithEncoderConcurrency(1))
	defer enc.Close()
	dst := enc.EncodeAll(data, nil)
	wantSize := len(dst)
	b.ResetTimer()
	b.ReportAllocs()
	b.SetBytes(int64(len(data)))
	for i := 0; i < b.N; i++ {
		dst := enc.EncodeAll(data, dst[:0])
		if len(dst) != wantSize {
			b.Fatal(len(dst), "!=", wantSize)
		}
	}
}

func BenchmarkRandom10MBEncodeAllFastest(b *testing.B) {
	rng := rand.New(rand.NewSource(1))
	data := make([]byte, 10<<20)
	rng.Read(data)
	enc, _ := NewWriter(nil, WithEncoderLevel(SpeedFastest), WithEncoderConcurrency(2))
	defer enc.Close()
	dst := enc.EncodeAll(data, nil)
	wantSize := len(dst)
	b.ResetTimer()
	b.ReportAllocs()
	b.SetBytes(int64(len(data)))
	for i := 0; i < b.N; i++ {
		dst := enc.EncodeAll(data, dst[:0])
		if len(dst) != wantSize {
			b.Fatal(len(dst), "!=", wantSize)
		}
	}
}

func BenchmarkRandom4KEncodeAllDefault(b *testing.B) {
	rng := rand.New(rand.NewSource(1))
	data := make([]byte, 4<<10)
	rng.Read(data)
	enc, _ := NewWriter(nil, WithEncoderLevel(SpeedDefault), WithEncoderConcurrency(1))
	defer enc.Close()
	dst := enc.EncodeAll(data, nil)
	wantSize := len(dst)
	b.ResetTimer()
	b.ReportAllocs()
	b.SetBytes(int64(len(data)))
	for i := 0; i < b.N; i++ {
		dst := enc.EncodeAll(data, dst[:0])
		if len(dst) != wantSize {
			b.Fatal(len(dst), "!=", wantSize)
		}
	}
}

func BenchmarkRandomEncodeAllDefault(b *testing.B) {
	rng := rand.New(rand.NewSource(1))
	data := make([]byte, 10<<20)
	rng.Read(data)
	enc, _ := NewWriter(nil, WithEncoderLevel(SpeedDefault), WithEncoderConcurrency(1))
	defer enc.Close()
	dst := enc.EncodeAll(data, nil)
	wantSize := len(dst)
	b.ResetTimer()
	b.ReportAllocs()
	b.SetBytes(int64(len(data)))
	for i := 0; i < b.N; i++ {
		dst := enc.EncodeAll(data, dst[:0])
		if len(dst) != wantSize {
			b.Fatal(len(dst), "!=", wantSize)
		}
	}
}

func BenchmarkRandom10MBEncoderFastest(b *testing.B) {
	rng := rand.New(rand.NewSource(1))
	data := make([]byte, 10<<20)
	rng.Read(data)
	wantSize := int64(len(data))
	enc, _ := NewWriter(io.Discard, WithEncoderLevel(SpeedFastest))
	defer enc.Close()
	n, err := io.Copy(enc, bytes.NewBuffer(data))
	if err != nil {
		b.Fatal(err)
	}
	if n != wantSize {
		b.Fatal(n, "!=", wantSize)
	}
	b.ResetTimer()
	b.ReportAllocs()
	b.SetBytes(wantSize)
	for i := 0; i < b.N; i++ {
		enc.Reset(io.Discard)
		n, err := io.Copy(enc, bytes.NewBuffer(data))
		if err != nil {
			b.Fatal(err)
		}
		if n != wantSize {
			b.Fatal(n, "!=", wantSize)
		}
	}
}

func BenchmarkRandomEncoderDefault(b *testing.B) {
	rng := rand.New(rand.NewSource(1))
	data := make([]byte, 10<<20)
	rng.Read(data)
	wantSize := int64(len(data))
	enc, _ := NewWriter(io.Discard, WithEncoderLevel(SpeedDefault))
	defer enc.Close()
	n, err := io.Copy(enc, bytes.NewBuffer(data))
	if err != nil {
		b.Fatal(err)
	}
	if n != wantSize {
		b.Fatal(n, "!=", wantSize)
	}
	b.ResetTimer()
	b.ReportAllocs()
	b.SetBytes(wantSize)
	for i := 0; i < b.N; i++ {
		enc.Reset(io.Discard)
		n, err := io.Copy(enc, bytes.NewBuffer(data))
		if err != nil {
			b.Fatal(err)
		}
		if n != wantSize {
			b.Fatal(n, "!=", wantSize)
		}
	}
}

func TestHashHelpersMatchHashLen(t *testing.T) {
	inputs := []uint64{0, 1, 0xff, 0xffffffffff, 1 << 40, 1<<64 - 1, 0x0123456789abcdef}
	rng := rand.New(rand.NewSource(1))
	for range 1000 {
		inputs = append(inputs, rng.Uint64())
	}
	primeL, primeS := hashPrimes8and5()
	tests := []struct {
		name string
		got  func(u uint64) uint32
		want func(u uint64) uint32
	}{
		{
			name: "better long",
			got:  func(u uint64) uint32 { return betterHashL(u, primeL) },
			want: func(u uint64) uint32 { return hashLen(u, betterLongTableBits, betterLongLen) },
		},
		{
			name: "better short",
			got:  func(u uint64) uint32 { return betterHashS(u, primeS) },
			want: func(u uint64) uint32 { return hashLen(u, betterShortTableBits, betterShortLen) },
		},
		{
			name: "dfast long",
			got:  func(u uint64) uint32 { return dFastHashL(u, primeL) },
			want: func(u uint64) uint32 { return hashLen(u, dFastLongTableBits, dFastLongLen) },
		},
		{
			name: "dfast short",
			got:  func(u uint64) uint32 { return dFastHashS(u, primeS) },
			want: func(u uint64) uint32 { return hashLen(u, dFastShortTableBits, dFastShortLen) },
		},
	}
	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			for _, u := range inputs {
				if got, want := tt.got(u), tt.want(u); got != want {
					t.Fatalf("u=%#x: got %#x, want %#x", u, got, want)
				}
			}
		})
	}
}

func TestEncodeTo(t *testing.T) {
	data, err := os.ReadFile("testdata/comp-crashers.zip")
	if err != nil {
		t.Fatal(err)
	}

	zr, err := zip.NewReader(bytes.NewReader(data), int64(len(data)))
	if err != nil {
		t.Fatal(err)
	}

	for i, tt := range zr.File {
		if testing.Short() && i > 10 {
			break
		}

		t.Run(tt.Name, func(t *testing.T) {
			r, err := tt.Open()
			if err != nil {
				t.Error(err)
				return
			}
			in, err := io.ReadAll(r)
			if err != nil {
				t.Error(err)
			}
			encoded := EncodeTo(make([]byte, 0, len(in)/2), in)
			got, err := DecodeTo(make([]byte, 0, len(in)/2), encoded)
			if err != nil {
				t.Logf("error: %v\nwant: %v\ngot:  %v", err, len(in), len(got))
				t.Fatal(err)
			}
			if !bytes.Equal(in, got) {
				t.Errorf("decode mismatch for %s: want %d, got %d", tt.Name, len(in), len(got))
				t.Logf("want: %x\ngot:  %x", in, got)
			}
		})
	}
}

func TestSynctestEncoderOutlivesBubble(t *testing.T) {
	in := synctestInput()
	var enc *Encoder
	var compIn []byte
	synctest.Test(t, func(t *testing.T) {
		var err error
		enc, err = NewWriter(nil, WithEncoderConcurrency(2))
		if err != nil {
			t.Fatal(err)
		}
		compIn = enc.EncodeAll(in, nil)
	})
	defer enc.Close()

	compOut := enc.EncodeAll(in, nil)
	if !bytes.Equal(compIn, compOut) {
		t.Fatal("EncodeAll gave other output outside the bubble")
	}
	dec, err := NewReader(nil)
	if err != nil {
		t.Fatal(err)
	}
	defer dec.Close()
	got, err := dec.DecodeAll(compOut, nil)
	if err != nil {
		t.Fatal(err)
	}
	if !bytes.Equal(got, in) {
		t.Fatal("round trip differs")
	}
}

func TestEncoderReadFromAfterClose(t *testing.T) {
	dec, err := NewReader(nil)
	if err != nil {
		t.Fatal(err)
	}
	defer dec.Close()

	multiBlock := bytes.Repeat([]byte("multi-block payload "), 12<<10) // > 128 KiB blockSize
	largeAfter := bytes.Repeat([]byte("X"), 200<<10)

	modes := []struct {
		name string
		opts []EOption
	}{
		{"sync", []EOption{WithEncoderConcurrency(1)}},
		{"async", []EOption{WithEncoderConcurrency(2)}},
		{"concurrent-blocks", []EOption{WithEncoderConcurrency(2), WithConcurrentBlocks(true)}},
	}
	payloads := []struct {
		name string
		data []byte
	}{
		{"empty", nil},
		{"single-block", []byte("hello world")},
		{"multi-block", multiBlock},
	}

	for _, m := range modes {
		for _, p := range payloads {
			t.Run(m.name+"/"+p.name, func(t *testing.T) {
				var out bytes.Buffer
				enc, err := NewWriter(&out, m.opts...)
				if err != nil {
					t.Fatal(err)
				}
				if len(p.data) > 0 {
					if _, err := enc.Write(p.data); err != nil {
						t.Fatal(err)
					}
				}
				if err := enc.Close(); err != nil {
					t.Fatal(err)
				}
				if err := enc.Close(); err != nil {
					t.Fatalf("second Close: %v", err)
				}
				if err := enc.Flush(); err != nil {
					t.Fatalf("Flush after Close: %v", err)
				}
				closedLen := out.Len()

				for _, after := range []struct {
					name string
					data []byte
				}{
					{"small", []byte("after close")},
					{"large", largeAfter},
				} {
					src := bytes.NewReader(after.data)
					n, err := enc.ReadFrom(src)
					if !errors.Is(err, ErrEncoderClosed) {
						t.Fatalf("ReadFrom(%s) after Close: got err=%v, want ErrEncoderClosed", after.name, err)
					}
					if n != 0 {
						t.Fatalf("ReadFrom(%s) after Close: got n=%d, want 0", after.name, n)
					}
					if src.Len() != len(after.data) {
						t.Fatalf("ReadFrom(%s) after Close consumed %d bytes from reader", after.name, len(after.data)-src.Len())
					}
					if out.Len() != closedLen {
						t.Fatalf("ReadFrom(%s) after Close wrote %d bytes to closed stream", after.name, out.Len()-closedLen)
					}
				}

				got, err := dec.DecodeAll(out.Bytes(), nil)
				if err != nil {
					t.Fatalf("DecodeAll after rejected ReadFrom: %v", err)
				}
				if !bytes.Equal(got, p.data) {
					t.Fatalf("decoded mismatch: got %d bytes, want %d", len(got), len(p.data))
				}
			})
		}
	}
}

// lateWriter records writes made after closed is set.
type lateWriter struct{ closed, late atomic.Bool }

func (w *lateWriter) Write(p []byte) (int, error) {
	// Slow writes keep the last block queued behind them.
	time.Sleep(time.Millisecond)
	if w.closed.Load() {
		w.late.Store(true)
	}
	return len(p), nil
}

// Close and Flush wait for the blocks they encode in the background, also
// when they return an error, so nothing is written after they return.
func TestEncoderErrorWaitsForWrites(t *testing.T) {
	// Not a multiple of the block size, so a block is left to encode.
	input := make([]byte, 1<<20+7)
	failingReader := func() io.Reader {
		return io.MultiReader(bytes.NewReader(input), iotest.ErrReader(errors.New("read failed")))
	}
	for _, tt := range []struct {
		name string
		run  func(e *Encoder, w io.Writer) error
	}{
		{"close-size-small", func(e *Encoder, w io.Writer) error {
			e.ResetContentSize(w, int64(len(input)-1))
			e.Write(input)
			return e.Close()
		}},
		{"close-size-large", func(e *Encoder, w io.Writer) error {
			e.ResetContentSize(w, int64(len(input)+1))
			e.Write(input)
			return e.Close()
		}},
		{"close-read-error", func(e *Encoder, w io.Writer) error {
			e.Reset(w)
			e.ReadFrom(failingReader())
			return e.Close()
		}},
		{"flush-read-error", func(e *Encoder, w io.Writer) error {
			e.Reset(w)
			e.ReadFrom(failingReader())
			return e.Flush()
		}},
	} {
		t.Run(tt.name, func(t *testing.T) {
			var w lateWriter
			enc, err := NewWriter(nil, WithEncoderConcurrency(2))
			if err != nil {
				t.Fatal(err)
			}
			if err := tt.run(enc, &w); err == nil {
				t.Fatal("expected an error")
			}
			w.closed.Store(true)
			// Reset waits for anything left running.
			enc.Reset(nil)
			if w.late.Load() {
				t.Error("written after returning")
			}
		})
	}
}

type seqEncFixture struct {
	ofTT, mlTT, llTT          []symbolTransform
	ofTab, mlTab, llTab       []uint16
	ofState, mlState, llState uint16
}

func makePredefSeqEnc() seqEncFixture {
	initPredefined()
	var of, ml, ll fseEncoder
	of.copyFrom(&fsePredefEnc[tableOffsets])
	ml.copyFrom(&fsePredefEnc[tableMatchLengths])
	ll.copyFrom(&fsePredefEnc[tableLiteralLengths])
	of.preDefined, ml.preDefined, ll.preDefined = false, false, false
	of.setBits(nil)
	ml.setBits(mlBitsTable[:])
	ll.setBits(llBitsTable[:])
	return seqEncFixture{
		ofTT: of.ct.symbolTT[:256], mlTT: ml.ct.symbolTT[:256], llTT: ll.ct.symbolTT[:256],
		ofTab: of.ct.stateTable, mlTab: ml.ct.stateTable, llTab: ll.ct.stateTable,
		ofState: of.ct.stateTable[0], mlState: ml.ct.stateTable[0], llState: ll.ct.stateTable[0],
	}
}

// makeMaxBitsSeqEnc builds tables where symbol 0 outputs tableLog bits (8+9+9=26)
// and symbol 1 outputs 0 bits with a negative deltaFindState.
func makeMaxBitsSeqEnc(t *testing.T, llBits, mlBits, ofBits uint8) seqEncFixture {
	t.Helper()
	mk := func(tableLog, outBits0 uint8) *fseEncoder {
		enc := &fseEncoder{actualTableLog: tableLog, symbolLen: 2}
		enc.norm[0], enc.norm[1] = -1, int16(1<<tableLog)-1
		if err := enc.buildCTable(); err != nil {
			t.Fatalf("buildCTable(log=%d): %v", tableLog, err)
		}
		enc.ct.symbolTT[0].outBits, enc.ct.symbolTT[1].outBits = outBits0, 0
		return enc
	}
	ofE, mlE, llE := mk(8, ofBits), mk(9, mlBits), mk(9, llBits)
	return seqEncFixture{
		ofTT: ofE.ct.symbolTT[:256], mlTT: mlE.ct.symbolTT[:256], llTT: llE.ct.symbolTT[:256],
		ofTab: ofE.ct.stateTable, mlTab: mlE.ct.stateTable, llTab: llE.ct.stateTable,
		ofState: ofE.ct.stateTable[len(ofE.ct.stateTable)-1],
		mlState: mlE.ct.stateTable[len(mlE.ct.stateTable)-1],
		llState: llE.ct.stateTable[len(llE.ct.stateTable)-1],
	}
}

func runSeqEncVariants(t *testing.T, fn func(*testing.T)) {
	t.Helper()
	t.Run("default", fn)
	if seqEncAsmEnabled && cpuinfo.HasBMI2() {
		t.Run("noBMI2", func(t *testing.T) {
			defer cpuinfo.DisableBMI2()()
			fn(t)
		})
	}
}

func checkSeqEncBuf(t *testing.T, seqs []seq, seqIdx, stop int, dst []byte, w0 bitState, fix seqEncFixture) {
	t.Helper()
	goBuf := make([]byte, len(dst))
	copy(goBuf[:w0.pos], dst[:w0.pos])
	goW, goOf, goMl, goLl := encodeSeqsGo(seqs, seqIdx, stop, goBuf, w0,
		fix.ofTT, fix.mlTT, fix.llTT, fix.ofTab, fix.mlTab, fix.llTab, fix.ofState, fix.mlState, fix.llState)
	asmW, asmOf, asmMl, asmLl := encodeSeqsChunk(seqs, seqIdx, stop, dst, w0,
		fix.ofTT, fix.mlTT, fix.llTT, fix.ofTab, fix.mlTab, fix.llTab, fix.ofState, fix.mlState, fix.llState)
	if asmW != goW || asmOf != goOf || asmMl != goMl || asmLl != goLl {
		t.Fatalf("state mismatch: asm=(%+v %d %d %d) go=(%+v %d %d %d)", asmW, asmOf, asmMl, asmLl, goW, goOf, goMl, goLl)
	}
	if !bytes.Equal(dst[:asmW.pos], goBuf[:goW.pos]) {
		t.Fatalf("bitstream mismatch (len=%d):\nasm=%x\ngo =%x", asmW.pos, dst[:asmW.pos], goBuf[:goW.pos])
	}
}

func checkSeqEncCanary(t *testing.T, seqs []seq, seqIdx, stop int, w0 bitState, fix seqEncFixture) {
	t.Helper()
	const canary, pad = 0x5a, 64
	bufLen := w0.pos + (seqIdx-stop)*seqMaxBytes + 16
	backing := bytes.Repeat([]byte{canary}, bufLen+pad)
	checkSeqEncBuf(t, seqs, seqIdx, stop, backing[:bufLen], w0, fix)
	if i := slices.IndexFunc(backing[:w0.pos], func(b byte) bool { return b != canary }); i >= 0 {
		t.Fatalf("pre-canary corrupted at %d (w0.pos=%d): 0x%02x", i, w0.pos, backing[i])
	}
	if i := slices.IndexFunc(backing[bufLen:], func(b byte) bool { return b != canary }); i >= 0 {
		t.Fatalf("post-canary corrupted at +%d past bufLen=%d: 0x%02x", i, bufLen, backing[bufLen+i])
	}
}

func TestSeqEncAsm(t *testing.T) {
	predef := makePredefSeqEnc()

	t.Run("layout", func(t *testing.T) {
		seqT, stT := reflect.TypeFor[seq](), reflect.TypeFor[symbolTransform]()
		for _, tc := range []struct {
			typ          reflect.Type
			name         string
			off, sz, tot uintptr
		}{
			{seqT, "litLen", 0, 4, 16}, {seqT, "matchLen", 4, 4, 16}, {seqT, "offset", 8, 4, 16},
			{seqT, "llCode", 12, 1, 16}, {seqT, "mlCode", 13, 1, 16}, {seqT, "ofCode", 14, 1, 16},
			{stT, "deltaNbBits", 0, 4, 8}, {stT, "deltaFindState", 4, 2, 8}, {stT, "outBits", 6, 1, 8},
		} {
			f, ok := tc.typ.FieldByName(tc.name)
			if tc.typ.Size() != tc.tot || !ok || f.Offset != tc.off || f.Type.Size() != tc.sz {
				t.Fatalf("%s.%s: size=%d ok=%v off=%d fsz=%d, want tot=%d off=%d sz=%d",
					tc.typ.Name(), tc.name, tc.typ.Size(), ok, f.Offset, f.Type.Size(), tc.tot, tc.off, tc.sz)
			}
		}
	})

	t.Run("counts", func(t *testing.T) {
		rng := rand.New(rand.NewSource(42))
		runSeqEncVariants(t, func(t *testing.T) {
			for _, n := range []int{1, 2, 3, 7, 15, 16, 63, 64, 1000} {
				seqs := make([]seq, n+5)
				for i := range seqs {
					ll, ml, of := uint32(rng.Intn(65536)), uint32(rng.Intn(65536)), uint32(1+rng.Intn(1<<24))
					seqs[i] = seq{
						litLen: ll | 0xdead0000, matchLen: ml | 0xbeef0000, offset: of | 0x80000000,
						llCode: llCode(ll), mlCode: mlCode(ml), ofCode: ofCode(of),
					}
				}
				checkSeqEncCanary(t, seqs[:n], n-1, -1, bitState{c: 0x15, nb: 5, pos: 7}, predef)
				checkSeqEncCanary(t, seqs, n+2, 2, bitState{c: 0x7fffffff, nb: 31, pos: 13}, predef)
			}
		})
	})

	t.Run("rle", func(t *testing.T) {
		mkRLE := func(sym uint8, bits []byte) ([]symbolTransform, []uint16) {
			var e fseEncoder
			e.setRLE(sym)
			e.setBits(bits)
			return e.ct.symbolTT[:256], e.ct.stateTable
		}
		ofTT, ofTab := mkRLE(12, nil)
		mlTT, mlTab := mkRLE(20, mlBitsTable[:])
		llTT, llTab := mkRLE(18, llBitsTable[:])
		rng := rand.New(rand.NewSource(99))
		runSeqEncVariants(t, func(t *testing.T) {
			for mask := range 8 {
				fix := predef
				if mask&1 != 0 {
					fix.ofTT, fix.ofTab, fix.ofState = ofTT, ofTab, 0
				}
				if mask&2 != 0 {
					fix.mlTT, fix.mlTab, fix.mlState = mlTT, mlTab, 0
				}
				if mask&4 != 0 {
					fix.llTT, fix.llTab, fix.llState = llTT, llTab, 0
				}
				seqs := make([]seq, 37)
				for i := range seqs {
					s := seq{litLen: rng.Uint32(), matchLen: rng.Uint32(), offset: rng.Uint32(), ofCode: 12, mlCode: 20, llCode: 18}
					if mask&1 == 0 {
						s.ofCode = uint8(rng.Intn(28))
					}
					if mask&2 == 0 {
						s.mlCode = uint8(rng.Intn(53))
					}
					if mask&4 == 0 {
						s.llCode = uint8(rng.Intn(36))
					}
					seqs[i] = s
				}
				checkSeqEncCanary(t, seqs, len(seqs)-1, -1, bitState{c: 0x3a, nb: 6, pos: 4}, fix)
			}
		})
	})

	t.Run("extra_bits", func(t *testing.T) {
		extraCases := [][3]uint8{
			{0, 0, 0}, {16, 16, 23}, {16, 16, 24}, {16, 16, 25}, {16, 16, 26},
			{16, 16, 27}, {16, 16, 28}, {16, 16, 29}, {16, 16, 30}, {16, 16, 31},
		}
		seqs := []seq{
			{litLen: 0x80000001, matchLen: 0xffffffff, offset: 0xffffffff, llCode: 0, mlCode: 0, ofCode: 0},
			{litLen: 0, matchLen: 0, offset: 0, llCode: 0, mlCode: 1, ofCode: 0},
			{litLen: 0x12345678, matchLen: 0x9abcdef0, offset: 0xfedcba98, llCode: 1, mlCode: 1, ofCode: 1},
			{litLen: 0xffffffff, matchLen: 0xaaaaaaaa, offset: 0x55555555, llCode: 0, mlCode: 0, ofCode: 0},
		}
		runSeqEncVariants(t, func(t *testing.T) {
			for _, ec := range extraCases {
				fix := makeMaxBitsSeqEnc(t, ec[0]|0xa0, ec[1]|0xc0, ec[2]|0xe0)
				for _, nb := range []uint{0, 1, 2, 3, 4, 5, 6, 7, 8, 15, 31, 37} {
					c := (uint64(1)<<nb - 1) & 0x5555555555555555
					checkSeqEncCanary(t, seqs, len(seqs)-1, -1, bitState{c: c, nb: nb, pos: 5}, fix)
				}
			}
		})
	})

	t.Run("nobmi2_e2e", func(t *testing.T) {
		if !seqEncAsmEnabled || !cpuinfo.HasBMI2() {
			t.Skip("BMI2 assembly not active")
		}
		in, err := os.ReadFile("testdata/z000028")
		if err != nil {
			t.Fatal(err)
		}
		for level := SpeedFastest; level <= SpeedBestCompression; level++ {
			enc, err := NewWriter(nil, WithEncoderLevel(level), WithEncoderConcurrency(1), WithEncoderCRC(true))
			if err != nil {
				t.Fatal(err)
			}
			out1 := enc.EncodeAll(in, nil)
			var out2 []byte
			func() {
				defer cpuinfo.DisableBMI2()()
				out2 = enc.EncodeAll(in, nil)
			}()
			enc.Close()
			if !bytes.Equal(out1, out2) {
				t.Fatalf("%s: BMI2 vs non-BMI2 output mismatch (len %d vs %d)", level, len(out1), len(out2))
			}
		}
	})
}

type shortCallWriter struct {
	buf   bytes.Buffer
	calls int
	short int
}

func (w *shortCallWriter) Write(p []byte) (int, error) {
	call := w.calls
	w.calls++
	if call == w.short && len(p) > 0 {
		n := len(p) - 1
		w.buf.Write(p[:n])
		return n, nil
	}
	return w.buf.Write(p)
}

// recordingWriter records the size of each Write call.
type recordingWriter struct {
	buf   bytes.Buffer
	sizes []int
}

func (w *recordingWriter) Write(p []byte) (int, error) {
	w.sizes = append(w.sizes, len(p))
	return w.buf.Write(p)
}

func TestEncoderShortWrite(t *testing.T) {
	block := bytes.Repeat([]byte("abcdefgh"), (64<<10)/8)
	// Concurrent blocks start in a half-job buffer and move to the ring, so
	// a full job (512 KiB minimum) is needed before the first job is
	// dispatched.
	job := bytes.Repeat([]byte("01234567"), (512<<10)/8)
	tests := []struct {
		name  string
		opts  []EOption
		input []byte
		want  int // number of separate output writes
	}{
		{
			name:  "single-frame",
			opts:  []EOption{WithEncoderConcurrency(1)},
			input: []byte("hello world"),
			want:  1,
		},
		{
			name:  "sync",
			opts:  []EOption{WithEncoderConcurrency(1), WithWindowSize(64 << 10), WithEncoderPadding(1024)},
			input: block,
			want:  5, // frame header, block, last block, checksum, padding
		},
		{
			name:  "async",
			opts:  []EOption{WithEncoderConcurrency(2), WithWindowSize(64 << 10), WithEncoderPadding(1024)},
			input: block,
			want:  5, // frame header, block, last block, checksum, padding
		},
		{
			name:  "concurrent-blocks",
			opts:  []EOption{WithEncoderConcurrency(2), WithWindowSize(64 << 10), WithConcurrentBlocks(true), WithEncoderPadding(1024)},
			input: job,
			want:  5, // frame header, job, last job, checksum, padding
		},
		{
			name:  "concurrent-blocks-single-frame",
			opts:  []EOption{WithEncoderConcurrency(2), WithConcurrentBlocks(true)},
			input: []byte("hello world"),
			want:  1,
		},
	}
	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			rec := &recordingWriter{}
			enc, err := NewWriter(rec, tc.opts...)
			if err != nil {
				t.Fatal(err)
			}
			if _, err := enc.Write(tc.input); err != nil {
				t.Fatal(err)
			}
			if err := enc.Close(); err != nil {
				t.Fatal(err)
			}
			if len(rec.sizes) != tc.want {
				t.Fatalf("got %d writes %v, want %d separate writes", len(rec.sizes), rec.sizes, tc.want)
			}
			for i, n := range rec.sizes {
				if n == 0 {
					t.Fatalf("write %d is empty", i)
				}
			}
			dec, err := NewReader(nil)
			if err != nil {
				t.Fatal(err)
			}
			defer dec.Close()
			got, err := dec.DecodeAll(rec.buf.Bytes(), nil)
			if err != nil {
				t.Fatal(err)
			}
			if !bytes.Equal(got, tc.input) {
				t.Fatal("round trip mismatch")
			}

			// Make each of the writes short in turn. Every one must be
			// reported as io.ErrShortWrite.
			for call := range rec.sizes {
				w := &shortCallWriter{short: call}
				enc, err := NewWriter(w, tc.opts...)
				if err != nil {
					t.Fatal(err)
				}
				_, err = enc.Write(tc.input)
				if err == nil {
					err = enc.Close()
				}
				if !errors.Is(err, io.ErrShortWrite) {
					t.Errorf("short write %d: got %v, want io.ErrShortWrite", call, err)
				}
			}
		})
	}
}

func TestBlockEncGenCodes(t *testing.T) {
	initPredefined()
	checkHists := func(prefix string, seqs []seq, encs [3]*fseEncoder) {
		t.Helper()
		var want [3][256]uint32
		var wantMax [3]uint8
		var wantCnt [3]int
		for _, s := range seqs {
			for i, c := range [3]uint8{llCode(s.litLen), ofCode(s.offset), mlCode(s.matchLen)} {
				want[i][c]++
				wantMax[i] = max(wantMax[i], c)
				wantCnt[i] = max(wantCnt[i], int(want[i][c]))
			}
		}
		for i, enc := range encs {
			if enc.symbolLen != uint16(wantMax[i])+1 || enc.maxCount != wantCnt[i] {
				t.Fatalf("%s[%d]: (symbolLen,maxCount) = (%d,%d), want (%d,%d)",
					prefix, i, enc.symbolLen, enc.maxCount, uint16(wantMax[i])+1, wantCnt[i])
			}
			for s, got := range enc.count {
				if got != want[i][s] {
					t.Fatalf("%s[%d]: count[%d] = %d, want %d", prefix, i, s, got, want[i][s])
				}
			}
		}
	}

	var blk blockEnc
	blk.init()
	blk.split = newBlockSplit()

	// Ordered sequentially (no t.Run) so single_zero exercises reuse after max_symbols.
	cases := []struct {
		name    string
		seqs    []seq
		wantEst int
	}{
		{"max_symbols", []seq{{litLen: (1 << 17) - 1, matchLen: (1 << 17) - 1, offset: (1 << 31) - 1}}, 13},
		{"single_zero", []seq{{litLen: 0, matchLen: 0, offset: 1}}, 6},
		{"mixed_sparse_repeated", []seq{
			{litLen: 1000, matchLen: 1 << 16, offset: 1 << 10}, {litLen: 1, matchLen: 3, offset: 4},
			{litLen: 1, matchLen: 3, offset: 4}, {litLen: 1, matchLen: 3, offset: 4},
		}, 17},
	}
	genEncs := [3]*fseEncoder{blk.coders.llEnc, blk.coders.ofEnc, blk.coders.mlEnc}
	estEncs := [3]*fseEncoder{&blk.split.ll, &blk.split.of, &blk.split.ml}
	for _, tc := range cases {
		blk.sequences = append(blk.sequences[:0], tc.seqs...)
		blk.genCodes()
		for i, s := range blk.sequences {
			if s.llCode != llCode(s.litLen) || s.ofCode != ofCode(s.offset) || s.mlCode != mlCode(s.matchLen) {
				t.Fatalf("%s seq[%d] codes = (%d,%d,%d), want (%d,%d,%d)",
					tc.name, i, s.llCode, s.ofCode, s.mlCode, llCode(s.litLen), ofCode(s.offset), mlCode(s.matchLen))
			}
		}
		checkHists(tc.name, tc.seqs, genEncs)
		gotEst := blk.estSeqs(blk.sequences)
		checkHists(tc.name+"/estSeqs", tc.seqs, estEncs)
		if gotEst != tc.wantEst {
			t.Fatalf("%s/estSeqs: got %d, want %d", tc.name, gotEst, tc.wantEst)
		}
		if tc.name == "max_symbols" && (blk.coders.llEnc.symbolLen != maxLiteralLengthSymbol+1 ||
			blk.coders.ofEnc.symbolLen != maxOffsetBits+1 || blk.coders.mlEnc.symbolLen != maxMatchLengthSymbol+1) {
			t.Fatal("max_symbols did not reach max symbol bounds")
		}
	}

	// Empty sequences after a populated block must leave histograms untouched.
	blk.sequences = blk.sequences[:0]
	blk.genCodes()
	checkHists("empty_noop", cases[len(cases)-1].seqs, genEncs)
}

func TestEncoderCloseCRCAllocs(t *testing.T) {
	if isRaceTest {
		t.Skip("alloc counts are unreliable under -race")
	}
	// Exceed 64 KiB blockSize so Close writes the streaming CRC; closeJobs CRC correctness is covered by TestConcurrentBlocks_CRCCorrectness/Reset.
	data := bytes.Repeat([]byte("zstd streaming crc allocation check "), (80<<10)/36+1)[:80<<10]
	measure := func(crc bool) float64 {
		enc, err := NewWriter(io.Discard, WithWindowSize(64<<10), WithEncoderConcurrency(1), WithEncoderCRC(crc))
		if err != nil {
			t.Fatal(err)
		}
		run := func() {
			t.Helper()
			if _, err := enc.Write(data); err != nil {
				t.Fatal(err)
			}
			if err := enc.Close(); err != nil {
				t.Fatal(err)
			}
		}
		run()
		if enc.state.fullFrameWritten {
			t.Fatal("expected multi-block stream to write CRC in Close")
		}
		return testing.AllocsPerRun(20, func() {
			enc.Reset(io.Discard)
			run()
		})
	}
	if withCRC, noCRC := measure(true), measure(false); withCRC > noCRC {
		t.Fatalf("CRC Close allocated extra objects: withCRC=%.1f, noCRC=%.1f", withCRC, noCRC)
	}
}
