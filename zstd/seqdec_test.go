package zstd

import (
	"bytes"
	"encoding/csv"
	"fmt"
	"io"
	"math"
	"math/rand"
	"os"
	"path/filepath"
	"reflect"
	"slices"
	"strconv"
	"testing"
	"time"

	"github.com/klauspost/compress/internal/cpuinfo"
	"github.com/klauspost/compress/internal/guard"
	"github.com/klauspost/compress/internal/silesiatest"
	"github.com/klauspost/compress/zip"
)

func TestSequenceDecsAdjustOffset(t *testing.T) {
	type result struct {
		offset     int
		prevOffset [3]int
	}

	tc := []struct {
		offset     int
		litLen     int
		offsetB    uint8
		prevOffset [3]int

		res result
	}{{
		offset:     444,
		litLen:     0,
		offsetB:    42,
		prevOffset: [3]int{111, 222, 333},

		res: result{
			offset:     444,
			prevOffset: [3]int{444, 111, 222},
		},
	}, {
		offset:     0,
		litLen:     1,
		offsetB:    0,
		prevOffset: [3]int{111, 222, 333},

		res: result{
			offset:     111,
			prevOffset: [3]int{111, 222, 333},
		},
	}, {
		offset:     -1,
		litLen:     0,
		offsetB:    0,
		prevOffset: [3]int{111, 222, 333},

		res: result{
			offset:     111,
			prevOffset: [3]int{111, 222, 333},
		},
	}, {
		offset:     1,
		litLen:     1,
		offsetB:    0,
		prevOffset: [3]int{111, 222, 333},

		res: result{
			offset:     222,
			prevOffset: [3]int{222, 111, 333},
		},
	}, {
		offset:     2,
		litLen:     1,
		offsetB:    0,
		prevOffset: [3]int{111, 222, 333},

		res: result{
			offset:     333,
			prevOffset: [3]int{333, 111, 222},
		},
	}, {
		offset:     3,
		litLen:     1,
		offsetB:    0,
		prevOffset: [3]int{111, 222, 333},

		res: result{
			offset:     110, // s.prevOffset[0] - 1
			prevOffset: [3]int{110, 111, 222},
		},
	}, {
		offset:     2,
		litLen:     0,
		offsetB:    0,
		prevOffset: [3]int{1, 222, 333},

		// Repeated_Offset1 - 1 is 0, which is invalid; the decoders reject it.
		res: result{
			offset:     0,
			prevOffset: [3]int{0, 1, 222},
		},
	},
	}

	for i := range tc {
		// given
		var sd sequenceDecs
		for j := range 3 {
			sd.prevOffset[j] = tc[i].prevOffset[j]
		}

		// when
		offset := sd.adjustOffset(tc[i].offset, tc[i].litLen, tc[i].offsetB)

		// then
		if offset != tc[i].res.offset {
			t.Logf("result:   %d", offset)
			t.Logf("expected: %d", tc[i].res.offset)
			t.Errorf("testcase #%d: wrong function result", i)
		}

		for j := range 3 {
			if sd.prevOffset[j] != tc[i].res.prevOffset[j] {
				t.Logf("result:   %v", sd.prevOffset)
				t.Logf("expected: %v", tc[i].res.prevOffset)
				t.Errorf("testcase #%d: sd.prevOffset got wrongly updated", i)
				break
			}
		}
	}
}

type testSequence struct {
	n, lits, win int
	prevOffsets  [3]int
}

func (s *testSequence) parse(fn string) (ok bool) {
	n, err := fmt.Sscanf(fn, "n-%d-lits-%d-prev-%d-%d-%d-win-%d.blk", &s.n, &s.lits, &s.prevOffsets[0], &s.prevOffsets[1], &s.prevOffsets[2], &s.win)
	ok = err == nil && n == 6
	if !ok {
		fmt.Println("Unable to parse:", err, n)
	}
	return ok
}

func readDecoders(tb testing.TB, buf *bytes.Buffer, ref testSequence) sequenceDecs {
	s := sequenceDecs{
		litLengths:   sequenceDec{fse: &fseDecoder{}},
		offsets:      sequenceDec{fse: &fseDecoder{}},
		matchLengths: sequenceDec{fse: &fseDecoder{}},
		prevOffset:   ref.prevOffsets,
		dict:         nil,
		literals:     make([]byte, ref.lits, ref.lits+compressedBlockOverAlloc),
		out:          nil,
		nSeqs:        ref.n,
		br:           nil,
		seqSize:      0,
		windowSize:   ref.win,
		maxBits:      0,
	}

	s.litLengths.fse.mustReadFrom(buf)
	s.matchLengths.fse.mustReadFrom(buf)
	s.offsets.fse.mustReadFrom(buf)

	s.maxBits = s.litLengths.fse.maxBits + s.offsets.fse.maxBits + s.matchLengths.fse.maxBits
	s.br = &bitReader{}
	return s
}

// A sequence without literals and offset value 3 means Repeated_Offset1 - 1,
// which is 0 while Repeated_Offset1 is still its initial 1. That frame is
// corrupt; offset value 2 is the control.
func TestDecoderZeroRepeatOffset(t *testing.T) {
	// A raw block of 8 bytes, then a block with one sequence: no literals,
	// offset code 1 and match length 3.
	const raw = "\x28\xb5\x2f\xfd\x00\x18\x40\x00\x00abcdefgh"
	// rle has RLE codes, and its bitstream is the offset value.
	rle := func(offsetValue byte) []byte {
		return []byte(raw + "\x3d\x00\x00\x00\x01\x54\x00\x01\x00" + string(offsetValue))
	}
	// predefined has the predefined tables, which take other decoders. The
	// last bit read, the low bit of the first byte, is the extra bit of the
	// offset value.
	predefined := func(offsetValue byte) []byte {
		return []byte(raw + "\x35\x00\x00\x00\x01\x00" + string([]byte{0x80 | (offsetValue - 2)}) + "\x0b\x04")
	}
	test := func(t *testing.T) {
		for _, tt := range []struct {
			name string
			in   []byte
			want string // empty when decoding must fail
		}{
			{"zero", rle(3), ""},
			{"repeat-3", rle(2), "abcdefghabc"},
			{"predefined-zero", predefined(3), ""},
			{"predefined-repeat-3", predefined(2), "abcdefghabc"},
		} {
			t.Run(tt.name, func(t *testing.T) {
				for _, c := range []int{1, 4} {
					dec, err := NewReader(nil, WithDecoderConcurrency(c))
					if err != nil {
						t.Fatal(err)
					}
					check := func(what string, got []byte, err error) {
						t.Helper()
						if tt.want == "" && err == nil || tt.want != "" && (err != nil || string(got) != tt.want) {
							t.Errorf("%s, concurrency %d: got %q, %v, want %q", what, c, got, err, tt.want)
						}
					}
					got, err := dec.DecodeAll(tt.in, nil)
					check("DecodeAll", got, err)
					// With room for the output, DecodeAll takes the safe variants.
					got, err = dec.DecodeAll(tt.in, make([]byte, 0, 1<<20))
					check("DecodeAll with room", got, err)
					if err := dec.Reset(bytes.NewReader(tt.in)); err != nil {
						t.Fatal(err)
					}
					got, err = io.ReadAll(dec)
					check("stream", got, err)
					dec.Close()
				}
			})
		}
	}
	test(t)
	// The assembly has variants with and without BMI2.
	if cpuinfo.HasBMI2() {
		defer cpuinfo.DisableBMI2()()
		t.Run("nobmi2", test)
	}
}

func Test_seqdec_decode_regression(t *testing.T) {
	zr := testCreateZipReader("testdata/decode-regression.zip", t)

	for _, tt := range zr.File {
		t.Run(tt.Name, func(t *testing.T) {
			f, err := tt.Open()
			if err != nil {
				t.Error(err)
				return
			}
			defer f.Close()

			// Note: make sure we create stream reader
			dec, err := NewReader(f, WithDecoderConcurrency(4))
			if err != nil {
				t.Error(err)
				return
			}

			var buf []byte
			_, err = io.ReadFull(dec, buf)
			if err != nil {
				t.Error(err)
				return
			}
		})
	}
}

func Test_seqdec_decoder(t *testing.T) {
	const writeWant = false
	var buf bytes.Buffer
	zw := zip.NewWriter(&buf)

	want := map[string][]seqVals{}
	var wantOffsets = map[string][3]int{}
	if !writeWant {
		zr := testCreateZipReader("testdata/seqs-want.zip", t)
		tb := t
		for _, tt := range zr.File {
			var ref testSequence
			if !ref.parse(tt.Name) {
				tb.Skip("unable to parse:", tt.Name)
			}
			o, err := tt.Open()
			if err != nil {
				t.Fatal(err)
			}
			r := csv.NewReader(o)
			recs, err := r.ReadAll()
			if err != nil {
				t.Fatal(err)
			}
			for i, rec := range recs {
				if i == 0 {
					var o [3]int
					o[0], _ = strconv.Atoi(rec[0])
					o[1], _ = strconv.Atoi(rec[1])
					o[2], _ = strconv.Atoi(rec[2])
					wantOffsets[tt.Name] = o
					continue
				}
				s := seqVals{}
				s.mo, _ = strconv.Atoi(rec[0])
				s.ml, _ = strconv.Atoi(rec[1])
				s.ll, _ = strconv.Atoi(rec[2])
				want[tt.Name] = append(want[tt.Name], s)
			}
			o.Close()
		}
	}
	zr := testCreateZipReader("testdata/seqs.zip", t)
	tb := t
	for _, tt := range zr.File {
		var ref testSequence
		if !ref.parse(tt.Name) {
			tb.Skip("unable to parse:", tt.Name)
		}
		r, err := tt.Open()
		if err != nil {
			tb.Error(err)
			return
		}

		seqData, err := io.ReadAll(r)
		if err != nil {
			tb.Error(err)
			return
		}
		var buf = bytes.NewBuffer(seqData)
		s := readDecoders(tb, buf, ref)
		seqs := make([]seqVals, ref.n)

		t.Run(tt.Name, func(t *testing.T) {
			fatalIf := func(err error) {
				if err != nil {
					t.Fatal(err)
				}
			}
			fatalIf(s.br.init(buf.Bytes()))
			fatalIf(s.litLengths.init(s.br))
			fatalIf(s.offsets.init(s.br))
			fatalIf(s.matchLengths.init(s.br))

			err := s.decode(seqs)
			if err != nil {
				t.Error(err)
			}
			if writeWant {
				w, err := zw.Create(tt.Name)
				fatalIf(err)
				c := csv.NewWriter(w)
				w.Write(fmt.Appendf(nil, "%d,%d,%d\n", s.prevOffset[0], s.prevOffset[1], s.prevOffset[2]))
				for _, seq := range seqs {
					c.Write([]string{strconv.Itoa(seq.mo), strconv.Itoa(seq.ml), strconv.Itoa(seq.ll)})
				}
				c.Flush()
			} else {
				if s.prevOffset != wantOffsets[tt.Name] {
					t.Errorf("want offsets %v, got %v", wantOffsets[tt.Name], s.prevOffset)
				}

				if !reflect.DeepEqual(want[tt.Name], seqs) {
					t.Errorf("got %v\nwant %v", seqs, want[tt.Name])
				}
			}
		})
	}
	if writeWant {
		zw.Close()
		os.WriteFile("testdata/seqs-want.zip", buf.Bytes(), os.ModePerm)
	}
}

func Test_seqdec_execute(t *testing.T) {
	zr := testCreateZipReader("testdata/seqs.zip", t)
	tb := t
	for _, tt := range zr.File {
		var ref testSequence
		if !ref.parse(tt.Name) {
			tb.Skip("unable to parse:", tt.Name)
		}
		r, err := tt.Open()
		if err != nil {
			tb.Error(err)
			return
		}

		seqData, err := io.ReadAll(r)
		if err != nil {
			tb.Error(err)
			return
		}
		var buf = bytes.NewBuffer(seqData)
		s := readDecoders(tb, buf, ref)
		seqs := make([]seqVals, ref.n)

		fatalIf := func(err error) {
			if err != nil {
				tb.Fatal(err)
			}
		}
		fatalIf(s.br.init(buf.Bytes()))
		fatalIf(s.litLengths.init(s.br))
		fatalIf(s.offsets.init(s.br))
		fatalIf(s.matchLengths.init(s.br))

		fatalIf(s.decode(seqs))
		hist := guard.Input(tb, make([]byte, ref.win))
		lits := guard.Input(tb, make([]byte, ref.lits+compressedBlockOverAlloc))[:ref.lits]

		t.Run(tt.Name, func(t *testing.T) {
			// Prefetch off, then forced on (which on these small windows
			// exercises the history-buffer redirect); output must match.
			var outs [2][]byte
			for i, on := range []bool{false, true} {
				restore := forceTwoPass(on)
				s.literals = lits
				s.out = nil
				err := s.execute(seqs, hist)
				restore()
				if err != nil {
					t.Fatal(err)
				}
				if len(s.out) != s.seqSize {
					t.Errorf("want %d != got %d", s.seqSize, len(s.out))
				}
				outs[i] = s.out
			}
			if !bytes.Equal(outs[0], outs[1]) {
				t.Error("output differs with the match prefetch enabled")
			}
		})
	}
}

func Test_seqdec_decodeSync(t *testing.T) {
	run := func(t *testing.T) {
		zr := testCreateZipReader("testdata/seqs.zip", t)
		tb := t
		for _, tt := range zr.File {
			var ref testSequence
			if !ref.parse(tt.Name) {
				tb.Skip("unable to parse:", tt.Name)
			}
			r, err := tt.Open()
			if err != nil {
				tb.Error(err)
				return
			}

			seqData, err := io.ReadAll(r)
			if err != nil {
				tb.Error(err)
				return
			}
			var buf = bytes.NewBuffer(seqData)
			s := readDecoders(tb, buf, ref)

			lits := guard.Input(tb, make([]byte, ref.lits+compressedBlockOverAlloc))[:ref.lits]
			hist := guard.Input(tb, make([]byte, ref.win))
			t.Run(tt.Name, func(t *testing.T) {
				fatalIf := func(err error) {
					if err != nil {
						t.Fatal(err)
					}
				}
				// decodeSyncSimple picks the implementation from the output
				// buffer geometry: below a block of capacity it declines and the
				// pure-Go loop runs; at exactly a block the assembly runs with
				// bounds-exact copies; with compressedBlockOverAlloc slack on top
				// it runs with the extended 16-byte-block copies. Run all three
				// and require identical output, so the Go loop is the reference
				// for both assembly variants. The selector is asked directly, so
				// a geometry that does not select what the variant claims fails
				// here instead of silently running the Go loop three times. On
				// builds without the assembly all three take the Go loop.
				variants := []struct {
					name     string
					outCap   int
					wantSafe bool
				}{
					{"go", 0, true},
					{"asm-safe", maxCompressedBlockSize, true},
					{"asm-unsafe", maxCompressedBlockSizeAlloc, !haveUnsafeAsm},
				}
				var want []byte
				var wantPrevOffset [3]int
				for i, v := range variants {
					fatalIf(s.br.init(buf.Bytes()))
					fatalIf(s.litLengths.init(s.br))
					fatalIf(s.offsets.init(s.br))
					fatalIf(s.matchLengths.init(s.br))
					s.literals = lits
					s.prevOffset = ref.prevOffsets
					s.out = guard.Output(t, v.outCap)[:0]
					usesSafe := decodeSyncUsesSafe(&s)
					supported, err := s.decodeSyncSimple(hist)
					switch {
					case v.name == "go":
						if supported {
							t.Fatalf("%s: decodeSyncSimple accepted a buffer of capacity %d", v.name, v.outCap)
						}
						err = s.decodeSync(hist)
					case !supported && !haveSeqdecAsm:
						err = s.decodeSync(hist)
					case !supported:
						t.Fatalf("%s: decodeSyncSimple declined a buffer of capacity %d", v.name, v.outCap)
					case usesSafe != v.wantSafe:
						t.Fatalf("%s: safe copies = %v, want %v", v.name, usesSafe, v.wantSafe)
					}
					if err != nil {
						t.Fatalf("%s: %v", v.name, err)
					}
					if i == 0 {
						want = append([]byte(nil), s.out...)
						wantPrevOffset = s.prevOffset
					} else {
						if !bytes.Equal(s.out, want) {
							t.Errorf("%s: output differs from the go path (%d vs %d bytes)", v.name, len(s.out), len(want))
						}
						if s.prevOffset != wantPrevOffset {
							t.Errorf("%s: prevOffset = %v, want %v", v.name, s.prevOffset, wantPrevOffset)
						}
					}
				}
			})
		}
	}
	run(t)
	if cpuinfo.HasBMI2() {
		defer cpuinfo.DisableBMI2()()
		t.Run("nobmi2", run)
	}
}

// TestExecuteShortSequences runs execute on random sequences around the
// 16-byte copies, with and without a dictionary, at every spare output
// capacity from 0 to 32 bytes, against a byte-by-byte reference.
func TestExecuteShortSequences(t *testing.T) {
	rng := rand.New(rand.NewSource(1))
	random := func(n int) []byte {
		b := make([]byte, n)
		rng.Read(b)
		return b
	}
	hist, dict := guard.Input(t, random(100)), guard.Input(t, random(100))

	tests := []struct {
		name       string
		dict, hist []byte
	}{
		{"nodict", nil, hist},
		{"dict", dict, hist},
		{"dict-nohist", dict, nil},
		{"dict-tiny-nohist", guard.Input(t, random(3)), nil},
	}
	for _, tt := range tests {
		// The reference output is everything after dict and hist.
		ref := append(append([]byte(nil), tt.dict...), tt.hist...)
		base := len(ref)
		var seqs []seqVals
		var lits []byte
		for i := range 3000 {
			ll, ml := rng.Intn(21), 3+rng.Intn(18)
			last := i == 2999
			if last {
				ll = 5
			}
			l := random(ll)
			lits = append(lits, l...)
			ref = append(ref, l...)
			inHist := len(ref) - len(tt.dict)
			mo := min(16+rng.Intn(25), max(inHist, 1))
			switch rng.Intn(8) {
			case 0:
				// Overlaps the 16-byte copy unless done bytewise.
				mo, ml = 1+rng.Intn(15), 12+rng.Intn(5)
			case 1:
				if inHist > 0 {
					mo = 1 + rng.Intn(inHist)
				}
			case 2:
				mo = 1 + rng.Intn(len(ref))
			}
			mo = min(mo, len(ref))
			if last {
				// Ends the output at a fixed distance from the capacity.
				ml, mo = 10, 20
			}
			for range ml {
				ref = append(ref, ref[len(ref)-mo])
			}
			seqs = append(seqs, seqVals{ll: ll, ml: ml, mo: mo})
		}
		want := ref[base:]

		for _, litExtra := range []int{0, 16} {
			for extra := range 33 {
				t.Run(fmt.Sprintf("%s/litextra=%d/extra=%d", tt.name, litExtra, extra), func(t *testing.T) {
					s := sequenceDecs{
						dict:       tt.dict,
						literals:   guard.Input(t, slices.Concat(lits, make([]byte, litExtra)))[:len(lits)],
						out:        guard.Output(t, len(want)+extra)[:0],
						seqSize:    len(want),
						windowSize: 1 << 17,
					}
					if err := s.execute(seqs, tt.hist); err != nil {
						t.Fatal(err)
					}
					if !bytes.Equal(s.out, want) {
						t.Fatal("output mismatch")
					}
				})
			}
		}
	}

	// A match starting one byte before the dictionary is an error.
	for _, h := range [][]byte{hist, nil} {
		s := sequenceDecs{
			dict:       dict,
			literals:   make([]byte, 0, 16),
			out:        make([]byte, 0, 64),
			seqSize:    4,
			windowSize: 1 << 17,
		}
		if err := s.execute([]seqVals{{ml: 4, mo: len(h) + len(dict) + 1}}, h); err == nil {
			t.Fatalf("hist=%d: offset before the dictionary decoded without error", len(h))
		}
	}
}

// TestMatchSource checks the bounds of matchSource. out holds 100 bytes of
// output, matches start at p = 50, the history is 30 bytes and the
// dictionary 20.
func TestMatchSource(t *testing.T) {
	out := make([]byte, 100)
	hist := make([]byte, 30)
	dict := make([]byte, 20)
	for i := range out {
		out[i] = byte(i)
	}
	for i := range hist {
		hist[i] = byte(100 + i)
	}
	for i := range dict {
		dict[i] = byte(200 + i)
	}
	const p = 50
	tests := []struct {
		name       string
		mo, n, win int
		want       []byte // nil: general path
	}{
		{"out, offset n", 16, 16, 100, out[34:50]},
		{"out, overlaps", 15, 16, 100, nil},
		{"out, long", 30, 30, 100, out[20:50]},
		{"out, long overlaps", 29, 30, 100, nil},
		{"out, offset p", 50, 16, 100, out[0:16]},
		{"out, window", 40, 16, 40, out[10:26]},
		{"out, past window", 41, 16, 40, nil},
		{"hist, start n", 66, 16, 100, hist[14:30]},
		{"hist, start n-1", 65, 16, 100, nil},
		{"hist, start len", 80, 16, 100, hist[0:16]},
		{"hist, long", 80, 30, 100, hist[0:30]},
		{"hist into dict", 81, 16, 100, nil},
		{"hist, window", 66, 16, 66, hist[14:30]},
		{"hist, past window", 66, 16, 65, nil},
		{"dict, reach n", 96, 16, 100, dict[4:20]},
		{"dict, reach n-1", 95, 16, 100, nil},
		{"dict, reach len", 100, 16, 100, dict[0:16]},
		{"dict, past start", 101, 16, 100, nil},
		{"dict, long", 100, 20, 100, dict[0:20]},
		{"dict, long reach n-1", 99, 20, 100, nil},
	}
	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			got := matchSource(out, hist, dict, p, tt.mo, tt.n, tt.win)
			if (got == nil) != (tt.want == nil) || !bytes.Equal(got, tt.want) {
				t.Fatalf("matchSource(mo=%d, n=%d, window=%d) = %v, want %v", tt.mo, tt.n, tt.win, got, tt.want)
			}
		})
	}
}

// TestOverlapCopy checks overlapCopy against a bytewise copy.
func TestOverlapCopy(t *testing.T) {
	tests := []struct{ mo, n int }{
		{1, 1}, {1, 2}, {1, 100}, {2, 3}, {3, 10}, {7, 50}, {15, 16},
		{16, 17}, {17, 1000}, {5, 5}, {0, 4},
	}
	for _, tt := range tests {
		t.Run(fmt.Sprintf("mo=%d/n=%d", tt.mo, tt.n), func(t *testing.T) {
			const prefix = 40
			want := make([]byte, prefix+tt.n)
			for i := range want[:prefix] {
				want[i] = byte(i*7 + 1)
			}
			got := append([]byte(nil), want...)
			for i := prefix; i < len(want) && tt.mo > 0; i++ {
				want[i] = want[i-tt.mo]
			}
			overlapCopy(got, prefix-tt.mo, prefix, tt.n)
			if !bytes.Equal(got, want) {
				t.Fatalf("got %v, want %v", got[prefix:], want[prefix:])
			}
		})
	}
}

// TestUseSafeDecodeSyncFrameBound checks the copy variant chosen when the
// frame size is known: only the current block needs the slack, so a buffer
// sized exactly to the frame uses the extended copies until the last block.
func TestUseSafeDecodeSyncFrameBound(t *testing.T) {
	if !haveUnsafeAsm {
		t.Skip("no extended-copy variant on this build")
	}
	const mb = maxCompressedBlockSize
	tests := []struct {
		name      string
		remaining int // maxSyncLen: bytes the frame may still produce
		free      int // cap(out) - len(out)
		wantSafe  bool
	}{
		{"exact frame, far from end", 4 << 20, 4 << 20, false},
		{"exact frame, one block left", mb, mb, true},
		{"exact frame, last small block", 1000, 1000, true},
		{"last small block with slack", 1000, 1000 + compressedBlockOverAlloc, false},
		{"last small block, slack minus one", 1000, 1000 + compressedBlockOverAlloc - 1, true},
		{"buffer below frame, block fits", 4 << 20, mb + compressedBlockOverAlloc, false},
		{"buffer below frame, block lacks slack", 4 << 20, mb + compressedBlockOverAlloc - 1, true},
	}
	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			s := sequenceDecs{
				windowSize: 8 << 20,
				maxSyncLen: uint64(tt.remaining),
				out:        make([]byte, 100, 100+tt.free),
				literals:   make([]byte, 10, 10+compressedBlockOverAlloc),
			}
			if got := decodeSyncUsesSafe(&s); got != tt.wantSafe {
				t.Errorf("safe copies = %v, want %v", got, tt.wantSafe)
			}
		})
	}
}

func Benchmark_seqdec_decode(b *testing.B) {
	benchmark_seqdec_decode(b)
}

func benchmark_seqdec_decode(b *testing.B) {
	zr := testCreateZipReader("testdata/seqs.zip", b)
	tb := b
	for _, tt := range zr.File {
		var ref testSequence
		if !ref.parse(tt.Name) {
			tb.Skip("unable to parse:", tt.Name)
		}
		r, err := tt.Open()
		if err != nil {
			tb.Error(err)
			return
		}

		seqData, err := io.ReadAll(r)
		if err != nil {
			tb.Error(err)
			return
		}
		var buf = bytes.NewBuffer(seqData)
		s := readDecoders(tb, buf, ref)
		seqs := make([]seqVals, ref.n)

		b.Run(tt.Name, func(b *testing.B) {
			fatalIf := func(err error) {
				if err != nil {
					b.Fatal(err)
				}
			}
			b.ReportAllocs()
			b.ResetTimer()
			t := time.Now()
			decoded := 0
			remain := uint(0)
			for i := 0; i < b.N; i++ {
				fatalIf(s.br.init(buf.Bytes()))
				fatalIf(s.litLengths.init(s.br))
				fatalIf(s.offsets.init(s.br))
				fatalIf(s.matchLengths.init(s.br))
				remain = s.br.remain()
				err := s.decode(seqs)
				if err != nil {
					b.Fatal(err)
				}
				decoded += ref.n
			}
			b.ReportMetric(float64(decoded)/time.Since(t).Seconds(), "seq/s")
			b.ReportMetric(float64(remain)/float64(s.nSeqs), "b/seq")
		})
	}
}

func Benchmark_seqdec_execute(b *testing.B) {
	zr := testCreateZipReader("testdata/seqs.zip", b)
	tb := b
	for _, tt := range zr.File {
		var ref testSequence
		if !ref.parse(tt.Name) {
			tb.Skip("unable to parse:", tt.Name)
		}
		r, err := tt.Open()
		if err != nil {
			tb.Error(err)
			return
		}

		seqData, err := io.ReadAll(r)
		if err != nil {
			tb.Error(err)
			return
		}
		var buf = bytes.NewBuffer(seqData)
		s := readDecoders(tb, buf, ref)
		seqs := make([]seqVals, ref.n)

		fatalIf := func(err error) {
			if err != nil {
				b.Fatal(err)
			}
		}
		fatalIf(s.br.init(buf.Bytes()))
		fatalIf(s.litLengths.init(s.br))
		fatalIf(s.offsets.init(s.br))
		fatalIf(s.matchLengths.init(s.br))

		fatalIf(s.decode(seqs))
		hist := make([]byte, ref.win)
		lits := s.literals

		b.Run(tt.Name, func(b *testing.B) {
			b.ReportAllocs()
			b.SetBytes(int64(s.seqSize))
			b.ResetTimer()
			t := time.Now()
			decoded := 0
			for i := 0; i < b.N; i++ {
				s.literals = lits
				if len(s.out) > 0 {
					s.out = s.out[:0]
				}
				fatalIf(s.execute(seqs, hist))
				decoded += ref.n
			}
			b.ReportMetric(float64(decoded)/time.Since(t).Seconds(), "seq/s")
		})
	}
}

func Benchmark_seqdec_decodeSync(b *testing.B) {
	zr := testCreateZipReader("testdata/seqs.zip", b)
	tb := b
	for _, tt := range zr.File {
		var ref testSequence
		if !ref.parse(tt.Name) {
			tb.Skip("unable to parse:", tt.Name)
		}
		r, err := tt.Open()
		if err != nil {
			tb.Error(err)
			return
		}

		seqData, err := io.ReadAll(r)
		if err != nil {
			tb.Error(err)
			return
		}
		var buf = bytes.NewBuffer(seqData)
		s := readDecoders(tb, buf, ref)

		lits := s.literals
		hist := make([]byte, ref.win)
		// Give the output the geometry the decoder sees in production, a
		// block of capacity plus compressedBlockOverAlloc slack, so
		// decodeSyncSimple takes the assembly path with the extended copies.
		// With no capacity it declines and the pure-Go loop is what gets
		// timed.
		s.out = make([]byte, 0, maxCompressedBlockSizeAlloc)
		b.Run(tt.Name, func(b *testing.B) {
			fatalIf := func(err error) {
				if err != nil {
					b.Fatal(err)
				}
			}
			decoded := 0
			b.ReportAllocs()
			b.ResetTimer()
			t := time.Now()

			for i := 0; i < b.N; i++ {
				fatalIf(s.br.init(buf.Bytes()))
				fatalIf(s.litLengths.init(s.br))
				fatalIf(s.offsets.init(s.br))
				fatalIf(s.matchLengths.init(s.br))
				s.literals = lits
				s.prevOffset = ref.prevOffsets
				s.out = s.out[:0]
				err := s.decodeSync(hist)
				if err != nil {
					b.Fatal(err)
				}
				b.SetBytes(int64(len(s.out)))
				decoded += ref.n
			}
			b.ReportMetric(float64(decoded)/time.Since(t).Seconds(), "seq/s")
		})
	}
}

func testCreateZipReader(path string, tb testing.TB) *zip.Reader {
	failOnError := func(err error) {
		if err != nil {
			tb.Fatal(err)
		}
	}

	data, err := os.ReadFile(path)
	failOnError(err)

	zr, err := zip.NewReader(bytes.NewReader(data), int64(len(data)))
	failOnError(err)

	return zr
}

// TestDecoderShortSequenceCopies round-trips inputs built so that their
// sequences cluster at the boundaries the assembly copy paths treat
// differently: literal runs of 0, 16 and 17 bytes and matches of 16 and 17
// bytes. The extended copies write the first 16-byte block of every literal
// run and match unconditionally and loop only past 16 bytes, so a bug there
// shows up as corruption at exactly these lengths. The inputs are random
// runs of the stated length between repeated words of the stated length; the
// encoder decides the actual sequences, so the lengths cluster at rather than
// equal the boundary. That the clustering is close enough is checked by
// mutation: with the match tail threshold in the generator off by one, the
// 17-byte-word cases fail with a CRC error.
//
// Both the DecodeAll path (decodeSync) and the streaming path (decode +
// executeSimple) are exercised. Both allocate their buffers with
// compressedBlockOverAlloc slack and so run the extended copies; the
// selection itself is asserted by Test_seqdec_decodeSync on recorded blocks.
func TestDecoderShortSequenceCopies(t *testing.T) {
	rng := rand.New(rand.NewSource(1))
	randomBytes := func(n int) []byte {
		b := make([]byte, n)
		rng.Read(b)
		return b
	}
	// Enough for several blocks so matches also reach into block history.
	const inputSize = 300 << 10

	tests := []struct {
		name     string
		wordLens []int // lengths of the repeated words the encoder should match
		litLens  []int // lengths of the random runs between words
		// if set, repeat 3..20 bytes from offsets 1..maxOffset instead of words
		maxOffset int
	}{
		{name: "words16-lits0", wordLens: []int{16}, litLens: []int{0}},
		{name: "words17-lits0", wordLens: []int{17}, litLens: []int{0}},
		{name: "words16-lits16", wordLens: []int{16}, litLens: []int{16}},
		{name: "words17-lits17", wordLens: []int{17}, litLens: []int{17}},
		{name: "words15-lits1", wordLens: []int{15}, litLens: []int{1}},
		{name: "mixed", wordLens: []int{4, 5, 8, 15, 16, 17, 31, 32, 33}, litLens: []int{0, 0, 0, 1, 2, 15, 16, 17, 32, 33}},
		{name: "words32-lits0", wordLens: []int{32}, litLens: []int{0}},
		{name: "words33-lits0", wordLens: []int{33}, litLens: []int{0}},
		{name: "long-words", wordLens: []int{47, 48, 63, 64, 65, 96, 97, 200}, litLens: []int{0, 0, 1, 16, 17}},
		{name: "offsets40-lits20", litLens: []int{0, 1, 2, 5, 15, 16, 17, 20}, maxOffset: 40},
	}
	levels := []EncoderLevel{SpeedFastest, SpeedDefault, SpeedBetterCompression, SpeedBestCompression, SpeedUltraCompression}

	dec, err := NewReader(nil)
	if err != nil {
		t.Fatal(err)
	}
	defer dec.Close()

	for _, tc := range tests {
		var words [][]byte
		for _, n := range tc.wordLens {
			for range 8 {
				words = append(words, randomBytes(n))
			}
		}
		input := make([]byte, 0, inputSize+64)
		for len(input) < inputSize {
			if n := tc.litLens[rng.Intn(len(tc.litLens))]; n > 0 {
				input = append(input, randomBytes(n)...)
			}
			if tc.maxOffset == 0 {
				input = append(input, words[rng.Intn(len(words))]...)
			} else if mo := 1 + rng.Intn(tc.maxOffset); mo <= len(input) {
				for range 3 + rng.Intn(18) {
					input = append(input, input[len(input)-mo])
				}
			}
		}

		for _, level := range levels {
			// Ultra is slow under race; one case covers its 3-byte matches.
			if isRaceTest && level == SpeedUltraCompression && tc.maxOffset == 0 {
				continue
			}
			t.Run(tc.name+"/"+level.String(), func(t *testing.T) {
				enc, err := NewWriter(nil, WithEncoderLevel(level))
				if err != nil {
					t.Fatal(err)
				}
				compressed := enc.EncodeAll(input, nil)
				enc.Close()

				got, err := dec.DecodeAll(compressed, nil)
				if err != nil {
					t.Fatalf("DecodeAll: %v", err)
				}
				if !bytes.Equal(got, input) {
					t.Fatalf("DecodeAll output mismatch (len %d vs %d)", len(got), len(input))
				}

				decodeSyncGoOnly = true
				restore := forceTwoPass(false)
				got, err = dec.DecodeAll(compressed, nil)
				decodeSyncGoOnly = false
				restore()
				if err != nil {
					t.Fatalf("DecodeAll (Go): %v", err)
				}
				if !bytes.Equal(got, input) {
					t.Fatalf("DecodeAll (Go) output mismatch (len %d vs %d)", len(got), len(input))
				}

				restore = forceTwoPass(true)
				got, err = dec.DecodeAll(compressed, nil)
				restore()
				if err != nil {
					t.Fatalf("DecodeAll (two-pass): %v", err)
				}
				if !bytes.Equal(got, input) {
					t.Fatalf("DecodeAll (two-pass) output mismatch (len %d vs %d)", len(got), len(input))
				}

				if err := dec.Reset(bytes.NewReader(compressed)); err != nil {
					t.Fatal(err)
				}
				got, err = io.ReadAll(dec)
				if err != nil {
					t.Fatalf("streaming decode: %v", err)
				}
				if !bytes.Equal(got, input) {
					t.Fatalf("streaming output mismatch (len %d vs %d)", len(got), len(input))
				}
			})
		}
	}
}

// TestReadNCountSymbolPastTable checks that a table description cannot give
// a count to a symbol past its table's range by reaching it through a run
// of zero counts.
func TestReadNCountSymbolPastTable(t *testing.T) {
	initPredefined()
	// Offsets: counts for 0..28, a zero run over 29..39, then a count for 40.
	var enc fseEncoder
	enc.actualTableLog = 5
	enc.symbolLen = 41
	enc.norm[0] = 3
	for i := 1; i < 29; i++ {
		enc.norm[i] = 1
	}
	enc.norm[40] = 1
	hdr, err := enc.writeCount(nil)
	if err != nil {
		t.Fatal(err)
	}
	br := byteReader{b: append(hdr, make([]byte, 8)...)}
	var dec fseDecoder
	if err := dec.readNCount(&br, tableOffsets); err == nil {
		t.Fatalf("accepted offsets table with symbolLen %d > %d", dec.symbolLen, maxOffsetLengthSymbol+1)
	}
}

// TestDecodeOverlappingMatches decodes periodic data, which the encoder
// turns into long matches whose offset is the period and whose length is
// many periods, so the copy overlaps its own output. Offsets of 16 and
// above are copied in 16-byte blocks; shorter ones byte by byte. Both the
// fast copies (output with slack) and the bounds-exact ones (output sized
// exactly) must reproduce the input.
func TestDecodeOverlappingMatches(t *testing.T) {
	rng := rand.New(rand.NewSource(1))
	enc, err := NewWriter(nil, WithEncoderLevel(SpeedBestCompression))
	if err != nil {
		t.Fatal(err)
	}
	defer enc.Close()
	dec, err := NewReader(nil, WithDecoderConcurrency(1))
	if err != nil {
		t.Fatal(err)
	}
	defer dec.Close()

	for _, period := range []int{3, 8, 15, 16, 17, 31, 32, 33, 100, 1000} {
		for _, tail := range []int{0, 1, 15, 16, 17} {
			pattern := make([]byte, period)
			rng.Read(pattern)
			input := bytes.Repeat(pattern, (64<<10)/period+1)
			input = append(input, bytes.Repeat(pattern, tail/period+1)[:tail]...)
			comp := enc.EncodeAll(input, nil)

			name := fmt.Sprintf("period=%d/tail=%d", period, tail)
			// DecodeAll uses decodeSync, or with twopass decode and
			// executeSimple; the concurrent Reader uses executeSimple.
			for _, twoPass := range []bool{false, true} {
				path := ""
				if twoPass {
					path = "/twopass"
				}
				t.Run(name+path+"/slack", func(t *testing.T) {
					if twoPass {
						defer forceTwoPass(true)()
					}
					got, err := dec.DecodeAll(comp, nil)
					if err != nil {
						t.Fatal(err)
					}
					if !bytes.Equal(got, input) {
						t.Fatal("output mismatch")
					}
				})
				t.Run(name+path+"/exact", func(t *testing.T) {
					if twoPass {
						defer forceTwoPass(true)()
					}
					got, err := dec.DecodeAll(comp, make([]byte, 0, len(input)))
					if err != nil {
						t.Fatal(err)
					}
					if !bytes.Equal(got, input) {
						t.Fatal("output mismatch")
					}
				})
			}
			t.Run(name+"/concurrent", func(t *testing.T) {
				r, err := NewReader(bytes.NewReader(comp), WithDecoderConcurrency(4))
				if err != nil {
					t.Fatal(err)
				}
				defer r.Close()
				got, err := io.ReadAll(r)
				if err != nil {
					t.Fatal(err)
				}
				if !bytes.Equal(got, input) {
					t.Fatal("output mismatch")
				}
			})
		}
	}
}

// twoPassTestInput builds ~6 MiB whose matches reach across the whole
// window: random vocabulary text, then copies from up to 4 MiB back.
func twoPassTestInput() []byte {
	rng := rand.New(rand.NewSource(7))
	vocab := make([][]byte, 4096)
	for i := range vocab {
		w := make([]byte, 3+rng.Intn(8))
		for j := range w {
			w[j] = byte('a' + rng.Intn(26))
		}
		vocab[i] = w
	}
	buf := make([]byte, 0, 6<<20)
	for len(buf) < 4<<20 {
		buf = append(buf, vocab[rng.Intn(len(vocab))]...)
		buf = append(buf, " ,.\n"[rng.Intn(4)])
	}
	for len(buf) < 6<<20 {
		for i := rng.Intn(4); i > 0; i-- {
			buf = append(buf, byte(rng.Intn(256)))
		}
		n := 4 + rng.Intn(60)
		off := 1 + rng.Intn(4<<20)
		src := len(buf) - off
		buf = append(buf, buf[src:src+n]...)
	}
	return buf
}

// forceTwoPass makes the synchronous decoder take the two-pass path on every
// block (on) or the one-pass path (off) whatever the data, and returns a
// function restoring the thresholds.
func forceTwoPass(on bool) func() {
	a, b := decodeTwoPassMinWindow, twoPassMinFarShare
	if on {
		decodeTwoPassMinWindow, twoPassMinFarShare = 0, 0
	} else {
		decodeTwoPassMinWindow, twoPassMinFarShare = math.MaxInt, 257
	}
	return func() { decodeTwoPassMinWindow, twoPassMinFarShare = a, b }
}

// TestSequenceDecsUseTwoPass checks the two-pass decision against each kind
// of offset table.
func TestSequenceDecsUseTwoPass(t *testing.T) {
	defer forceTwoPass(false)()
	decodeTwoPassMinWindow, twoPassMinFarShare = 1<<20, 46

	// fseTable: log-8 table with far slots on codes 20-22 (two of them -1),
	// the rest on code 3.
	fseTable := func(far int) *fseDecoder {
		f := &fseDecoder{actualTableLog: 8, symbolLen: twoPassFarCode + 3}
		f.norm[3] = int16(256 - far)
		f.norm[twoPassFarCode] = int16(far - 2)
		f.norm[twoPassFarCode+1] = -1
		f.norm[twoPassFarCode+2] = -1
		return f
	}
	rle := func(code uint8) *fseDecoder {
		return &fseDecoder{actualTableLog: 0, maxBits: code}
	}
	predefined := &fseDecoder{preDefined: true}

	tests := []struct {
		name   string
		fse    *fseDecoder
		window int
		want   bool
	}{
		{"fse at threshold", fseTable(46), 1 << 20, true},
		{"fse at threshold small window", fseTable(46), 1<<20 - 1, false},
		{"fse below threshold", fseTable(45), 1 << 30, false},
		{"fse far only", fseTable(256), 1 << 20, true},
		{"fse none far", fseTable(2), 1 << 30, false},
		{"fse no far codes in table", &fseDecoder{actualTableLog: 8, symbolLen: twoPassFarCode}, 1 << 20, false},
		{"rle large window", rle(uint8(twoPassFarCode - 1)), 1 << 20, true},
		{"rle small window", rle(uint8(twoPassFarCode)), 1<<20 - 1, false},
		{"predefined small window", predefined, 1<<20 - 1, false},
		{"predefined large window", predefined, 1 << 20, true},
		{"no table small window", nil, 1<<20 - 1, false},
		{"no table large window", nil, 1 << 20, true},
	}
	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			s := sequenceDecs{windowSize: tt.window}
			s.offsets.fse = tt.fse
			if got := s.useTwoPass(); got != tt.want {
				t.Errorf("useTwoPass = %v, want %v (share %d)", got, tt.want, tt.fse.codeShare(twoPassFarCode))
			}
		})
	}
}

// TestDecodeTwoPassMatchesOnePass forces both the two-pass and the one-pass
// path on any architecture and checks every DecodeAll and Reader shape, plus
// rejection of corrupt input, on each.
func TestDecodeTwoPassMatchesOnePass(t *testing.T) {
	input := twoPassTestInput()
	frames := map[string][]byte{}
	for _, lvl := range []EncoderLevel{SpeedDefault, SpeedBestCompression} {
		enc, err := NewWriter(nil, WithEncoderLevel(lvl), WithWindowSize(8<<20))
		if err != nil {
			t.Fatal(err)
		}
		frames[lvl.String()] = enc.EncodeAll(input, nil)
		enc.Close()
	}

	paths := []struct {
		name string
		on   bool
	}{
		{"two-pass+prefetch", true},
		{"one-pass", false},
	}
	for _, p := range paths {
		for name, comp := range frames {
			t.Run(p.name+"/"+name, func(t *testing.T) {
				defer forceTwoPass(p.on)()

				dec, err := NewReader(nil, WithDecoderConcurrency(1))
				if err != nil {
					t.Fatal(err)
				}
				defer dec.Close()

				got, err := dec.DecodeAll(comp, nil)
				if err != nil {
					t.Fatal("DecodeAll:", err)
				}
				if !bytes.Equal(got, input) {
					t.Fatal("DecodeAll output differs from input")
				}

				// A non-empty dst puts the history in a separate buffer.
				prefix := []byte("prefix bytes that are not part of the frame")
				got, err = dec.DecodeAll(comp, append([]byte(nil), prefix...))
				if err != nil {
					t.Fatal("DecodeAll with prefix:", err)
				}
				if !bytes.Equal(got, append(append([]byte(nil), prefix...), input...)) {
					t.Fatal("DecodeAll with prefix: output differs from input")
				}

				// Exactly sized dst.
				got, err = dec.DecodeAll(comp, make([]byte, 0, len(input)))
				if err != nil {
					t.Fatal("DecodeAll exact:", err)
				}
				if !bytes.Equal(got, input) {
					t.Fatal("DecodeAll exact: output differs from input")
				}

				for _, n := range []int{1, 2} {
					rdr, err := NewReader(bytes.NewReader(comp), WithDecoderConcurrency(n))
					if err != nil {
						t.Fatal(err)
					}
					got, err = io.ReadAll(rdr)
					rdr.Close()
					if err != nil {
						t.Fatalf("Reader concurrency %d: %v", n, err)
					}
					if !bytes.Equal(got, input) {
						t.Fatalf("Reader concurrency %d: output differs from input", n)
					}
				}

				// Corrupt input must error, not panic.
				bad := append([]byte(nil), comp...)
				for i := len(bad) / 3; i < len(bad); i += len(bad) / 7 {
					bad[i] ^= 0x5a
				}
				if _, err := dec.DecodeAll(bad, nil); err == nil {
					t.Fatal("corrupted frame decoded without error")
				}
				if _, err := dec.DecodeAll(comp[:len(comp)*2/3], nil); err == nil {
					t.Fatal("truncated frame decoded without error")
				}
			})
		}
	}
}

// TestSilesiaAsmVsGo decodes Silesia with the assembly sequence decoder,
// with the Go one and, on amd64 with BMI2, with the assembly that does not
// use BMI2. The inputs are Go encodings at two levels and the C CLI's
// encodings in testdata/silesia.tar*.zst.
func TestSilesiaAsmVsGo(t *testing.T) {
	want := silesiatest.Tar(t)
	type input struct {
		name string
		comp []byte
	}
	var inputs []input
	for _, level := range []EncoderLevel{SpeedDefault, SpeedBestCompression} {
		enc, err := NewWriter(nil, WithEncoderLevel(level))
		if err != nil {
			t.Fatal(err)
		}
		inputs = append(inputs, input{"go-" + level.String(), enc.EncodeAll(want, nil)})
		enc.Close()
	}
	for _, f := range silesiatest.ZstdFiles() {
		comp, err := os.ReadFile(f)
		if err != nil {
			t.Fatal(err)
		}
		inputs = append(inputs, input{filepath.Base(f), comp})
	}

	decoders := []struct {
		name  string
		setup func() (restore func())
	}{
		{"asm", func() func() { return func() {} }},
		{"go", func() func() {
			// One pass only: the two-pass path executes with assembly.
			restore := forceTwoPass(false)
			decodeSyncGoOnly = true
			return func() { decodeSyncGoOnly = false; restore() }
		}},
	}
	if cpuinfo.HasBMI2() {
		decoders = append(decoders, struct {
			name  string
			setup func() (restore func())
		}{"asm-nobmi2", cpuinfo.DisableBMI2})
	}

	dec, err := NewReader(nil, WithDecoderConcurrency(1))
	if err != nil {
		t.Fatal(err)
	}
	defer dec.Close()
	dst := make([]byte, 0, len(want))
	for _, in := range inputs {
		for _, d := range decoders {
			t.Run(in.name+"/"+d.name, func(t *testing.T) {
				defer d.setup()()
				got, err := dec.DecodeAll(in.comp, dst[:0])
				if err != nil {
					t.Fatal(err)
				}
				if !bytes.Equal(got, want) {
					t.Fatal("output differs from silesia.tar")
				}
			})
		}
	}
}

func TestSeqdecDictFastPath(t *testing.T) {
	initPredefined()
	for _, tt := range []struct {
		win, out, hist, dict, bound int
		want                        bool
	}{
		{2048, 0, 0, 4096, 1024, true},
		{2048, 1024, 0, 4096, 1024, true},
		{2048, 1025, 0, 4096, 1024, false},
		{2048, 0, 1, 4096, 1024, false},
		{1024, 0, 0, 4096, 2048, false},
		{math.MaxInt - 10, 0, 0, 16, 1024, false},
	} {
		s := sequenceDecs{windowSize: tt.win, out: make([]byte, tt.out), dict: make([]byte, tt.dict)}
		if got := s.canUseDictAsHist(make([]byte, tt.hist), tt.bound); got != tt.want {
			t.Fatalf("canUseDictAsHist(%+v) = %v, want %v", tt, got, tt.want)
		}
	}

	makeSync := func(dict, lits, out []byte, win, nSeqs, off int, ll, ml uint8) sequenceDecs {
		var br bitReader
		_ = br.init([]byte{0x01})
		rle := func(tbl tableIndex, code uint8) sequenceDec {
			var f fseDecoder
			sym, _ := decSymbolValue(code, symbolTableX[tbl])
			f.setRLE(sym)
			d := sequenceDec{fse: &f}
			_ = d.init(&br)
			return d
		}
		return sequenceDecs{
			litLengths: rle(tableLiteralLengths, ll), offsets: rle(tableOffsets, 0), matchLengths: rle(tableMatchLengths, ml),
			prevOffset: [3]int{off, off, off}, dict: dict, literals: lits, out: out, nSeqs: nSeqs, br: &br, windowSize: win,
		}
	}

	dict := bytes.Repeat([]byte("0123456789abcdefXYZ"), 216)[:4096]
	lits := make([]byte, 16, 16+compressedBlockOverAlloc)
	copy(lits, "0123456789abcdef")

	cases := []struct {
		name                       string
		dict                       []byte
		win, outLen, nSeqs, offset int
		llCode, mlCode             uint8
		wantErr                    bool
	}{
		{"dict-only", dict, 1024, 0, 4, 2000, 1, 13, false},
		{"dict-to-out", dict, 1024, 0, 4, 20, 0, 31, false},
		{"dict-exact-start", dict, 1024, 0, 1, 4096, 0, 13, false},
		{"past-dict-start", dict, 1024, 0, 1, 4097, 0, 13, true},
		{"tiny-dict-only", []byte{0x11, 0x22, 0x33}, 1024, 0, 1, 3, 0, 0, false},
		{"tiny-dict-cross", []byte{0x11, 0x22, 0x33}, 1024, 0, 2, 3, 0, 13, false},
		{"nonzero-out-cross", dict, 256 << 10, 128 << 10, 2, (128 << 10) + 10, 0, 31, false},
	}
	defer func() { decodeSyncGoOnly = false }()
	for _, tc := range cases {
		maxBlock := min(tc.win, maxCompressedBlockSize)
		outGo := make([]byte, tc.outLen, tc.outLen+maxBlock)
		copy(outGo, "ABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789")
		sGo := makeSync(tc.dict, lits, outGo, tc.win, tc.nSeqs, tc.offset, tc.llCode, tc.mlCode)
		decodeSyncGoOnly = true
		errGo := sGo.decodeSync(nil)
		decodeSyncGoOnly = false
		if (errGo != nil) != tc.wantErr {
			t.Fatalf("%s: go err = %v, wantErr = %v", tc.name, errGo, tc.wantErr)
		}
		// extra > compressedBlockOverAlloc also exercises !useSafe and outCap clamping.
		for _, extra := range []int{0, compressedBlockOverAlloc + 64} {
			outAsm := append(make([]byte, 0, tc.outLen+maxBlock+extra), outGo[:tc.outLen]...)
			sAsm := makeSync(tc.dict, lits, outAsm, tc.win, tc.nSeqs, tc.offset, tc.llCode, tc.mlCode)
			if got, wantSafe := decodeSyncUsesSafe(&sAsm), !haveUnsafeAsm || extra == 0; got != wantSafe {
				t.Fatalf("%s/extra=%d: useSafe = %v, want %v", tc.name, extra, got, wantSafe)
			}
			supported, errAsm := sAsm.decodeSyncSimple(nil)
			// seqdec_arm.go still declines dicts, matching haveUnsafeAsm.
			if supported != haveUnsafeAsm {
				t.Fatalf("%s/extra=%d: supported = %v, want %v", tc.name, extra, supported, haveUnsafeAsm)
			}
			if supported && ((errAsm != nil) != tc.wantErr || (!tc.wantErr && !bytes.Equal(sAsm.out, sGo.out))) {
				t.Fatalf("%s/extra=%d: asm err=%v len=%d, want err=%v len=%d", tc.name, extra, errAsm, len(sAsm.out), tc.wantErr, len(sGo.out))
			}
		}
	}

	// Non-empty hist or len(out)+maxBlockSize > windowSize must decline.
	sHist := makeSync(dict, lits, make([]byte, 0, 2048), 1024, 1, 20, 0, 13)
	sPast := makeSync(dict, lits, make([]byte, 1, 2048), 1024, 1, 20, 0, 13)
	if ok, _ := sHist.decodeSyncSimple([]byte{1}); ok {
		t.Fatal("decodeSyncSimple accepted non-empty hist with dict")
	}
	if ok, _ := sPast.decodeSyncSimple(nil); ok {
		t.Fatal("decodeSyncSimple accepted past-window out with dict")
	}

	// Oversized dst with corrupt block (40*34 > win=1024) must fail without clobbering past cap limit.
	for _, litSlack := range []int{0, compressedBlockOverAlloc} {
		const win, canary = 1024, 0x5a
		backing := bytes.Repeat([]byte{canary}, 4096)
		s := makeSync(dict, make([]byte, 0, litSlack), backing[:0:len(backing)], win, 40, 20, 0, 31)
		if got, wantSafe := decodeSyncUsesSafe(&s), !haveUnsafeAsm || litSlack == 0; got != wantSafe {
			t.Fatalf("litSlack=%d: useSafe = %v, want %v", litSlack, got, wantSafe)
		}
		supported, err := s.decodeSyncSimple(nil)
		if supported != haveUnsafeAsm {
			t.Fatalf("litSlack=%d: supported = %v, want %v", litSlack, supported, haveUnsafeAsm)
		}
		if supported && (err == nil || bytes.Count(backing[win+litSlack:], []byte{canary}) != len(backing)-(win+litSlack)) {
			t.Fatalf("litSlack=%d: err=%v, canary clobbered past %d", litSlack, err, win+litSlack)
		}
	}
}
