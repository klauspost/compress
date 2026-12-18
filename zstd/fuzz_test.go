package zstd

import (
	"bytes"
	"errors"
	"fmt"
	"io"
	rdebug "runtime/debug"
	"testing"

	"github.com/klauspost/compress/internal/cpuinfo"
	"github.com/klauspost/compress/internal/fuzz"
	"github.com/klauspost/compress/internal/guard"
)

func FuzzDecodeAll(f *testing.F) {
	f.Add(huffWeightsFinalOverread)
	fuzz.AddFromZip(f, "testdata/decode-regression.zip", fuzz.TypeRaw, false)
	fuzz.AddFromZip(f, "testdata/fuzz/decode-corpus-raw.zip", fuzz.TypeRaw, testing.Short())
	fuzz.AddFromZip(f, "testdata/fuzz/decode-corpus-encoded.zip", fuzz.TypeGoFuzz, testing.Short())

	// Also compare the BMI2 and non-BMI2 assembly variants where available.
	const compareBMI2 = true

	// Raw ID-0 dictionaries (applied to frames without a dictionary ID), read-only
	// and against a guard page.
	makeDict := func(n int, mul, add byte) []byte {
		d := make([]byte, n)
		for i := range d {
			d[i] = byte(i)*mul + add
		}
		return d
	}
	fuzzDict := guard.Input(f, makeDict(253, 31, 17))
	smallDict := guard.Input(f, makeDict(7, 13, 5))

	// Seed with valid frames that reference fuzzDict (even-length so they always
	// select fuzzDict below; encoders require dictionaries of at least 8 bytes).
	if enc, err := NewWriter(nil, WithEncoderDictRaw(0, fuzzDict)); err != nil {
		f.Fatal(err)
	} else {
		defer enc.Close()
		payload := make([]byte, 0, len(fuzzDict)*3)
		payload = append(payload, fuzzDict[:64]...)
		payload = append(payload, "gap-literals-1"...)
		payload = append(payload, fuzzDict[100:]...)
		payload = append(payload, "gap-literals-2"...)
		payload = append(payload, fuzzDict...)
		// Single-block frame with known content size.
		seed := enc.EncodeAll(payload, nil)
		for len(seed)&1 == 1 {
			payload = append(payload, 'x')
			seed = enc.EncodeAll(payload, nil)
		}
		f.Add(seed)
		// Multi-block streaming frame with unknown content size.
		var multi bytes.Buffer
		p2 := append([]byte(nil), payload...)
		for {
			multi.Reset()
			enc.Reset(&multi)
			if _, err := enc.Write(p2[:150]); err != nil {
				f.Fatal(err)
			}
			if err := enc.Flush(); err != nil {
				f.Fatal(err)
			}
			if _, err := enc.Write(p2[150:]); err != nil {
				f.Fatal(err)
			}
			if err := enc.Close(); err != nil {
				f.Fatal(err)
			}
			if multi.Len()&1 == 0 {
				f.Add(append([]byte(nil), multi.Bytes()...))
				break
			}
			p2 = append(p2, 'y')
		}
	}

	// The input (read-only) and outputs are against guard pages, mapped once
	// and reused across execs. Outputs compared with each other use separate
	// buffers, filled with different bytes so unwritten bytes cannot match.
	const guardSize = 1 << 20
	gIn := guard.ForTest(f, guardSize)
	gOut := [3]*guard.Buffer{guard.ForTest(f, guardSize), guard.ForTest(f, guardSize), guard.ForTest(f, guardSize)}
	out := func(i, n int) []byte {
		if n > guardSize {
			return make([]byte, n)
		}
		return gOut[i].Filled(n, 0x55*byte(i+1))
	}

	f.Fuzz(func(t *testing.T, b []byte) {
		// Just test if we crash...
		defer func() {
			if r := recover(); r != nil {
				rdebug.PrintStack()
				t.Fatal(r)
			}
		}()
		defer rdebug.SetPanicOnFault(rdebug.SetPanicOnFault(true))
		if len(b) <= guardSize {
			b = gIn.ReadOnlyCopy(b, true)
		}

		decLow, err := NewReader(nil, WithDecoderLowmem(true), WithDecoderConcurrency(2), WithDecoderMaxMemory(20<<20), WithDecoderMaxWindow(1<<20), IgnoreChecksum(true))
		if err != nil {
			t.Fatal(err)
		}
		defer decLow.Close()
		decHi, err := NewReader(nil, WithDecoderLowmem(false), WithDecoderConcurrency(2), WithDecoderMaxMemory(20<<20), WithDecoderMaxWindow(1<<20), IgnoreChecksum(true))
		if err != nil {
			t.Fatal(err)
		}
		defer decHi.Close()
		b1, err1 := decLow.DecodeAll(b, out(0, len(b))[:0])
		b2, err2 := decHi.DecodeAll(b, out(1, len(b))[:0])
		if err1 != err2 {
			if (err1 == nil) != (err2 == nil) {
				t.Errorf("err low: %v, hi: %v", err1, err2)
			}
		}
		if err1 != nil {
			b1, b2 = b1[:0], b2[:0]
		}
		if !bytes.Equal(b1, b2) {
			t.Fatalf("Output mismatch, low: %v, hi: %v", err1, err2)
		}

		decCap, err := NewReader(nil, WithDecoderLowmem(true), WithDecoderConcurrency(1), WithDecoderMaxMemory(20<<20), WithDecoderMaxWindow(1<<20), IgnoreChecksum(true), WithDecodeAllCapLimit(true))
		if err != nil {
			t.Fatal(err)
		}
		defer decCap.Close()
		limit, prefixLen := min(len(b), 1024), len(b)&7
		prefix := bytes.Repeat([]byte{0xa5}, prefixLen)
		dst := out(1, prefixLen+limit)[:prefixLen]
		copy(dst, prefix)
		got, capErr := decCap.DecodeAll(b, dst)
		if len(got) > cap(dst) || cap(got) > cap(dst) {
			t.Fatalf("capacity limit exceeded: len=%d cap=%d limit=%d", len(got), cap(got), cap(dst))
		}
		if capErr == nil && err1 != nil {
			t.Fatalf("capacity-limited decoder accepted input rejected without the limit: %v", err1)
		}
		if err1 == nil {
			if len(b1) > limit {
				if !errors.Is(capErr, ErrDecoderSizeExceeded) {
					t.Fatalf("expected capacity error, got %v", capErr)
				}
			} else if capErr != nil || len(got) < prefixLen || !bytes.Equal(got[:prefixLen], prefix) || !bytes.Equal(got[prefixLen:], b1) {
				t.Fatalf("capacity-limited output differs: %v", capErr)
			}
		}

		decodeSync := func(goOnly bool) ([]byte, error) {
			old := decodeSyncGoOnly
			decodeSyncGoOnly = goOnly
			defer func() { decodeSyncGoOnly = old }()
			dec, err := NewReader(nil, WithDecoderLowmem(true), WithDecoderConcurrency(1), WithDecoderMaxMemory(20<<20), WithDecoderMaxWindow(1<<20), IgnoreChecksum(true))
			if err != nil {
				t.Fatal(err)
			}
			defer dec.Close()
			// Unknown-size frames need a full block of spare capacity to select
			// the assembly sequence decoder rather than its Go fallback.
			i := 1
			if goOnly {
				i = 2
			}
			return dec.DecodeAll(b, out(i, max(len(b), maxCompressedBlockSize))[:0])
		}
		asmOut, asmErr := decodeSync(false)
		goOut, goErr := decodeSync(true)
		if (asmErr == nil) != (goErr == nil) {
			t.Fatalf("sequence decoder acceptance mismatch: asm=%v Go=%v", asmErr, goErr)
		}
		if asmErr == nil && !bytes.Equal(asmOut, goOut) {
			t.Fatal("assembly vs Go sequence decoder output mismatch")
		}

		// Route the corpus through both dictionary assembly fast paths:
		// decodeSyncSimple (via DecodeAll) and executeSimple (via concurrent stream).
		dict := fuzzDict
		if len(b)&1 == 1 {
			dict = smallDict
		}
		const maxMem = 20 << 20
		decDict, err := NewReader(nil, WithDecoderLowmem(true), WithDecoderConcurrency(1), WithDecoderMaxMemory(maxMem), WithDecoderMaxWindow(1<<20), IgnoreChecksum(true), WithDecoderDictRaw(0, dict))
		if err != nil {
			t.Fatal(err)
		}
		defer decDict.Close()
		blockCap := max(len(b), maxCompressedBlockSize)
		oldGoOnly := decodeSyncGoOnly
		defer func() { decodeSyncGoOnly = oldGoOnly }()
		decodeSyncGoOnly = false
		dictAsmOut, dictAsmErr := decDict.DecodeAll(b, out(1, blockCap)[:0])
		decodeSyncGoOnly = true
		dictGoOut, dictGoErr := decDict.DecodeAll(b, out(2, blockCap)[:0])
		decodeSyncGoOnly = oldGoOnly
		if (dictAsmErr == nil) != (dictGoErr == nil) {
			t.Fatalf("dict sequence decoder acceptance mismatch: asm=%v Go=%v", dictAsmErr, dictGoErr)
		}
		if dictAsmErr == nil && !bytes.Equal(dictAsmOut, dictGoOut) {
			t.Fatal("dict assembly vs Go sequence decoder output mismatch")
		}

		decStream, err := NewReader(bytes.NewReader(b), WithDecoderLowmem(true), WithDecoderConcurrency(2), WithDecoderMaxMemory(maxMem), WithDecoderMaxWindow(1<<20), IgnoreChecksum(true), WithDecoderDictRaw(0, dict))
		if err != nil {
			t.Fatal(err)
		}
		defer decStream.Close()
		streamOut, streamErr := io.ReadAll(io.LimitReader(decStream, maxMem+1))
		if len(streamOut) <= maxMem {
			if (streamErr == nil) != (dictGoErr == nil) {
				t.Fatalf("dict stream acceptance mismatch: stream=%v Go=%v", streamErr, dictGoErr)
			}
			if streamErr == nil && !bytes.Equal(streamOut, dictGoOut) {
				t.Fatal("dict stream vs Go sequence decoder output mismatch")
			}
		} else if dictGoErr == nil {
			t.Fatal("dict stream exceeded maxMem while DecodeAll succeeded")
		}

		if compareBMI2 && cpuinfo.HasBMI2() {
			// Restore BMI2 on every exit path.
			defer cpuinfo.DisableBMI2()()
			decRef, errRef := NewReader(nil, WithDecoderLowmem(true), WithDecoderConcurrency(1), WithDecoderMaxMemory(20<<20), WithDecoderMaxWindow(1<<20), IgnoreChecksum(true))
			if errRef != nil {
				t.Fatal(errRef)
			}
			defer decRef.Close()
			bRef, errRef := decRef.DecodeAll(b, out(1, len(b))[:0])
			if (err1 == nil) != (errRef == nil) {
				t.Errorf("err BMI2: %v, non-BMI2: %v", err1, errRef)
			}
			if err1 == nil && !bytes.Equal(b1, bRef) {
				t.Fatalf("BMI2 vs non-BMI2 output mismatch")
			}
		}
	})
}

func FuzzDecAllNoBMI2(f *testing.F) {
	if !cpuinfo.HasBMI2() {
		f.Skip("No BMI, so already tested")
		return
	}
	defer cpuinfo.DisableBMI2()()
	FuzzDecodeAll(f)
}

func FuzzDecoder(f *testing.F) {
	f.Add(huffWeightsFinalOverread)
	fuzz.AddFromZip(f, "testdata/fuzz/decode-corpus-raw.zip", fuzz.TypeRaw, testing.Short())
	fuzz.AddFromZip(f, "testdata/fuzz/decode-corpus-encoded.zip", fuzz.TypeGoFuzz, testing.Short())
	//fuzz.AddFromZip(f, "testdata/fuzz/decode-oss.zip", fuzz.TypeOSSFuzz, false)

	brLow := newBytesReader(nil)
	brHi := newBytesReader(nil)
	brFrames := newBytesReader(nil)
	brCRC := newBytesReader(nil)
	f.Fuzz(func(t *testing.T, b []byte) {
		// Just test if we crash...
		defer func() {
			if r := recover(); r != nil {
				rdebug.PrintStack()
				t.Fatal(r)
			}
		}()
		brLow.Reset(b)
		brHi.Reset(b)
		brFrames.Reset(b)
		brCRC.Reset(b)
		decLow, err := NewReader(brLow, WithDecoderLowmem(true), WithDecoderConcurrency(2), WithDecoderMaxMemory(20<<20), WithDecoderMaxWindow(1<<20), IgnoreChecksum(true), WithDecodeBuffersBelow(8<<10))
		if err != nil {
			t.Fatal(err)
		}
		defer decLow.Close()

		// Test with high memory, but sync decoding
		decHi, err := NewReader(brHi, WithDecoderLowmem(false), WithDecoderConcurrency(1), WithDecoderMaxMemory(20<<20), WithDecoderMaxWindow(1<<20), IgnoreChecksum(true), WithDecodeBuffersBelow(8<<10))
		if err != nil {
			t.Fatal(err)
		}
		defer decHi.Close()

		// Concurrent frames, with a small limit to also hand off to the stream
		// decoder, checking checksums against a sync decoder that does too.
		// Hide Bytes so small inputs are not decoded with DecodeAll.
		decFrames, err := NewReader(struct{ io.Reader }{brFrames}, WithDecoderConcurrency(2), WithDecodeFramesConcurrently(256<<10), WithDecoderMaxMemory(20<<20), WithDecoderMaxWindow(1<<20), WithDecodeBuffersBelow(8<<10))
		if err != nil {
			t.Fatal(err)
		}
		defer decFrames.Close()
		decCRC, err := NewReader(brCRC, WithDecoderConcurrency(1), WithDecoderMaxMemory(20<<20), WithDecoderMaxWindow(1<<20), WithDecodeBuffersBelow(8<<10))
		if err != nil {
			t.Fatal(err)
		}
		defer decCRC.Close()

		if debugDecoder {
			fmt.Println("LOW CONCURRENT")
		}
		b1, err1 := io.ReadAll(decLow)

		if debugDecoder {
			fmt.Println("HI NOT CONCURRENT")
		}
		b2, err2 := io.ReadAll(decHi)
		b3, err3 := io.ReadAll(decFrames)
		b4, err4 := io.ReadAll(decCRC)
		if (err3 == nil) != (err4 == nil) {
			t.Errorf("err frames concurrent: %v, sync with checksums: %v", err3, err4)
		}
		// On error, the stream decoder may return more of a frame than the sync one.
		if err4 == nil && !bytes.Equal(b4, b3) || !bytes.HasPrefix(b4, b3) && !bytes.HasPrefix(b3, b4) {
			t.Fatalf("Output mismatch, frames concurrent: %v, sync with checksums: %v", err3, err4)
		}

		if err1 != err2 {
			if (err1 == nil) != (err2 == nil) {
				t.Errorf("err low concurrent: %v, hi: %v", err1, err2)
			}
		}
		if err1 != nil {
			b1, b2 = b1[:0], b2[:0]
		}
		if !bytes.Equal(b1, b2) {
			t.Fatalf("Output mismatch, low concurrent: %v, hi: %v", err1, err2)
		}
	})
}

func FuzzNoBMI2Dec(f *testing.F) {
	if !cpuinfo.HasBMI2() {
		f.Skip("No BMI, so already tested")
		return
	}
	defer cpuinfo.DisableBMI2()()
	FuzzDecoder(f)
}

func FuzzEncoding(f *testing.F) {
	// Fuzzing tweaks:
	const (
		// Test a subset of encoders.
		startFuzz = SpeedFastest
		endFuzz   = SpeedUltraCompression

		// Also tests with dictionaries...
		testDicts = true
	)
	// Inputs ending in flushMarker have it removed, and are written to the
	// dictionary encoders in flushed pieces, so frames have several blocks.
	flushMarker := []byte{1, 2, 3, 4}
	addWithMarker := func(filename string, typ fuzz.InputType) {
		i := 0
		fuzz.ReturnFromZip(f, filename, typ, func(b []byte) {
			defer func() { i++ }()
			if testing.Short() && i%10 != 0 {
				return
			}
			f.Add(b)
			if testDicts {
				f.Add(append(b, flushMarker...))
			}
		})
	}
	addWithMarker("testdata/fuzz/encode-corpus-raw.zip", fuzz.TypeRaw)
	fuzz.AddFromZip(f, "testdata/comp-crashers.zip", fuzz.TypeRaw, false)
	addWithMarker("testdata/fuzz/encode-corpus-encoded.zip", fuzz.TypeGoFuzz)

	var dec *Decoder
	var encs [endFuzz + 1]*Encoder
	var encsD [endFuzz + 1]*Encoder
	var encNoBMI2 *Encoder

	var dicts [][]byte
	if testDicts {
		zr := testCreateZipReader("testdata/dict-tests-small.zip", f)
		dicts = readDicts(f, zr)
	}

	if testing.Short() && *fuzzEndF > int(SpeedBetterCompression) {
		*fuzzEndF = int(SpeedBetterCompression)
	}

	initEnc := func() func() {
		var err error
		dec, err = NewReader(nil, WithDecoderConcurrency(2), WithDecoderDicts(dicts...), WithDecoderMaxWindow(64<<10), WithDecoderMaxMemory(uint64(*fuzzMaxF)))
		if err != nil {
			panic(err)
		}
		for level := startFuzz; level <= endFuzz; level++ {
			encs[level], err = NewWriter(nil, WithEncoderCRC(true), WithEncoderLevel(level), WithEncoderConcurrency(2), WithWindowSize(64<<10), WithZeroFrames(true), WithLowerEncoderMem(true))
			if testDicts {
				encsD[level], err = NewWriter(nil, WithEncoderCRC(true), WithEncoderLevel(level), WithEncoderConcurrency(2), WithWindowSize(64<<10), WithZeroFrames(true), WithEncoderDict(dicts[int(level)%len(dicts)]), WithLowerEncoderMem(true), WithLowerEncoderMem(true))
			}
		}
		encNoBMI2, err = NewWriter(nil, WithEncoderCRC(true), WithEncoderLevel(SpeedDefault), WithEncoderConcurrency(1), WithWindowSize(64<<10), WithZeroFrames(true), WithLowerEncoderMem(true))
		if err != nil {
			panic(err)
		}
		return func() {
			dec.Close()
			encNoBMI2.Close()
			for _, enc := range encs {
				if enc != nil {
					enc.Close()
				}
			}
			if testDicts {
				for _, enc := range encsD {
					if enc != nil {
						enc.Close()
					}
				}
			}
		}
	}

	f.Cleanup(initEnc())

	var dst bytes.Buffer
	var noBMI2Buf []byte

	f.Fuzz(func(t *testing.T, data []byte) {
		// Just test if we crash...
		defer func() {
			if r := recover(); r != nil {
				stack := rdebug.Stack()
				t.Fatalf("%v:\n%v", r, string(stack))
			}
		}()
		if len(data) > *fuzzMaxF {
			return
		}
		flushed := testDicts && bytes.HasSuffix(data, flushMarker)
		if flushed {
			data = data[:len(data)-len(flushMarker)]
		}
		var bufSize = len(data)
		if bufSize > 2 {
			// Make deterministic size
			bufSize = int(data[0]) | int(data[1])<<8
			if bufSize >= len(data) {
				bufSize = len(data) / 2
			}
		}

		// Best and ultra split blocks, and cut them into parts of every sequences.
		every := 0
		if len(data) > 2 && data[2]&64 == 0 {
			every = int(data[2] & 63)
		}

		for level := *fuzzStartF; level <= *fuzzEndF; level++ {
			if EncoderLevel(level) == SpeedUltraCompression && len(data) > 64<<10 {
				continue
			}
			split := EncoderLevel(level) >= SpeedBestCompression
			enc := encs[level]
			dst.Reset()
			enc.Reset(&dst)
			if split {
				setSplitSpy(enc, every)
			}
			n, err := enc.Write(data)
			if err != nil {
				t.Fatal(err)
			}
			if n != len(data) {
				t.Fatal(fmt.Sprintln("Level", level, "Short write, got:", n, "want:", len(data)))
			}

			encoded := enc.EncodeAll(data, make([]byte, 0, bufSize))
			if len(encoded) > enc.MaxEncodedSize(len(data)) {
				t.Errorf("max encoded size for %v: got: %d, want max: %d", len(data), len(encoded), enc.MaxEncodedSize(len(data)))
			}

			got, err := dec.DecodeAll(encoded, make([]byte, 0, bufSize))
			if err != nil {
				t.Fatal(fmt.Sprintln("Level", level, "DecodeAll error:", err, "\norg:", len(data), "\nencoded", len(encoded)))
			}
			if !bytes.Equal(got, data) {
				t.Fatal(fmt.Sprintln("Level", level, "DecodeAll output mismatch\n", len(got), "org: \n", len(data), "(want)", "\nencoded:", len(encoded)))
			}

			err = enc.Close()
			if err != nil {
				t.Fatal(fmt.Sprintln("Level", level, "Close (buffer) error:", err))
			}
			encoded2 := dst.Bytes()
			if len(encoded2) > enc.MaxEncodedSize(len(data)) {
				t.Errorf("max encoded size for %v: got: %d, want max: %d", len(data), len(encoded2), enc.MaxEncodedSize(len(data)))
			}
			if !bytes.Equal(encoded, encoded2) {
				got, err = dec.DecodeAll(encoded2, got[:0])
				if err != nil {
					t.Fatal(fmt.Sprintln("Level", level, "DecodeAll (buffer) error:", err, "\norg:", len(data), "\nencoded", len(encoded2)))
				}
				if !bytes.Equal(got, data) {
					t.Fatal(fmt.Sprintln("Level", level, "DecodeAll (buffer) output mismatch\n", len(got), "org: \n", len(data), "(want)", "\nencoded:", len(encoded2)))
				}
			}
			if EncoderLevel(level) == SpeedDefault && cpuinfo.HasBMI2() {
				func() {
					defer cpuinfo.DisableBMI2()()
					noBMI2Buf = encNoBMI2.EncodeAll(data, noBMI2Buf[:0])
				}()
				if !bytes.Equal(encoded, noBMI2Buf) {
					t.Fatalf("Level %d BMI2 vs non-BMI2 output mismatch", level)
				}
			}
			if !testDicts {
				continue
			}
			enc = encsD[level]
			dst.Reset()
			enc.Reset(&dst)
			if split {
				setSplitSpy(enc, every)
			}
			if flushed {
				// At most 256 pieces, so large inputs don't flush every byte.
				for todo, piece := data, max(1+bufSize%2048, (len(data)+255)/256); len(todo) > 0; todo = todo[n:] {
					n, err = enc.Write(todo[:min(piece, len(todo))])
					if err != nil {
						t.Fatal(err)
					}
					if n != min(piece, len(todo)) {
						t.Fatal(fmt.Sprintln("Dict Level", level, "Short write, got:", n, "want:", min(piece, len(todo))))
					}
					if err := enc.Flush(); err != nil {
						t.Fatal(err)
					}
				}
			} else {
				n, err = enc.Write(data)
				if err != nil {
					t.Fatal(err)
				}
				if n != len(data) {
					t.Fatal(fmt.Sprintln("Dict Level", level, "Short write, got:", n, "want:", len(data)))
				}
			}

			encoded = enc.EncodeAll(data, encoded[:0])
			if len(encoded) > enc.MaxEncodedSize(len(data)) {
				t.Errorf("max encoded size for %v: got: %d, want max: %d", len(data), len(encoded), enc.MaxEncodedSize(len(data)))
			}
			got, err = dec.DecodeAll(encoded, got[:0])
			if err != nil {
				t.Fatal(fmt.Sprintln("Dict Level", level, "DecodeAll error:", err, "\norg:", len(data), "\nencoded", len(encoded)))
			}
			if !bytes.Equal(got, data) {
				t.Fatal(fmt.Sprintln("Dict Level", level, "DecodeAll output mismatch\n", len(got), "org: \n", len(data), "(want)", "\nencoded:", len(encoded)))
			}

			err = enc.Close()
			if err != nil {
				t.Fatal(fmt.Sprintln("Dict Level", level, "Close (buffer) error:", err))
			}
			encoded2 = dst.Bytes()
			// MaxEncodedSize does not count the blocks that flushes add.
			if !flushed && len(encoded2) > enc.MaxEncodedSize(len(data)) {
				t.Errorf("max encoded size for %v: got: %d, want max: %d", len(data), len(encoded2), enc.MaxEncodedSize(len(data)))
			}
			if !bytes.Equal(encoded, encoded2) {
				got, err = dec.DecodeAll(encoded2, got[:0])
				if err != nil {
					t.Fatal(fmt.Sprintln("Dict Level", level, "DecodeAll (buffer) error:", err, "\norg:", len(data), "\nencoded", len(encoded2)))
				}
				if !bytes.Equal(got, data) {
					t.Fatal(fmt.Sprintln("Dict Level", level, "DecodeAll (buffer) output mismatch\n", len(got), "org: \n", len(data), "(want)", "\nencoded:", len(encoded2)))
				}
			}
		}
	})
}
