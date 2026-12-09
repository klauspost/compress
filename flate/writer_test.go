// Copyright 2012 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package flate

import (
	"archive/zip"
	"bytes"
	"compress/flate"
	"errors"
	"fmt"
	"io"
	"math"
	"math/rand"
	"os"
	"runtime"
	"strconv"
	"strings"
	"testing"

	"github.com/klauspost/compress/internal/silesiatest"
)

func TestWriterMemUsage(t *testing.T) {
	testMem := func(t *testing.T, fn func()) {
		var before, after runtime.MemStats
		runtime.GC()
		runtime.ReadMemStats(&before)
		fn()
		runtime.GC()
		runtime.ReadMemStats(&after)
		t.Logf("%s: Memory Used: %dKB, %d allocs", t.Name(), (after.HeapInuse-before.HeapInuse)/1024, after.HeapObjects-before.HeapObjects)
	}
	data := make([]byte, 100000)
	t.Run("stateless", func(t *testing.T) {
		testMem(t, func() {
			StatelessDeflate(io.Discard, data, false, nil)
		})
	})
	for level := HuffmanOnly; level <= UltraCompression; level++ {
		t.Run(fmt.Sprint("level-", level), func(t *testing.T) {
			var zr *Writer
			var err error
			testMem(t, func() {
				zr, err = NewWriter(io.Discard, level)
				if err != nil {
					t.Fatal(err)
				}
				zr.Write(data)
			})
			zr.Close()
		})
	}
	for level := HuffmanOnly; level <= BestCompression; level++ {
		t.Run(fmt.Sprint("stdlib-", level), func(t *testing.T) {
			var zr *flate.Writer
			var err error
			testMem(t, func() {
				zr, err = flate.NewWriter(io.Discard, level)
				if err != nil {
					t.Fatal(err)
				}
				zr.Write(data)
			})
			zr.Close()
		})
	}
}

func TestWriterRegression(t *testing.T) {
	data, err := os.ReadFile("testdata/regression.zip")
	if err != nil {
		t.Fatal(err)
	}
	for level := HuffmanOnly; level <= UltraCompression; level++ {
		t.Run(fmt.Sprint("level_", level), func(t *testing.T) {
			zr, err := zip.NewReader(bytes.NewReader(data), int64(len(data)))
			if err != nil {
				t.Fatal(err)
			}

			for _, tt := range zr.File {
				if !strings.HasSuffix(t.Name(), "") {
					continue
				}

				t.Run(tt.Name, func(t *testing.T) {
					if testing.Short() && tt.FileInfo().Size() > 10000 {
						t.SkipNow()
					}
					r, err := tt.Open()
					if err != nil {
						t.Error(err)
						return
					}
					in, err := io.ReadAll(r)
					if err != nil {
						t.Error(err)
					}
					msg := "level " + strconv.Itoa(level) + ":"
					buf := new(bytes.Buffer)
					fw, err := NewWriter(buf, level)
					if err != nil {
						t.Fatal(msg + err.Error())
					}
					n, err := fw.Write(in)
					if n != len(in) {
						t.Fatal(msg + "short write")
					}
					if err != nil {
						t.Fatal(msg + err.Error())
					}
					err = fw.Close()
					if err != nil {
						t.Fatal(msg + err.Error())
					}
					fr1 := NewReader(buf)
					data2, err := io.ReadAll(fr1)
					if err != nil {
						t.Fatal(msg + err.Error())
					}
					if !bytes.Equal(in, data2) {
						t.Fatal(msg + "not equal")
					}
					// Do it again...
					msg = "level " + strconv.Itoa(level) + " (reset):"
					buf.Reset()
					fw.Reset(buf)
					n, err = fw.Write(in)
					if n != len(in) {
						t.Fatal(msg + "short write")
					}
					if err != nil {
						t.Fatal(msg + err.Error())
					}
					err = fw.Close()
					if err != nil {
						t.Fatal(msg + err.Error())
					}
					fr1 = NewReader(buf)
					data2, err = io.ReadAll(fr1)
					if err != nil {
						t.Fatal(msg + err.Error())
					}
					if !bytes.Equal(in, data2) {
						t.Fatal(msg + "not equal")
					}
				})
			}
		})
	}
}

func benchmarkEncoder(b *testing.B, testfile, level, n int) {
	b.SetBytes(int64(n))
	buf0, err := os.ReadFile(testfiles[testfile])
	if err != nil {
		b.Fatal(err)
	}
	if len(buf0) == 0 {
		b.Fatalf("test file %q has no data", testfiles[testfile])
	}
	buf1 := make([]byte, n)
	for i := 0; i < n; i += len(buf0) {
		if len(buf0) > n-i {
			buf0 = buf0[:n-i]
		}
		copy(buf1[i:], buf0)
	}
	buf0 = nil
	runtime.GC()
	w, err := NewWriter(io.Discard, level)
	if err != nil {
		b.Fatal(err)
	}
	b.ResetTimer()
	b.ReportAllocs()
	for i := 0; i < b.N; i++ {
		w.Reset(io.Discard)
		_, err = w.Write(buf1)
		if err != nil {
			b.Fatal(err)
		}
		err = w.Close()
		if err != nil {
			b.Fatal(err)
		}
	}
}

func BenchmarkEncodeDigitsConstant1e4(b *testing.B) { benchmarkEncoder(b, digits, constant, 1e4) }
func BenchmarkEncodeDigitsConstant1e5(b *testing.B) { benchmarkEncoder(b, digits, constant, 1e5) }
func BenchmarkEncodeDigitsConstant1e6(b *testing.B) { benchmarkEncoder(b, digits, constant, 1e6) }
func BenchmarkEncodeDigitsSpeed1e4(b *testing.B)    { benchmarkEncoder(b, digits, speed, 1e4) }
func BenchmarkEncodeDigitsSpeed1e5(b *testing.B)    { benchmarkEncoder(b, digits, speed, 1e5) }
func BenchmarkEncodeDigitsSpeed1e6(b *testing.B)    { benchmarkEncoder(b, digits, speed, 1e6) }
func BenchmarkEncodeDigitsDefault1e4(b *testing.B)  { benchmarkEncoder(b, digits, default_, 1e4) }
func BenchmarkEncodeDigitsDefault1e5(b *testing.B)  { benchmarkEncoder(b, digits, default_, 1e5) }
func BenchmarkEncodeDigitsDefault1e6(b *testing.B)  { benchmarkEncoder(b, digits, default_, 1e6) }
func BenchmarkEncodeDigitsCompress1e4(b *testing.B) { benchmarkEncoder(b, digits, compress, 1e4) }
func BenchmarkEncodeDigitsCompress1e5(b *testing.B) { benchmarkEncoder(b, digits, compress, 1e5) }
func BenchmarkEncodeDigitsCompress1e6(b *testing.B) { benchmarkEncoder(b, digits, compress, 1e6) }
func BenchmarkEncodeDigitsSL1e4(b *testing.B)       { benchmarkStatelessEncoder(b, digits, 1e4) }
func BenchmarkEncodeDigitsSL1e5(b *testing.B)       { benchmarkStatelessEncoder(b, digits, 1e5) }
func BenchmarkEncodeDigitsSL1e6(b *testing.B)       { benchmarkStatelessEncoder(b, digits, 1e6) }
func BenchmarkEncodeTwainConstant1e4(b *testing.B)  { benchmarkEncoder(b, twain, constant, 1e4) }
func BenchmarkEncodeTwainConstant1e5(b *testing.B)  { benchmarkEncoder(b, twain, constant, 1e5) }
func BenchmarkEncodeTwainConstant1e6(b *testing.B)  { benchmarkEncoder(b, twain, constant, 1e6) }
func BenchmarkEncodeTwainSpeed1e4(b *testing.B)     { benchmarkEncoder(b, twain, speed, 1e4) }
func BenchmarkEncodeTwainSpeed1e5(b *testing.B)     { benchmarkEncoder(b, twain, speed, 1e5) }
func BenchmarkEncodeTwainSpeed1e6(b *testing.B)     { benchmarkEncoder(b, twain, speed, 1e6) }
func BenchmarkEncodeTwainDefault1e4(b *testing.B)   { benchmarkEncoder(b, twain, default_, 1e4) }
func BenchmarkEncodeTwainDefault1e5(b *testing.B)   { benchmarkEncoder(b, twain, default_, 1e5) }
func BenchmarkEncodeTwainDefault1e6(b *testing.B)   { benchmarkEncoder(b, twain, default_, 1e6) }
func BenchmarkEncodeTwainCompress1e4(b *testing.B)  { benchmarkEncoder(b, twain, compress, 1e4) }
func BenchmarkEncodeTwainCompress1e5(b *testing.B)  { benchmarkEncoder(b, twain, compress, 1e5) }
func BenchmarkEncodeTwainCompress1e6(b *testing.B)  { benchmarkEncoder(b, twain, compress, 1e6) }
func BenchmarkEncodeTwainSL1e4(b *testing.B)        { benchmarkStatelessEncoder(b, twain, 1e4) }
func BenchmarkEncodeTwainSL1e5(b *testing.B)        { benchmarkStatelessEncoder(b, twain, 1e5) }
func BenchmarkEncodeTwainSL1e6(b *testing.B)        { benchmarkStatelessEncoder(b, twain, 1e6) }

func BenchmarkEncodeTwain1024Win1e4(b *testing.B) { benchmarkEncoder(b, twain, oneK, 1e4) }
func BenchmarkEncodeTwain1024Win1e5(b *testing.B) { benchmarkEncoder(b, twain, oneK, 1e5) }
func BenchmarkEncodeTwain1024Win1e6(b *testing.B) { benchmarkEncoder(b, twain, oneK, 1e6) }

func benchmarkStatelessEncoder(b *testing.B, testfile, n int) {
	b.SetBytes(int64(n))
	buf0, err := os.ReadFile(testfiles[testfile])
	if err != nil {
		b.Fatal(err)
	}
	if len(buf0) == 0 {
		b.Fatalf("test file %q has no data", testfiles[testfile])
	}
	buf1 := make([]byte, n)
	for i := 0; i < n; i += len(buf0) {
		if len(buf0) > n-i {
			buf0 = buf0[:n-i]
		}
		copy(buf1[i:], buf0)
	}
	buf0 = nil
	runtime.GC()
	b.ResetTimer()
	b.ReportAllocs()
	for i := 0; i < b.N; i++ {
		w := NewStatelessWriter(io.Discard)
		_, err = w.Write(buf1)
		if err != nil {
			b.Fatal(err)
		}
		err = w.Close()
		if err != nil {
			b.Fatal(err)
		}
	}
}

// A writer that fails after N writes, or reports a short write when Short is set.
type errorWriter struct {
	N     int
	Short bool
}

func (e *errorWriter) Write(b []byte) (int, error) {
	if e.Short {
		if len(b) == 0 {
			return 0, nil
		}
		return len(b) - 1, nil
	}
	if e.N <= 0 {
		return 0, io.ErrClosedPipe
	}
	e.N--
	return len(b), nil
}

// Test if errors from the underlying writer is passed upwards.
func TestWriteError(t *testing.T) {
	buf := new(bytes.Buffer)
	n := 65536
	if !testing.Short() {
		n *= 4
	}
	for i := 0; i < n; i++ {
		fmt.Fprintf(buf, "asdasfasf%d%dfghfgujyut%dyutyu\n", i, i, i)
	}
	in := buf.Bytes()
	// We create our own buffer to control number of writes.
	copyBuf := make([]byte, 128)
	for _, short := range []bool{false, true} {
		for l := HuffmanOnly; l <= UltraCompression; l++ {
			for fail := 1; fail <= 256; fail *= 2 {
				// Fail after 'fail' writes, or report a short write on every write.
				ew := &errorWriter{N: fail, Short: short}
				w, err := NewWriter(ew, l)
				if err != nil {
					t.Fatalf("NewWriter: level %d: %v", l, err)
				}
				_, err = io.CopyBuffer(struct{ io.Writer }{w}, struct{ io.Reader }{bytes.NewBuffer(in)}, copyBuf)
				if err == nil {
					t.Fatalf("Level %d short %v: Expected an error, writer was %#v", l, short, ew)
				}
				if short && !errors.Is(err, io.ErrShortWrite) {
					t.Fatalf("Level %d: got %v, want io.ErrShortWrite", l, err)
				}
				n2, err := w.Write([]byte{1, 2, 2, 3, 4, 5})
				if n2 != 0 {
					t.Fatal("Level", l, "Expected 0 length write, got", n2)
				}
				if err == nil {
					t.Fatal("Level", l, "Expected an error")
				}
				err = w.Flush()
				if err == nil {
					t.Fatal("Level", l, "Expected an error on flush")
				}
				err = w.Close()
				if err == nil {
					t.Fatal("Level", l, "Expected an error on close")
				}
				if short && !errors.Is(err, io.ErrShortWrite) {
					t.Fatalf("Level %d: Close got %v, want io.ErrShortWrite", l, err)
				}

				w.Reset(io.Discard)
				n2, err = w.Write([]byte{1, 2, 3, 4, 5, 6})
				if err != nil {
					t.Fatal("Level", l, "Got unexpected error after reset:", err)
				}
				if n2 == 0 {
					t.Fatal("Level", l, "Got 0 length write, expected > 0")
				}
				if testing.Short() {
					break
				}
			}
		}
	}
}

func TestCloseError(t *testing.T) {
	writers := []struct {
		name string
		open func(io.Writer) (*Writer, error)
	}{
		{"huffman-only", func(w io.Writer) (*Writer, error) { return NewWriter(w, HuffmanOnly) }},
		{"no-compression", func(w io.Writer) (*Writer, error) { return NewWriter(w, NoCompression) }},
		{"best-speed", func(w io.Writer) (*Writer, error) { return NewWriter(w, BestSpeed) }},
		{"default", func(w io.Writer) (*Writer, error) { return NewWriter(w, DefaultCompression) }},
		{"best-compression", func(w io.Writer) (*Writer, error) { return NewWriter(w, BestCompression) }},
		{"ultra", func(w io.Writer) (*Writer, error) { return NewWriter(w, UltraCompression) }},
		{"window-1024", func(w io.Writer) (*Writer, error) { return NewWriterWindow(w, 1024) }},
	}

	payload := []byte("hello world")
	for _, tc := range writers {
		for _, failCase := range []struct {
			name  string
			input []byte
		}{
			{"empty", nil},
			{"small", payload},
		} {
			t.Run(tc.name+"/"+failCase.name, func(t *testing.T) {
				w, err := tc.open(&errorWriter{N: 0})
				if err != nil {
					t.Fatalf("open: %v", err)
				}
				if len(failCase.input) > 0 {
					if _, err := w.Write(failCase.input); err != nil {
						t.Fatalf("Write: unexpected error %v", err)
					}
				}
				if err := w.Close(); err != io.ErrClosedPipe {
					t.Fatalf("Close: got %v, want %v", err, io.ErrClosedPipe)
				}
				if n, err := w.Write([]byte("more")); n != 0 || err != io.ErrClosedPipe {
					t.Fatalf("Write after failed Close: got (%d, %v), want (0, %v)", n, err, io.ErrClosedPipe)
				}
				if err := w.Flush(); err != io.ErrClosedPipe {
					t.Fatalf("Flush after failed Close: got %v, want %v", err, io.ErrClosedPipe)
				}
				if err := w.Close(); err != io.ErrClosedPipe {
					t.Fatalf("second Close: got %v, want %v", err, io.ErrClosedPipe)
				}
				if w.d.w.writer != nil {
					t.Fatal("Close did not release underlying writer reference")
				}

				// Reset must clear the error and allow reuse.
				var buf bytes.Buffer
				w.Reset(&buf)
				if _, err := w.Write(payload); err != nil {
					t.Fatalf("Write after Reset: %v", err)
				}
				if err := w.Close(); err != nil {
					t.Fatalf("Close after Reset: %v", err)
				}
				got, err := io.ReadAll(NewReader(&buf))
				if err != nil {
					t.Fatalf("ReadAll after Reset: %v", err)
				}
				if !bytes.Equal(got, payload) {
					t.Fatalf("roundtrip after Reset: got %q, want %q", got, payload)
				}
			})
		}
	}
}

func TestWriteAfterClose(t *testing.T) {
	writers := []struct {
		name string
		open func(io.Writer) (*Writer, error)
	}{
		{"huffman-only", func(w io.Writer) (*Writer, error) { return NewWriter(w, HuffmanOnly) }},
		{"no-compression", func(w io.Writer) (*Writer, error) { return NewWriter(w, NoCompression) }},
		{"best-speed", func(w io.Writer) (*Writer, error) { return NewWriter(w, BestSpeed) }},
		{"default", func(w io.Writer) (*Writer, error) { return NewWriter(w, DefaultCompression) }},
		{"best-compression", func(w io.Writer) (*Writer, error) { return NewWriter(w, BestCompression) }},
		{"ultra", func(w io.Writer) (*Writer, error) { return NewWriter(w, UltraCompression) }},
		{"window-1024", func(w io.Writer) (*Writer, error) { return NewWriterWindow(w, 1024) }},
	}

	const wantClosedErr = "flate: closed writer"
	payload := []byte("hello world")
	for _, tc := range writers {
		t.Run(tc.name, func(t *testing.T) {
			var buf bytes.Buffer
			w, err := tc.open(&buf)
			if err != nil {
				t.Fatalf("open: %v", err)
			}
			if _, err := w.Write(payload); err != nil {
				t.Fatalf("Write: %v", err)
			}
			if err := w.Close(); err != nil {
				t.Fatalf("Close: %v", err)
			}
			if w.d.w.writer != nil {
				t.Fatal("Close did not release underlying writer reference")
			}
			if err := w.Close(); err != nil {
				t.Fatalf("second Close: got %v, want nil", err)
			}
			if n, err := w.Write([]byte("more")); n != 0 || err == nil || err.Error() != wantClosedErr {
				t.Fatalf("Write after Close: got (%d, %v), want (0, %q)", n, err, wantClosedErr)
			}
			if err := w.Flush(); err == nil || err.Error() != wantClosedErr {
				t.Fatalf("Flush after Close: got %v, want %q", err, wantClosedErr)
			}
			if err := w.Close(); err != nil {
				t.Fatalf("Close after Write-after-Close: got %v, want nil", err)
			}

			got, err := io.ReadAll(NewReader(bytes.NewReader(buf.Bytes())))
			if err != nil {
				t.Fatalf("ReadAll: %v", err)
			}
			if !bytes.Equal(got, payload) {
				t.Fatalf("roundtrip: got %q, want %q", got, payload)
			}

			// Reset must clear closed state and allow reuse.
			var buf2 bytes.Buffer
			w.Reset(&buf2)
			reused := []byte("reused payload")
			if _, err := w.Write(reused); err != nil {
				t.Fatalf("Write after Reset: %v", err)
			}
			if err := w.Close(); err != nil {
				t.Fatalf("Close after Reset: %v", err)
			}
			got2, err := io.ReadAll(NewReader(&buf2))
			if err != nil {
				t.Fatalf("ReadAll after Reset: %v", err)
			}
			if !bytes.Equal(got2, reused) {
				t.Fatalf("roundtrip after Reset: got %q, want %q", got2, reused)
			}
		})
	}
}

// Test if errors from the underlying writer is passed upwards.
func TestWriter_Reset(t *testing.T) {
	buf := new(bytes.Buffer)
	n := 65536
	if !testing.Short() {
		n *= 4
	}
	for i := 0; i < n; i++ {
		fmt.Fprintf(buf, "asdasfasf%d%dfghfgujyut%dyutyu\n", i, i, i)
	}
	in := buf.Bytes()
	for l := range 10 {
		if testing.Short() && l > 1 {
			continue
		}
		t.Run(fmt.Sprintf("level-%d", l), func(t *testing.T) {
			t.Parallel()
			offset := 1
			if testing.Short() {
				offset = 256
			}
			for ; offset <= 256; offset *= 2 {
				// Fail after 'fail' writes
				w, err := NewWriter(io.Discard, l)
				if err != nil {
					t.Fatalf("NewWriter: level %d: %v", l, err)
				}
				if w.d.fast == nil {
					t.Skip("Not Fast...")
					return
				}
				for i := 0; i < (bufferReset-len(in)-offset-maxMatchOffset)/maxMatchOffset; i++ {
					// skip ahead to where we are close to wrap around...
					w.d.fast.Reset()
				}
				w.d.fast.Reset()
				_, err = w.Write(in)
				if err != nil {
					t.Fatal(err)
				}
				for range 50 {
					// skip ahead again... This should wrap around...
					w.d.fast.Reset()
				}
				w.d.fast.Reset()

				_, err = w.Write(in)
				if err != nil {
					t.Fatal(err)
				}
				for range (math.MaxUint32 - bufferReset) / maxMatchOffset {
					// skip ahead to where we are close to wrap around...
					w.d.fast.Reset()
				}

				_, err = w.Write(in)
				if err != nil {
					t.Fatal(err)
				}
				err = w.Close()
				if err != nil {
					t.Fatal(err)
				}
			}
		})
	}
}

func TestDeterministicL1(t *testing.T)  { testDeterministic(1, t) }
func TestDeterministicL2(t *testing.T)  { testDeterministic(2, t) }
func TestDeterministicL3(t *testing.T)  { testDeterministic(3, t) }
func TestDeterministicL4(t *testing.T)  { testDeterministic(4, t) }
func TestDeterministicL5(t *testing.T)  { testDeterministic(5, t) }
func TestDeterministicL6(t *testing.T)  { testDeterministic(6, t) }
func TestDeterministicL7(t *testing.T)  { testDeterministic(7, t) }
func TestDeterministicL8(t *testing.T)  { testDeterministic(8, t) }
func TestDeterministicL9(t *testing.T)  { testDeterministic(9, t) }
func TestDeterministicL10(t *testing.T) { testDeterministic(10, t) }
func TestDeterministicL0(t *testing.T)  { testDeterministic(0, t) }
func TestDeterministicLM2(t *testing.T) { testDeterministic(-2, t) }

func testDeterministic(i int, t *testing.T) {
	// Test so much we cross a good number of block boundaries.
	var length = maxStoreBlockSize*30 + 500
	if testing.Short() {
		length /= 10
	}

	// Create a random, but compressible stream.
	rng := rand.New(rand.NewSource(1))
	t1 := make([]byte, length)
	for i := range t1 {
		t1[i] = byte(rng.Int63() & 7)
	}

	// Do our first encode.
	var b1 bytes.Buffer
	br := bytes.NewBuffer(t1)
	w, err := NewWriter(&b1, i)
	if err != nil {
		t.Fatal(err)
	}
	// Use a very small prime sized buffer.
	cbuf := make([]byte, 787)
	_, err = io.CopyBuffer(struct{ io.Writer }{w}, struct{ io.Reader }{br}, cbuf)
	if err != nil {
		t.Fatal(err)
	}
	w.Close()

	// We choose a different buffer size,
	// bigger than a maximum block, and also a prime.
	var b2 bytes.Buffer
	cbuf = make([]byte, 81761)
	br2 := bytes.NewBuffer(t1)
	w2, err := NewWriter(&b2, i)
	if err != nil {
		t.Fatal(err)
	}
	_, err = io.CopyBuffer(struct{ io.Writer }{w2}, struct{ io.Reader }{br2}, cbuf)
	if err != nil {
		t.Fatal(err)
	}
	w2.Close()

	b1b := b1.Bytes()
	b2b := b2.Bytes()

	if !bytes.Equal(b1b, b2b) {
		t.Errorf("level %d did not produce deterministic result, result mismatch, len(a) = %d, len(b) = %d", i, len(b1b), len(b2b))
	}

	// Test using io.WriterTo interface.
	var b3 bytes.Buffer
	br = bytes.NewBuffer(t1)
	w, err = NewWriter(&b3, i)
	if err != nil {
		t.Fatal(err)
	}
	_, err = br.WriteTo(w)
	if err != nil {
		t.Fatal(err)
	}
	w.Close()

	b3b := b3.Bytes()
	if !bytes.Equal(b1b, b3b) {
		t.Errorf("level %d (io.WriterTo) did not produce deterministic result, result mismatch, len(a) = %d, len(b) = %d", i, len(b1b), len(b3b))
	}
}

func BenchmarkCompressAllocations(b *testing.B) {
	payload := []byte(strings.Repeat("Tiny payload", 20))
	for j := -2; j <= UltraCompression; j++ {
		b.Run("level("+strconv.Itoa(j)+")", func(b *testing.B) {
			b.Run("flate", func(b *testing.B) {
				b.ReportAllocs()

				for i := 0; i < b.N; i++ {
					w, err := NewWriter(io.Discard, j)
					if err != nil {
						b.Fatal(err)
					}
					w.Write(payload)
					w.Close()
				}
			})
		})
	}
}

func BenchmarkCompressAllocationsSingle(b *testing.B) {
	payload := []byte(strings.Repeat("Tiny payload", 20))
	const level = 2
	b.Run("flate", func(b *testing.B) {
		b.ReportAllocs()

		for i := 0; i < b.N; i++ {
			w, err := NewWriter(io.Discard, level)
			if err != nil {
				b.Fatal(err)
			}
			w.Write(payload)
			w.Close()
		}
	})
}

// TestNonCompressedBlockDoesntAddDict checks that the dictionary isn't sent when
// sending a non-compressed block. See https://go.dev/issue/80538
func TestNonCompressedBlockDoesntAddDict(t *testing.T) {
	data := make([]byte, 763)
	rand.New(rand.NewSource(42)).Read(data)
	dict := []byte("0123456789abcdefghij")
	for l := HuffmanOnly; l <= UltraCompression; l++ {
		t.Run(fmt.Sprintf("level=%d", l), func(t *testing.T) {
			var b bytes.Buffer
			w, err := NewWriterDict(&b, l, dict)
			if err != nil {
				t.Fatalf("NewWriterDict: %v", err)
			}
			if _, err := w.Write(data); err != nil {
				t.Fatalf("Write: %v", err)
			}
			if err := w.Close(); err != nil {
				t.Fatalf("Close: %v", err)
			}
			got, err := io.ReadAll(NewReaderDict(&b, dict))
			if err != nil {
				t.Fatalf("NewReaderDict: %v", err)
			}
			if !bytes.Equal(got, data) {
				t.Errorf("round trip mismatch: got %d bytes, want %d (dictionary emitted: %v)",
					len(got), len(data), bytes.HasPrefix(got, dict))
			}
			if b.Len() != 0 {
				t.Errorf("compressed stream not fully consumed: %d bytes left", b.Len())
			}
		})
	}
}

// TestSilesiaRoundTrip round-trips the Silesia corpus through Writer and
// Reader at each level, decoding each result with the standard library too,
// and decodes the standard library's encoding.
func TestSilesiaRoundTrip(t *testing.T) {
	in := silesiatest.Tar(t)
	check := func(t *testing.T, r io.Reader, want []byte) {
		t.Helper()
		got, err := io.ReadAll(r)
		if err != nil {
			t.Fatal(err)
		}
		if !bytes.Equal(got, want) {
			t.Fatal("output differs from input")
		}
	}
	for level := HuffmanOnly; level <= UltraCompression; level++ {
		t.Run(fmt.Sprint("level", level), func(t *testing.T) {
			in := in
			if level == UltraCompression {
				// Level 10 is slow; a prefix covers it.
				in = in[:min(len(in), 16<<20)]
			}
			var buf bytes.Buffer
			w, err := NewWriter(&buf, level)
			if err != nil {
				t.Fatal(err)
			}
			if _, err := io.Copy(w, bytes.NewReader(in)); err != nil {
				t.Fatal(err)
			}
			if err := w.Close(); err != nil {
				t.Fatal(err)
			}
			check(t, NewReader(bytes.NewReader(buf.Bytes())), in)
			check(t, flate.NewReader(bytes.NewReader(buf.Bytes())), in)
		})
	}
	t.Run("stdlib-encoded", func(t *testing.T) {
		var buf bytes.Buffer
		w, err := flate.NewWriter(&buf, flate.DefaultCompression)
		if err != nil {
			t.Fatal(err)
		}
		if _, err := w.Write(in); err != nil {
			t.Fatal(err)
		}
		if err := w.Close(); err != nil {
			t.Fatal(err)
		}
		check(t, NewReader(&buf), in)
	})
}

type canGetFastGen interface {
	getFastGen() *fastGen
}

func (f *fastGen) getFastGen() *fastGen { return f }

// TestDeflateFastFlush_Reset tests that blocks too small to be compressed,
// which are only added to the match history, keep encoding correct and
// consistent across a wraparound of the table offset.
// See https://go.dev/issue/81542.
func TestDeflateFastFlush_Reset(t *testing.T) {
	buf := new(bytes.Buffer)
	for i := range 40000 {
		fmt.Fprintf(buf, "asdfasdfasdf%d\n", i)
	}
	in := buf.Bytes()[:420000]

	// Flush blocks too small for the encoder to emit tokens, with an
	// occasional block big enough to be matched against them.
	writeAll := func(t *testing.T, w *Writer) {
		for i, data := 0, in; len(data) > 0; i++ {
			n := 12
			if i%64 == 63 {
				n = 300
			}
			n = min(n, len(data))
			if _, err := w.Write(data[:n]); err != nil {
				t.Fatal(err)
			}
			data = data[n:]
			if err := w.Flush(); err != nil {
				t.Fatal(err)
			}
		}
	}

	for level := 1; level <= 6; level++ {
		t.Run(fmt.Sprintf("level=%d", level), func(t *testing.T) {
			// We do an encode with a clean buffer to compare.
			var want bytes.Buffer
			w, err := NewWriter(&want, level)
			if err != nil {
				t.Fatalf("NewWriter: level %d: %v", level, err)
			}
			writeAll(t, w)
			if err := w.Close(); err != nil {
				t.Fatal(err)
			}
			// Both encodes would agree on a gap in the history, so check that
			// the output decodes.
			dec, err := io.ReadAll(NewReader(bytes.NewReader(want.Bytes())))
			if err != nil || !bytes.Equal(dec, in) {
				t.Fatalf("roundtrip failed: %v", err)
			}

			w, err = NewWriter(io.Discard, level)
			if err != nil {
				t.Fatalf("NewWriter: level %d: %v", level, err)
			}
			// Skip ahead so that appending the blocks below wraps the history
			// buffer past bufferReset.
			for range (bufferReset - 250000) / maxMatchOffset {
				w.d.fast.Reset()
			}
			var got bytes.Buffer
			w.Reset(&got)
			fg := w.d.fast.(canGetFastGen).getFastGen()
			before := fg.cur
			writeAll(t, w)
			if err := w.Close(); err != nil {
				t.Fatal(err)
			}

			// The offset only ever grows, except when it is rebased.
			if fg.cur >= before {
				t.Fatalf("test did not reach the wraparound, offset went %d -> %d", before, fg.cur)
			}
			if !bytes.Equal(got.Bytes(), want.Bytes()) {
				t.Errorf("output did not match at wraparound, len(want) = %d, len(got) = %d", want.Len(), got.Len())
			}
		})
	}
}
