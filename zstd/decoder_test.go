// Copyright 2019+ Klaus Post. All rights reserved.
// License information can be found in the LICENSE file.
// Based on work by Yann Collet, released under BSD License.

package zstd

import (
	"bufio"
	"bytes"
	"encoding/binary"
	"encoding/hex"
	"errors"
	"fmt"
	"io"
	"log"
	"math/rand"
	"os"
	"path/filepath"
	"reflect"
	"runtime"
	"slices"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"
	"testing"
	"testing/synctest"
	"time"
	"weak"

	// "github.com/DataDog/zstd"
	// zstd "github.com/valyala/gozstd"

	"github.com/klauspost/compress/internal/guard"
	"github.com/klauspost/compress/internal/pool"
	"github.com/klauspost/compress/internal/silesiatest"
	"github.com/klauspost/compress/zstd/internal/xxhash"
)

func TestNewReaderMismatch(t *testing.T) {
	// To identify a potential decoding error, do the following steps:
	// 1) Place the compressed file in testdata, eg 'testdata/backup.bin.zst'
	// 2) Decompress the file to using zstd, so it will be named 'testdata/backup.bin'
	// 3) Run the test. A hash file will be generated 'testdata/backup.bin.hash'
	// 4) The decoder will also run and decode the file. It will stop as soon as a mismatch is found.
	// The hash file will be reused between runs if present.
	const baseFile = "testdata/backup.bin"
	const blockSize = 1024
	hashes, err := os.ReadFile(baseFile + ".hash")
	if os.IsNotExist(err) {
		// Create the hash file.
		f, err := os.Open(baseFile)
		if os.IsNotExist(err) {
			t.Skip("no decompressed file found")
			return
		}
		defer f.Close()
		br := bufio.NewReader(f)
		var tmp [8]byte
		xx := xxhash.New()
		for {
			xx.Reset()
			buf := make([]byte, blockSize)
			n, err := io.ReadFull(br, buf)
			if err != nil {
				if err != io.EOF && err != io.ErrUnexpectedEOF {
					t.Fatal(err)
				}
			}
			if n > 0 {
				_, _ = xx.Write(buf[:n])
				binary.LittleEndian.PutUint64(tmp[:], xx.Sum64())
				hashes = append(hashes, tmp[4:]...)
			}
			if n != blockSize {
				break
			}
		}
		err = os.WriteFile(baseFile+".hash", hashes, os.ModePerm)
		if err != nil {
			// We can continue for now
			t.Error(err)
		}
		t.Log("Saved", len(hashes)/4, "hashes as", baseFile+".hash")
	}

	f, err := os.Open(baseFile + ".zst")
	if os.IsNotExist(err) {
		t.Skip("no compressed file found")
		return
	}
	defer f.Close()
	dec, err := NewReader(f, WithDecoderConcurrency(1))
	if err != nil {
		t.Fatal(err)
	}
	defer dec.Close()
	var tmp [8]byte
	xx := xxhash.New()
	var cHash int
	for {
		xx.Reset()
		buf := make([]byte, blockSize)
		n, err := io.ReadFull(dec, buf)
		if err != nil {
			if err != io.EOF && err != io.ErrUnexpectedEOF {
				t.Fatal("block", cHash, "err:", err)
			}
		}
		if n > 0 {
			if cHash+4 > len(hashes) {
				extra, _ := io.Copy(io.Discard, dec)
				t.Fatal("not enough hashes (length mismatch). Only have", len(hashes)/4, "hashes. Got block of", n, "bytes and", extra, "bytes still on stream.")
			}
			_, _ = xx.Write(buf[:n])
			binary.LittleEndian.PutUint64(tmp[:], xx.Sum64())
			want, got := hashes[cHash:cHash+4], tmp[4:]
			if !bytes.Equal(want, got) {
				org, err := os.Open(baseFile)
				if err == nil {
					const sizeBack = 8 << 20
					defer org.Close()
					start := max(int64(cHash)/4*blockSize-sizeBack, 0)
					_, err = org.Seek(start, io.SeekStart)
					if err != nil {
						t.Fatal(err)
					}
					buf2 := make([]byte, sizeBack+1<<20)
					n, _ := io.ReadFull(org, buf2)
					if n > 0 {
						err = os.WriteFile(baseFile+".section", buf2[:n], os.ModePerm)
						if err == nil {
							t.Log("Wrote problematic section to", baseFile+".section")
						}
					}
				}

				t.Fatal("block", cHash/4, "offset", cHash/4*blockSize, "hash mismatch, want:", hex.EncodeToString(want), "got:", hex.EncodeToString(got))
			}
			cHash += 4
		}
		if n != blockSize {
			break
		}
	}
	t.Log("Output matched")
}

type errorReader struct {
	err error
}

func (r *errorReader) Read(p []byte) (int, error) {
	return 0, r.err
}

func TestErrorReader(t *testing.T) {
	wantErr := fmt.Errorf("i'm a failure")
	zr, err := NewReader(&errorReader{err: wantErr})
	if err != nil {
		t.Fatal(err)
	}
	defer zr.Close()

	_, err = io.ReadAll(zr)
	if !errors.Is(err, wantErr) {
		t.Errorf("want error %v, got %v", wantErr, err)
	}
}

type failingWriter struct {
	err error
}

func (f failingWriter) Write(_ []byte) (n int, err error) {
	return 0, f.err
}

func TestErrorWriter(t *testing.T) {
	input := make([]byte, 100)
	cmp := bytes.Buffer{}
	w, err := NewWriter(&cmp)
	if err != nil {
		t.Fatal(err)
	}
	_, _ = rand.Read(input)
	_, err = w.Write(input)
	if err != nil {
		t.Fatal(err)
	}
	err = w.Close()
	if err != nil {
		t.Fatal(err)
	}
	wantErr := fmt.Errorf("i'm a failure")
	zr, err := NewReader(&cmp)
	if err != nil {
		t.Fatal(err)
	}
	defer zr.Close()
	out := failingWriter{err: wantErr}
	_, err = zr.WriteTo(out)
	if !errors.Is(err, wantErr) {
		t.Errorf("error: wanted: %v, got: %v", wantErr, err)
	}
}

// eofWriter accepts limit bytes, then returns err.
type eofWriter struct {
	limit int
	err   error
}

func (w *eofWriter) Write(p []byte) (int, error) {
	if len(p) > w.limit {
		n := w.limit
		w.limit = 0
		return n, w.err
	}
	w.limit -= len(p)
	return len(p), nil
}

func TestDecoderWriteToEOF(t *testing.T) {
	input := make([]byte, 1<<20)
	for i := range input {
		input[i] = byte(i * 31 / 7)
	}
	enc, err := NewWriter(nil, WithEncoderConcurrency(1))
	if err != nil {
		t.Fatal(err)
	}
	compressed := enc.EncodeAll(input, nil)
	for _, n := range []int{1, 4} {
		for _, werr := range []error{io.EOF, fmt.Errorf("closed: %w", io.EOF)} {
			t.Run(fmt.Sprintf("cpu-%d/%v", n, werr), func(t *testing.T) {
				dec, err := NewReader(bytes.NewReader(compressed), WithDecoderConcurrency(n))
				if err != nil {
					t.Fatal(err)
				}
				defer dec.Close()
				// A writer's io.EOF must not be taken as the end of the stream.
				written, err := io.Copy(&eofWriter{limit: 1000, err: werr}, dec)
				if written != 1000 || err == nil || errors.Is(err, io.EOF) {
					t.Fatalf("io.Copy: got (%d, %v), want 1000 and a non-EOF error", written, err)
				}
				if _, err := io.ReadAll(dec); err == nil || errors.Is(err, io.EOF) {
					t.Errorf("Read after failed WriteTo: got %v, want a non-EOF error", err)
				}
			})
		}
	}
}

func TestDecoderWriteToBufferNoReplay(t *testing.T) {
	input := bytes.Repeat([]byte("hello zstd buffer shortcut! "), 10)
	enc, err := NewWriter(nil, WithEncoderConcurrency(1))
	if err != nil {
		t.Fatal(err)
	}
	defer enc.Close()
	compressed := enc.EncodeAll(input, nil)
	writeErr := errors.New("write failed")

	tests := []struct {
		name         string
		preRead      int
		writer       func() io.Writer
		wantN        int64
		wantErr      error
		wantNonEOFEr bool
	}{
		{
			name:   "eof",
			writer: func() io.Writer { return &bytes.Buffer{} },
			wantN:  int64(len(input)),
		},
		{
			name:    "after-partial-read",
			preRead: 7,
			writer:  func() io.Writer { return &bytes.Buffer{} },
			wantN:   int64(len(input) - 7),
		},
		{
			name:    "write-error",
			writer:  func() io.Writer { return &eofWriter{limit: 5, err: writeErr} },
			wantN:   5,
			wantErr: writeErr,
		},
		{
			name:         "write-eof-error",
			writer:       func() io.Writer { return &eofWriter{limit: 5, err: io.EOF} },
			wantN:        5,
			wantNonEOFEr: true,
		},
		{
			name:    "short-write",
			writer:  func() io.Writer { return &eofWriter{limit: 5, err: nil} },
			wantN:   5,
			wantErr: io.ErrShortWrite,
		},
	}

	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			// Verify both Read and WriteTo after the first WriteTo never replay data.
			for _, second := range []string{"WriteTo", "Read"} {
				t.Run(second, func(t *testing.T) {
					dec, err := NewReader(bytes.NewBuffer(compressed))
					if err != nil {
						t.Fatal(err)
					}
					defer dec.Close()

					if tc.preRead > 0 {
						head := make([]byte, tc.preRead)
						if _, err := io.ReadFull(dec, head); err != nil {
							t.Fatalf("preRead: %v", err)
						}
					}

					w := tc.writer()
					n, err := dec.WriteTo(w)
					if n != tc.wantN {
						t.Fatalf("first WriteTo: wrote %d, want %d", n, tc.wantN)
					}
					if tc.wantNonEOFEr {
						if err == nil || errors.Is(err, io.EOF) {
							t.Fatalf("first WriteTo: got err %v, want non-EOF error", err)
						}
					} else if !errors.Is(err, tc.wantErr) {
						t.Fatalf("first WriteTo: got err %v, want %v", err, tc.wantErr)
					}
					if buf, ok := w.(*bytes.Buffer); ok && !bytes.Equal(buf.Bytes(), input[tc.preRead:]) {
						t.Fatalf("first WriteTo: output mismatch")
					}

					if second == "WriteTo" {
						var again bytes.Buffer
						n2, err2 := dec.WriteTo(&again)
						if n2 != 0 || again.Len() != 0 {
							t.Fatalf("second WriteTo: replayed %d bytes (buf=%d), want 0", n2, again.Len())
						}
						if tc.wantNonEOFEr {
							if err2 == nil || errors.Is(err2, io.EOF) {
								t.Fatalf("second WriteTo: got err %v, want non-EOF error", err2)
							}
						} else if !errors.Is(err2, tc.wantErr) {
							t.Fatalf("second WriteTo: got err %v, want %v", err2, tc.wantErr)
						}
						return
					}

					var buf [64]byte
					n2, err2 := dec.Read(buf[:])
					if n2 != 0 {
						t.Fatalf("Read after WriteTo: replayed %d bytes, want 0", n2)
					}
					if tc.wantNonEOFEr {
						if err2 == nil || errors.Is(err2, io.EOF) {
							t.Fatalf("Read after WriteTo: got err %v, want non-EOF error", err2)
						}
					} else if tc.wantErr != nil {
						if !errors.Is(err2, tc.wantErr) {
							t.Fatalf("Read after WriteTo: got err %v, want %v", err2, tc.wantErr)
						}
					} else if err2 != io.EOF {
						t.Fatalf("Read after WriteTo: got err %v, want io.EOF", err2)
					}
				})
			}
		})
	}
}

func TestNewDecoder(t *testing.T) {
	for _, n := range []int{1, 4} {
		for _, ignoreCRC := range []bool{false, true} {
			t.Run(fmt.Sprintf("cpu-%d", n), func(t *testing.T) {
				newFn := func() (*Decoder, error) {
					return NewReader(nil, WithDecoderConcurrency(n), IgnoreChecksum(ignoreCRC))
				}
				testDecoderFile(t, "testdata/decoder.zip", newFn)
				dec, err := newFn()
				if err != nil {
					t.Fatal(err)
				}
				testDecoderDecodeAll(t, "testdata/decoder.zip", dec)
			})
		}
	}
}

func TestNewDecoderMemory(t *testing.T) {
	defer timeout(60 * time.Second)()
	var testdata bytes.Buffer
	enc, err := NewWriter(&testdata, WithWindowSize(32<<10), WithSingleSegment(false))
	if err != nil {
		t.Fatal(err)
	}
	// Write 256KB
	for i := range 256 {
		tmp := strings.Repeat(string([]byte{byte(i)}), 1024)
		_, err := enc.Write([]byte(tmp))
		if err != nil {
			t.Fatal(err)
		}
	}
	err = enc.Close()
	if err != nil {
		t.Fatal(err)
	}

	var n = 5000
	if testing.Short() {
		n = 200
	}

	// 16K buffer
	var tmp [16 << 10]byte

	var before, after runtime.MemStats
	runtime.GC()
	runtime.ReadMemStats(&before)

	var decs = make([]*Decoder, n)
	for i := range decs {
		// Wrap in NopCloser to avoid shortcut.
		input := io.NopCloser(bytes.NewBuffer(testdata.Bytes()))
		decs[i], err = NewReader(input, WithDecoderConcurrency(1), WithDecoderLowmem(true))
		if err != nil {
			t.Fatal(err)
		}
	}

	for i := range decs {
		_, err := io.ReadFull(decs[i], tmp[:])
		if err != nil {
			t.Fatal(err)
		}
	}

	runtime.GC()
	runtime.ReadMemStats(&after)
	size := (after.HeapInuse - before.HeapInuse) / uint64(n) / 1024

	const expect = 124
	t.Log(size, "KiB per decoder")
	// This is not exact science, but fail if we suddenly get more than 2x what we expect.
	if size > expect*2 && !testing.Short() {
		t.Errorf("expected < %dKB per decoder, got %d", expect, size)
	}

	for _, dec := range decs {
		dec.Close()
	}
}

func TestNewDecoderMemoryHighMem(t *testing.T) {
	defer timeout(60 * time.Second)()
	var testdata bytes.Buffer
	enc, err := NewWriter(&testdata, WithWindowSize(32<<10), WithSingleSegment(false))
	if err != nil {
		t.Fatal(err)
	}
	// Write 256KB
	for i := range 256 {
		tmp := strings.Repeat(string([]byte{byte(i)}), 1024)
		_, err := enc.Write([]byte(tmp))
		if err != nil {
			t.Fatal(err)
		}
	}
	err = enc.Close()
	if err != nil {
		t.Fatal(err)
	}

	var n = 50
	if testing.Short() {
		n = 10
	}

	// 16K buffer
	var tmp [16 << 10]byte

	var before, after runtime.MemStats
	runtime.GC()
	runtime.ReadMemStats(&before)

	var decs = make([]*Decoder, n)
	for i := range decs {
		// Wrap in NopCloser to avoid shortcut.
		input := io.NopCloser(bytes.NewBuffer(testdata.Bytes()))
		decs[i], err = NewReader(input, WithDecoderConcurrency(1), WithDecoderLowmem(false))
		if err != nil {
			t.Fatal(err)
		}
	}

	for i := range decs {
		_, err := io.ReadFull(decs[i], tmp[:])
		if err != nil {
			t.Fatal(err)
		}
	}

	runtime.GC()
	runtime.ReadMemStats(&after)
	size := (after.HeapInuse - before.HeapInuse) / uint64(n) / 1024

	const expect = 3915
	t.Log(size, "KiB per decoder")
	// This is not exact science, but fail if we suddenly get more than 2x what we expect.
	if size > expect*2 && !testing.Short() {
		t.Errorf("expected < %dKB per decoder, got %d", expect, size)
	}

	for _, dec := range decs {
		dec.Close()
	}
}

func TestNewDecoderFrameSize(t *testing.T) {
	defer timeout(60 * time.Second)()
	var testdata bytes.Buffer
	enc, err := NewWriter(&testdata, WithWindowSize(64<<10))
	if err != nil {
		t.Fatal(err)
	}
	// Write 256KB
	for i := range 256 {
		tmp := strings.Repeat(string([]byte{byte(i)}), 1024)
		_, err := enc.Write([]byte(tmp))
		if err != nil {
			t.Fatal(err)
		}
	}
	err = enc.Close()
	if err != nil {
		t.Fatal(err)
	}
	// Must fail
	dec, err := NewReader(bytes.NewReader(testdata.Bytes()), WithDecoderMaxWindow(32<<10))
	if err != nil {
		t.Fatal(err)
	}
	_, err = io.Copy(io.Discard, dec)
	if err == nil {
		dec.Close()
		t.Fatal("Wanted error, got none")
	}
	dec.Close()

	// Must succeed.
	dec, err = NewReader(bytes.NewReader(testdata.Bytes()), WithDecoderMaxWindow(64<<10))
	if err != nil {
		t.Fatal(err)
	}
	_, err = io.Copy(io.Discard, dec)
	if err != nil {
		dec.Close()
		t.Fatalf("Wanted no error, got %+v", err)
	}
	dec.Close()
}

func TestNewDecoderGood(t *testing.T) {
	for _, n := range []int{1, 4} {
		t.Run(fmt.Sprintf("cpu-%d", n), func(t *testing.T) {
			newFn := func() (*Decoder, error) {
				return NewReader(nil, WithDecoderConcurrency(n))
			}
			testDecoderFile(t, "testdata/good.zip", newFn)
			dec, err := newFn()
			if err != nil {
				t.Fatal(err)
			}
			testDecoderDecodeAll(t, "testdata/good.zip", dec)
		})
	}
}

func TestNewDecoderBad(t *testing.T) {
	var errMap = make(map[string]string)
	if true {
		t.Run("Reader-4", func(t *testing.T) {
			newFn := func() (*Decoder, error) {
				return NewReader(nil, WithDecoderConcurrency(4), WithDecoderMaxMemory(1<<30))
			}
			testDecoderFileBad(t, "testdata/bad.zip", newFn, errMap)

		})
		t.Run("Reader-1", func(t *testing.T) {
			newFn := func() (*Decoder, error) {
				return NewReader(nil, WithDecoderConcurrency(1), WithDecoderMaxMemory(1<<30))
			}
			testDecoderFileBad(t, "testdata/bad.zip", newFn, errMap)
		})
		t.Run("Reader-4-bigmem", func(t *testing.T) {
			newFn := func() (*Decoder, error) {
				return NewReader(nil, WithDecoderConcurrency(4), WithDecoderMaxMemory(1<<30), WithDecoderLowmem(false))
			}
			testDecoderFileBad(t, "testdata/bad.zip", newFn, errMap)

		})
		t.Run("Reader-1-bigmem", func(t *testing.T) {
			newFn := func() (*Decoder, error) {
				return NewReader(nil, WithDecoderConcurrency(1), WithDecoderMaxMemory(1<<30), WithDecoderLowmem(false))
			}
			testDecoderFileBad(t, "testdata/bad.zip", newFn, errMap)
		})
	}
	t.Run("DecodeAll", func(t *testing.T) {
		defer timeout(10 * time.Second)()
		dec, err := NewReader(nil, WithDecoderMaxMemory(1<<30))
		if err != nil {
			t.Fatal(err)
		}
		testDecoderDecodeAllError(t, "testdata/bad.zip", dec, errMap)
	})
	t.Run("DecodeAll-bigmem", func(t *testing.T) {
		defer timeout(10 * time.Second)()
		dec, err := NewReader(nil, WithDecoderMaxMemory(1<<30), WithDecoderLowmem(false))
		if err != nil {
			t.Fatal(err)
		}
		testDecoderDecodeAllError(t, "testdata/bad.zip", dec, errMap)
	})
}

func TestNewDecoderLarge(t *testing.T) {
	newFn := func() (*Decoder, error) {
		return NewReader(nil)
	}
	testDecoderFile(t, "testdata/large.zip", newFn)
	dec, err := NewReader(nil)
	if err != nil {
		t.Fatal(err)
	}
	testDecoderDecodeAll(t, "testdata/large.zip", dec)
}

func TestNewReaderRead(t *testing.T) {
	dec, err := NewReader(nil)
	if err != nil {
		t.Fatal(err)
	}
	defer dec.Close()
	_, err = dec.Read([]byte{0})
	if err == nil {
		t.Fatal("Wanted error on uninitialized read, got nil")
	}
	t.Log("correctly got error", err)
}

func TestNewDecoderBig(t *testing.T) {
	if testing.Short() || isRaceTest {
		t.SkipNow()
	}
	file := "testdata/zstd-10kfiles.zip"
	if _, err := os.Stat(file); os.IsNotExist(err) {
		t.Skip("To run extended tests, download https://files.klauspost.com/compress/zstd-10kfiles.zip \n" +
			"and place it in " + file + "\n" + "Running it requires about 5GB of RAM")
	}
	newFn := func() (*Decoder, error) {
		return NewReader(nil)
	}
	testDecoderFile(t, file, newFn)
	dec, err := NewReader(nil)
	if err != nil {
		t.Fatal(err)
	}
	testDecoderDecodeAll(t, file, dec)
}

func TestNewDecoderBigFile(t *testing.T) {
	if testing.Short() || isRaceTest {
		t.SkipNow()
	}
	file := "testdata/enwik9.zst"
	const wantSize = 1000000000
	if _, err := os.Stat(file); os.IsNotExist(err) {
		t.Skip("To run extended tests, download http://mattmahoney.net/dc/enwik9.zip unzip it \n" +
			"compress it with 'zstd -15 -T0 enwik9' and place it in " + file)
	}
	f, err := os.Open(file)
	if err != nil {
		t.Fatal(err)
	}
	defer f.Close()
	start := time.Now()
	dec, err := NewReader(f)
	if err != nil {
		t.Fatal(err)
	}
	defer dec.Close()
	n, err := io.Copy(io.Discard, dec)
	if err != nil {
		t.Fatal(err)
	}
	if n != wantSize {
		t.Errorf("want size %d, got size %d", wantSize, n)
	}
	elapsed := time.Since(start)
	mbpersec := (float64(n) / (1024 * 1024)) / (float64(elapsed) / (float64(time.Second)))
	t.Logf("Decoded %d bytes with %f.2 MB/s", n, mbpersec)
}

func TestNewDecoderSmallFile(t *testing.T) {
	if testing.Short() {
		t.SkipNow()
	}
	file := "testdata/z000028.zst"
	const wantSize = 39807
	f, err := os.Open(file)
	if err != nil {
		t.Fatal(err)
	}
	defer f.Close()
	start := time.Now()
	dec, err := NewReader(f)
	if err != nil {
		t.Fatal(err)
	}
	defer dec.Close()
	n, err := io.Copy(io.Discard, dec)
	if err != nil {
		t.Fatal(err)
	}
	if n != wantSize {
		t.Errorf("want size %d, got size %d", wantSize, n)
	}
	mbpersec := (float64(n) / (1024 * 1024)) / (float64(time.Since(start)) / (float64(time.Second)))
	t.Logf("Decoded %d bytes with %f.2 MB/s", n, mbpersec)
}

// cursedReader wraps a reader and returns zero bytes every other read.
// This is used to test the ability of the consumer to handle empty reads without EOF,
// which can happen when reading from a network connection.
type cursedReader struct {
	io.Reader
	numReads int
}

func (r *cursedReader) Read(p []byte) (n int, err error) {
	r.numReads++
	if r.numReads%2 == 0 {
		return 0, nil
	}

	return r.Reader.Read(p)
}

func TestNewDecoderZeroLengthReads(t *testing.T) {
	if testing.Short() {
		t.SkipNow()
	}
	file := "testdata/z000028.zst"
	const wantSize = 39807
	f, err := os.Open(file)
	if err != nil {
		t.Fatal(err)
	}
	defer f.Close()
	dec, err := NewReader(&cursedReader{Reader: f})
	if err != nil {
		t.Fatal(err)
	}
	defer dec.Close()
	n, err := io.Copy(io.Discard, dec)
	if err != nil {
		t.Fatal(err)
	}
	if n != wantSize {
		t.Errorf("want size %d, got size %d", wantSize, n)
	}
}

type readAndBlock struct {
	buf     []byte
	unblock chan struct{}
}

func (r *readAndBlock) Read(p []byte) (int, error) {
	n := copy(p, r.buf)
	if n == 0 {
		<-r.unblock
		return 0, io.EOF
	}
	r.buf = r.buf[n:]
	return n, nil
}

func TestNewDecoderFlushed(t *testing.T) {
	if testing.Short() {
		t.SkipNow()
	}
	file := "testdata/z000028.zst"
	payload, err := os.ReadFile(file)
	if err != nil {
		t.Fatal(err)
	}
	payload = append(payload, payload...) //2x
	payload = append(payload, payload...) //4x
	payload = append(payload, payload...) //8x
	rng := rand.New(rand.NewSource(0x1337))
	runs := 100
	if testing.Short() {
		runs = 5
	}
	enc, err := NewWriter(nil, WithWindowSize(128<<10))
	if err != nil {
		t.Fatal(err)
	}
	defer enc.Close()
	for i := 0; i < runs; i++ {
		wantSize := rng.Intn(len(payload)-1) + 1
		t.Run(fmt.Sprint("size-", wantSize), func(t *testing.T) {
			var encoded bytes.Buffer
			enc.Reset(&encoded)
			_, err := enc.Write(payload[:wantSize])
			if err != nil {
				t.Fatal(err)
			}
			err = enc.Flush()
			if err != nil {
				t.Fatal(err)
			}

			// We must be able to read back up until the flush...
			r := readAndBlock{
				buf:     encoded.Bytes(),
				unblock: make(chan struct{}),
			}
			defer timeout(5 * time.Second)()
			dec, err := NewReader(&r)
			if err != nil {
				t.Fatal(err)
			}
			defer dec.Close()
			defer close(r.unblock)
			readBack := 0
			dst := make([]byte, 1024)
			for readBack < wantSize {
				// Read until we have enough.
				n, err := dec.Read(dst)
				if err != nil {
					t.Fatal(err)
				}
				readBack += n
			}
		})
	}
}

func TestDecoderRegression(t *testing.T) {
	defer timeout(160 * time.Second)()

	zr := testCreateZipReader("testdata/regression.zip", t)
	dec, err := NewReader(nil, WithDecoderConcurrency(1), WithDecoderLowmem(true), WithDecoderMaxMemory(1<<20))
	if err != nil {
		t.Error(err)
		return
	}
	defer dec.Close()
	for i, tt := range zr.File {
		if testing.Short() && i > 10 {
			continue
		}
		t.Run("Reader-"+tt.Name, func(t *testing.T) {
			r, err := tt.Open()
			if err != nil {
				t.Error(err)
				return
			}
			err = dec.Reset(r)
			if err != nil {
				t.Error(err)
				return
			}
			got, gotErr := io.ReadAll(dec)
			t.Log("Received:", len(got), gotErr)

			// Check a fresh instance
			r, err = tt.Open()
			if err != nil {
				t.Error(err)
				return
			}
			decL, err := NewReader(r, WithDecoderConcurrency(1), WithDecoderLowmem(true), WithDecoderMaxMemory(1<<20))
			if err != nil {
				t.Error(err)
				return
			}
			defer decL.Close()
			got2, gotErr2 := io.ReadAll(decL)
			t.Log("Fresh Reader received:", len(got2), gotErr2)
			if gotErr != gotErr2 {
				if gotErr != nil && gotErr2 != nil && gotErr.Error() != gotErr2.Error() {
					t.Error(gotErr, "!=", gotErr2)
				}
				if (gotErr == nil) != (gotErr2 == nil) {
					t.Error(gotErr, "!=", gotErr2)
				}
			}
			if !bytes.Equal(got2, got) {
				if gotErr != nil {
					t.Log("Buffer mismatch without Reset")
				} else {
					t.Error("Buffer mismatch without Reset")
				}
			}
		})
		t.Run("DecodeAll-"+tt.Name, func(t *testing.T) {
			r, err := tt.Open()
			if err != nil {
				t.Error(err)
				return
			}
			in, err := io.ReadAll(r)
			if err != nil {
				t.Error(err)
			}
			in = guard.Input(t, in)
			got, gotErr := dec.DecodeAll(in, make([]byte, 0, len(in)))
			t.Log("Received:", len(got), gotErr)

			// Check if we got the same:
			decL, err := NewReader(nil, WithDecoderConcurrency(1), WithDecoderLowmem(true), WithDecoderMaxMemory(1<<20))
			if err != nil {
				t.Error(err)
				return
			}
			defer decL.Close()
			got2, gotErr2 := decL.DecodeAll(in, make([]byte, 0, len(in)/2))
			t.Log("Fresh Reader received:", len(got2), gotErr2)
			if gotErr != gotErr2 {
				if gotErr != nil && gotErr2 != nil && gotErr.Error() != gotErr2.Error() {
					t.Error(gotErr, "!=", gotErr2)
				}
				if (gotErr == nil) != (gotErr2 == nil) {
					t.Error(gotErr, "!=", gotErr2)
				}
			}
			if !bytes.Equal(got2, got) {
				if gotErr != nil {
					t.Log("Buffer mismatch without Reset")
				} else {
					t.Error("Buffer mismatch without Reset")
				}
			}
		})
		t.Run("Match-"+tt.Name, func(t *testing.T) {
			r, err := tt.Open()
			if err != nil {
				t.Error(err)
				return
			}
			in, err := io.ReadAll(r)
			if err != nil {
				t.Error(err)
			}
			got, gotErr := dec.DecodeAll(in, make([]byte, 0, len(in)))
			t.Log("Received:", len(got), gotErr)

			// Check a fresh instance
			decL, err := NewReader(bytes.NewBuffer(in), WithDecoderConcurrency(1), WithDecoderLowmem(true), WithDecoderMaxMemory(1<<20))
			if err != nil {
				t.Error(err)
				return
			}
			defer decL.Close()
			got2, gotErr2 := io.ReadAll(decL)
			t.Log("Reader Reader received:", len(got2), gotErr2)
			if gotErr != gotErr2 {
				if gotErr != nil && gotErr2 != nil && gotErr.Error() != gotErr2.Error() {
					t.Error(gotErr, "!=", gotErr2)
				}
				if (gotErr == nil) != (gotErr2 == nil) {
					t.Error(gotErr, "!=", gotErr2)
				}
			}
			if !bytes.Equal(got2, got) {
				if gotErr != nil {
					t.Log("Buffer mismatch")
				} else {
					t.Error("Buffer mismatch")
				}
			}
		})
	}
}

// TestDecoderHuffWeightsTableLog decodes two blocks with Huffman weights at
// FSE tableLog 15. The second table's only count, 1<<15, overflowed an int16
// and decoded with the first table's state, panicking in fse. That state is
// kept between blocks, and comes back from huffDecoderPool in the next frame.
func TestDecoderHuffWeightsTableLog(t *testing.T) {
	oneFrame := slices.Concat(
		[]byte{0x28, 0xb5, 0x2f, 0xfd, 0x00, 0x38, 0x74, 0x06, 0x00, 0x42, 0xb8, 0x32, 0x0d, 0x1a, 0x00, 0x00, 0x00, 0x90, 0xaf, 0xfa, 0xff, 0x03, 0x00, 0x80, 0xff, 0x7f},
		bytes.Repeat([]byte{0xa5, 0x94, 0x52, 0x4a, 0x29}, 37),
		[]byte{0xa5, 0x94, 0x12, 0x00, 0xad, 0x56, 0x03, 0xee, 0xff, 0xdf, 0xb3, 0x1a, 0x1c, 0x1a, 0x00, 0xe0, 0xff, 0x1f, 0x0f, 0xb1, 0x9c, 0x5a, 0xcf, 0x4d, 0xe4, 0x1d, 0x7b, 0xab, 0x99, 0x5e, 0x01, 0x51, 0xa4, 0x73, 0xd8, 0xb1, 0xf3, 0x39, 0x4b, 0x67, 0xf6, 0xab, 0x1a, 0xab, 0x1a, 0xab, 0x1a},
		bytes.Repeat([]byte{0x8c, 0x31, 0xc6, 0x18, 0x63}, 1365),
		[]byte{0x8c, 0x31},
		bytes.Repeat([]byte{0x63, 0x8c, 0x31, 0xc6, 0x18}, 1365),
		[]byte{0x63, 0x2c},
		bytes.Repeat([]byte{0x31, 0xc6, 0x18, 0x63, 0x8c}, 1365),
		[]byte{0x31, 0x46},
		bytes.Repeat([]byte{0x31, 0xc6, 0x18, 0x63, 0x8c}, 1365),
		[]byte{0x31, 0x06, 0x00},
	)
	// The same blocks, the first marked last, each in its own frame.
	twoFrames := slices.Concat(oneFrame[:6], []byte{0x75, 0x06, 0x00}, oneFrame[9:215], oneFrame[:6], oneFrame[215:])
	dec, err := NewReader(nil)
	if err != nil {
		t.Fatal(err)
	}
	defer dec.Close()
	for _, in := range [][]byte{oneFrame, twoFrames} {
		if _, err := dec.DecodeAll(in, nil); err == nil {
			t.Error("DecodeAll: want error")
		}
		if err := dec.Reset(bytes.NewReader(in)); err != nil {
			t.Fatal(err)
		}
		if _, err := io.ReadAll(dec); err == nil {
			t.Error("Reader: want error")
		}
	}
}

// huffWeightsFinalOverread is a frame whose Huffman weights are FSE
// compressed, and the last state update of that FSE stream needs 5 bits when
// 4 remain. RFC 8878, section 4.2.1.2 treats the missing bits as 0. libzstd
// decodes the frame to 16 bytes 0x9f.
var huffWeightsFinalOverread = []byte{0x28, 0xb5, 0x2f, 0xfd, 0x20, 0x10, 0x7d, 0x00, 0x00, 0x02, 0xc1, 0x02, 0x07, 0xe0, 0x0f, 0x20, 0x50, 0x4a, 0x4a, 0x29, 0xff, 0xff, 0x01, 0x00}

func TestDecoderHuffWeightsFinalOverread(t *testing.T) {
	in := huffWeightsFinalOverread
	want := bytes.Repeat([]byte{0x9f}, 16)
	dec, err := NewReader(nil)
	if err != nil {
		t.Fatal(err)
	}
	defer dec.Close()
	got, err := dec.DecodeAll(in, nil)
	if err != nil || !bytes.Equal(got, want) {
		t.Errorf("DecodeAll: got %x, %v, want %x", got, err, want)
	}
	if err := dec.Reset(bytes.NewReader(in)); err != nil {
		t.Fatal(err)
	}
	got, err = io.ReadAll(dec)
	if err != nil || !bytes.Equal(got, want) {
		t.Errorf("Reader: got %x, %v, want %x", got, err, want)
	}
}

func TestShort(t *testing.T) {
	for _, in := range []string{"f", "fo", "foo"} {
		inb := []byte(in)
		dec, err := NewReader(nil)
		if err != nil {
			t.Fatal(err)
		}
		defer dec.Close()

		t.Run(fmt.Sprintf("DecodeAll-%d", len(in)), func(t *testing.T) {
			_, err := dec.DecodeAll(inb, nil)
			if err == nil {
				t.Error("want error, got nil")
			}
		})
		t.Run(fmt.Sprintf("Reader-%d", len(in)), func(t *testing.T) {
			dec.Reset(bytes.NewReader(inb))
			_, err := io.Copy(io.Discard, dec)
			if err == nil {
				t.Error("want error, got nil")
			}
		})
	}
}

func TestDecoder_Reset(t *testing.T) {
	in, err := os.ReadFile("testdata/z000028")
	if err != nil {
		t.Fatal(err)
	}
	in = append(in, in...)
	var e Encoder
	start := time.Now()
	dst := e.EncodeAll(in, nil)
	t.Log("Simple Encoder len", len(in), "-> zstd len", len(dst))
	mbpersec := (float64(len(in)) / (1024 * 1024)) / (float64(time.Since(start)) / (float64(time.Second)))
	t.Logf("Encoded %d bytes with %.2f MB/s", len(in), mbpersec)

	dec, err := NewReader(nil)
	if err != nil {
		t.Fatal(err)
	}
	defer dec.Close()
	decoded, err := dec.DecodeAll(dst, nil)
	if err != nil {
		t.Error(err, len(decoded))
	}
	if !bytes.Equal(decoded, in) {
		t.Logf("size = %d, got = %d", len(decoded), len(in))
		t.Fatal("Decoded does not match")
	}
	t.Log("Encoded content matched")

	// Decode using reset+copy
	for range 3 {
		err = dec.Reset(bytes.NewBuffer(dst))
		if err != nil {
			t.Fatal(err)
		}
		var dBuf bytes.Buffer
		n, err := io.Copy(&dBuf, dec)
		if err != nil {
			t.Fatal(err)
		}
		decoded = dBuf.Bytes()
		if int(n) != len(decoded) {
			t.Fatalf("decoded reported length mismatch %d != %d", n, len(decoded))
		}
		if !bytes.Equal(decoded, in) {
			os.WriteFile("testdata/"+t.Name()+"-z000028.got", decoded, os.ModePerm)
			os.WriteFile("testdata/"+t.Name()+"-z000028.want", in, os.ModePerm)
			t.Fatal("Decoded does not match")
		}
	}
	// Test without WriterTo interface support.
	for range 3 {
		err = dec.Reset(bytes.NewBuffer(dst))
		if err != nil {
			t.Fatal(err)
		}
		decoded, err := io.ReadAll(io.NopCloser(dec))
		if err != nil {
			t.Fatal(err)
		}
		if !bytes.Equal(decoded, in) {
			os.WriteFile("testdata/"+t.Name()+"-z000028.got", decoded, os.ModePerm)
			os.WriteFile("testdata/"+t.Name()+"-z000028.want", in, os.ModePerm)
			t.Fatal("Decoded does not match")
		}
	}
}

func TestDecoderMultiFrame(t *testing.T) {
	zr := testCreateZipReader("testdata/benchdecoder.zip", t)
	dec, err := NewReader(nil)
	if err != nil {
		t.Fatal(err)
		return
	}
	defer dec.Close()
	for _, tt := range zr.File {
		if !strings.HasSuffix(tt.Name, ".zst") {
			continue
		}
		t.Run(tt.Name, func(t *testing.T) {
			r, err := tt.Open()
			if err != nil {
				t.Fatal(err)
			}
			defer r.Close()
			in, err := io.ReadAll(r)
			if err != nil {
				t.Fatal(err)
			}
			// 2x
			in = append(in, in...)
			if !testing.Short() {
				// 4x
				in = append(in, in...)
				// 8x
				in = append(in, in...)
			}
			err = dec.Reset(bytes.NewBuffer(in))
			if err != nil {
				t.Fatal(err)
			}
			got, err := io.ReadAll(dec)
			if err != nil {
				t.Fatal(err)
			}
			err = dec.Reset(bytes.NewBuffer(in))
			if err != nil {
				t.Fatal(err)
			}
			got2, err := io.ReadAll(dec)
			if err != nil {
				t.Fatal(err)
			}
			if !bytes.Equal(got, got2) {
				t.Error("results mismatch")
			}
		})
	}
}

func TestDecoderMultiFrameReset(t *testing.T) {
	zr := testCreateZipReader("testdata/benchdecoder.zip", t)
	dec, err := NewReader(nil)
	if err != nil {
		t.Fatal(err)
		return
	}
	rng := rand.New(rand.NewSource(1337))
	defer dec.Close()
	for _, tt := range zr.File {
		if !strings.HasSuffix(tt.Name, ".zst") {
			continue
		}
		t.Run(tt.Name, func(t *testing.T) {
			r, err := tt.Open()
			if err != nil {
				t.Fatal(err)
			}
			defer r.Close()
			in, err := io.ReadAll(r)
			if err != nil {
				t.Fatal(err)
			}
			// 2x
			in = append(in, in...)
			if !testing.Short() {
				// 4x
				in = append(in, in...)
				// 8x
				in = append(in, in...)
			}
			err = dec.Reset(bytes.NewBuffer(in))
			if err != nil {
				t.Fatal(err)
			}
			got, err := io.ReadAll(dec)
			if err != nil {
				t.Fatal(err)
			}
			err = dec.Reset(bytes.NewBuffer(in))
			if err != nil {
				t.Fatal(err)
			}
			// Read a random number of bytes
			tmp := make([]byte, rng.Intn(len(got)))
			_, err = io.ReadAtLeast(dec, tmp, len(tmp))
			if err != nil {
				t.Fatal(err)
			}
			err = dec.Reset(bytes.NewBuffer(in))
			if err != nil {
				t.Fatal(err)
			}
			got2, err := io.ReadAll(dec)
			if err != nil {
				t.Fatal(err)
			}
			if !bytes.Equal(got, got2) {
				t.Error("results mismatch")
			}
		})
	}
}

func testDecoderFile(t *testing.T, fn string, newDec func() (*Decoder, error)) {
	zr := testCreateZipReader(fn, t)
	var want = make(map[string][]byte)
	for _, tt := range zr.File {
		if strings.HasSuffix(tt.Name, ".zst") {
			continue
		}
		r, err := tt.Open()
		if err != nil {
			t.Fatal(err)
			return
		}
		want[tt.Name+".zst"], _ = io.ReadAll(r)
	}

	dec, err := newDec()
	if err != nil {
		t.Error(err)
		return
	}
	defer dec.Close()
	for i, tt := range zr.File {
		if !strings.HasSuffix(tt.Name, ".zst") || (testing.Short() && i > 20) {
			continue
		}
		t.Run("Reader-"+tt.Name, func(t *testing.T) {
			defer timeout(10 * time.Second)()
			r, err := tt.Open()
			if err != nil {
				t.Error(err)
				return
			}
			data, err := io.ReadAll(r)
			r.Close()
			if err != nil {
				t.Error(err)
				return
			}
			err = dec.Reset(io.NopCloser(bytes.NewBuffer(data)))
			if err != nil {
				t.Error(err)
				return
			}
			var got []byte
			var gotError error
			var wg sync.WaitGroup
			wg.Go(func() {
				got, gotError = io.ReadAll(dec)
			})

			// This decode should not interfere with the stream...
			gotDecAll, err := dec.DecodeAll(data, nil)
			if err != nil {
				t.Error(err)
				if err != ErrCRCMismatch {
					wg.Wait()
					return
				}
			}
			wg.Wait()
			if gotError != nil {
				t.Error(gotError, err)
				if err != ErrCRCMismatch {
					return
				}
			}

			wantB := want[tt.Name]

			compareWith := func(got []byte, displayName, name string) bool {
				if bytes.Equal(wantB, got) {
					return false
				}

				if len(wantB)+len(got) < 1000 {
					t.Logf(" got: %v\nwant: %v", got, wantB)
				} else {
					fileName, _ := filepath.Abs(filepath.Join("testdata", t.Name()+"-want.bin"))
					_ = os.MkdirAll(filepath.Dir(fileName), os.ModePerm)
					err := os.WriteFile(fileName, wantB, os.ModePerm)
					t.Log("Wrote file", fileName, err)

					fileName, _ = filepath.Abs(filepath.Join("testdata", t.Name()+"-"+name+".bin"))
					_ = os.MkdirAll(filepath.Dir(fileName), os.ModePerm)
					err = os.WriteFile(fileName, got, os.ModePerm)
					t.Log("Wrote file", fileName, err)
				}
				t.Logf("Length, want: %d, got: %d", len(wantB), len(got))
				t.Errorf("%s mismatch", displayName)
				return true
			}

			if compareWith(got, "Output", "got") {
				return
			}

			if compareWith(gotDecAll, "DecodeAll Output", "decoded") {
				return
			}

			t.Log(len(got), "bytes returned, matches input, ok!")
		})
	}
}

func testDecoderFileBad(t *testing.T, fn string, newDec func() (*Decoder, error), errMap map[string]string) {
	zr := testCreateZipReader(fn, t)
	var want = make(map[string][]byte)
	for _, tt := range zr.File {
		if strings.HasSuffix(tt.Name, ".zst") {
			continue
		}
		r, err := tt.Open()
		if err != nil {
			t.Fatal(err)
			return
		}
		want[tt.Name+".zst"], _ = io.ReadAll(r)
	}

	dec, err := newDec()
	if err != nil {
		t.Error(err)
		return
	}
	defer dec.Close()
	for _, tt := range zr.File {
		t.Run(tt.Name, func(t *testing.T) {
			defer timeout(10 * time.Second)()
			r, err := tt.Open()
			if err != nil {
				t.Error(err)
				return
			}
			defer r.Close()
			err = dec.Reset(r)
			if err != nil {
				t.Error(err)
				return
			}
			got, err := io.ReadAll(dec)
			if err == ErrCRCMismatch && !strings.Contains(tt.Name, "badsum") {
				t.Error(err)
				return
			}
			if err == nil {
				want := errMap[tt.Name]
				if want == "" {
					want = "<error>"
				}
				t.Error("Did not get expected error", want, "- got", len(got), "bytes")
				return
			}
			if errMap[tt.Name] == "" {
				errMap[tt.Name] = err.Error()
			} else {
				want := errMap[tt.Name]
				if want != err.Error() {
					t.Errorf("error mismatch, prev run got %s, now got %s", want, err.Error())
				}
				return
			}
			t.Log("got error", err)
		})
	}
}

func BenchmarkDecoder_DecoderSmall(b *testing.B) {
	zr := testCreateZipReader("testdata/benchdecoder.zip", b)
	dec, err := NewReader(nil, WithDecodeBuffersBelow(1<<30))
	if err != nil {
		b.Fatal(err)
		return
	}
	defer dec.Close()
	dec2, err := NewReader(nil, WithDecodeBuffersBelow(0))
	if err != nil {
		b.Fatal(err)
		return
	}
	defer dec2.Close()
	for _, tt := range zr.File {
		if !strings.HasSuffix(tt.Name, ".zst") {
			continue
		}
		b.Run(tt.Name, func(b *testing.B) {
			r, err := tt.Open()
			if err != nil {
				b.Fatal(err)
			}
			defer r.Close()
			in, err := io.ReadAll(r)
			if err != nil {
				b.Fatal(err)
			}
			// 2x
			in = append(in, in...)
			// 4x
			in = append(in, in...)
			// 8x
			in = append(in, in...)

			err = dec.Reset(bytes.NewBuffer(in))
			if err != nil {
				b.Fatal(err)
			}
			got, err := io.ReadAll(dec)
			if err != nil {
				b.Fatal(err)
			}
			b.Run("buffered", func(b *testing.B) {
				b.SetBytes(int64(len(got)))
				b.ReportAllocs()
				b.ResetTimer()
				for i := 0; i < b.N; i++ {
					err = dec.Reset(bytes.NewBuffer(in))
					if err != nil {
						b.Fatal(err)
					}
					n, err := io.Copy(io.Discard, dec)
					if err != nil {
						b.Fatal(err)
					}
					if int(n) != len(got) {
						b.Fatalf("want %d, got %d", len(got), n)
					}

				}
			})
			b.Run("unbuffered", func(b *testing.B) {
				b.SetBytes(int64(len(got)))
				b.ReportAllocs()
				b.ResetTimer()
				for i := 0; i < b.N; i++ {
					err = dec2.Reset(bytes.NewBuffer(in))
					if err != nil {
						b.Fatal(err)
					}
					n, err := io.Copy(io.Discard, dec2)
					if err != nil {
						b.Fatal(err)
					}
					if int(n) != len(got) {
						b.Fatalf("want %d, got %d", len(got), n)
					}
				}
			})
		})
	}
}

func BenchmarkDecoder_DecoderReset(b *testing.B) {
	zr := testCreateZipReader("testdata/benchdecoder.zip", b)
	dec, err := NewReader(nil, WithDecodeBuffersBelow(0))
	if err != nil {
		b.Fatal(err)
		return
	}
	defer dec.Close()
	bench := func(name string, b *testing.B, opts []DOption, in, want []byte) {
		b.Helper()
		buf := newBytesReader(in)
		dec, err := NewReader(nil, opts...)
		if err != nil {
			b.Fatal(err)
			return
		}
		defer dec.Close()
		b.Run(name, func(b *testing.B) {
			b.SetBytes(1)
			b.ReportAllocs()
			b.ResetTimer()
			for i := 0; i < b.N; i++ {
				buf.Reset(in)
				err = dec.Reset(buf)
				if err != nil {
					b.Fatal(err)
				}
			}
		})
	}
	for _, tt := range zr.File {
		if !strings.HasSuffix(tt.Name, ".zst") {
			continue
		}
		b.Run(tt.Name, func(b *testing.B) {
			r, err := tt.Open()
			if err != nil {
				b.Fatal(err)
			}
			defer r.Close()
			in, err := io.ReadAll(r)
			if err != nil {
				b.Fatal(err)
			}

			got, err := dec.DecodeAll(in, nil)
			if err != nil {
				b.Fatal(err)
			}
			// Disable buffers:
			bench("stream", b, []DOption{WithDecodeBuffersBelow(0)}, in, got)
			bench("stream-single", b, []DOption{WithDecodeBuffersBelow(0), WithDecoderConcurrency(1)}, in, got)
			// Force buffers:
			bench("buffer", b, []DOption{WithDecodeBuffersBelow(1 << 30)}, in, got)
			bench("buffer-single", b, []DOption{WithDecodeBuffersBelow(1 << 30), WithDecoderConcurrency(1)}, in, got)
		})
	}
}

// newBytesReader returns a *bytes.Reader that also supports Bytes() []byte
func newBytesReader(b []byte) *bytesReader {
	return &bytesReader{Reader: bytes.NewReader(b), buf: b}
}

type bytesReader struct {
	*bytes.Reader
	buf []byte
}

func (b *bytesReader) Bytes() []byte {
	n := b.Reader.Len()
	if n > len(b.buf) {
		panic("buffer mismatch")
	}
	return b.buf[len(b.buf)-n:]
}

func (b *bytesReader) Reset(data []byte) {
	b.buf = data
	b.Reader.Reset(data)
}

func BenchmarkDecoder_DecoderNewNoRead(b *testing.B) {
	zr := testCreateZipReader("testdata/benchdecoder.zip", b)
	dec, err := NewReader(nil)
	if err != nil {
		b.Fatal(err)
		return
	}
	defer dec.Close()

	bench := func(name string, b *testing.B, opts []DOption, in, want []byte) {
		b.Helper()
		b.Run(name, func(b *testing.B) {
			buf := newBytesReader(in)
			b.SetBytes(1)
			b.ReportAllocs()
			b.ResetTimer()
			for i := 0; i < b.N; i++ {
				buf.Reset(in)
				dec, err := NewReader(buf, opts...)
				if err != nil {
					b.Fatal(err)
					return
				}
				dec.Close()
			}
		})
	}
	for _, tt := range zr.File {
		if !strings.HasSuffix(tt.Name, ".zst") {
			continue
		}
		b.Run(tt.Name, func(b *testing.B) {
			r, err := tt.Open()
			if err != nil {
				b.Fatal(err)
			}
			defer r.Close()
			in, err := io.ReadAll(r)
			if err != nil {
				b.Fatal(err)
			}

			got, err := dec.DecodeAll(in, nil)
			if err != nil {
				b.Fatal(err)
			}
			// Disable buffers:
			bench("stream", b, []DOption{WithDecodeBuffersBelow(0)}, in, got)
			bench("stream-single", b, []DOption{WithDecodeBuffersBelow(0), WithDecoderConcurrency(1)}, in, got)
			// Force buffers:
			bench("buffer", b, []DOption{WithDecodeBuffersBelow(1 << 30)}, in, got)
			bench("buffer-single", b, []DOption{WithDecodeBuffersBelow(1 << 30), WithDecoderConcurrency(1)}, in, got)
		})
	}
}

func BenchmarkDecoder_DecoderNewSomeRead(b *testing.B) {
	var buf [1 << 20]byte
	bench := func(name string, b *testing.B, opts []DOption, in *os.File) {
		b.Helper()
		b.Run(name, func(b *testing.B) {
			//b.ReportAllocs()
			b.ResetTimer()
			var heapTotal int64
			var m runtime.MemStats
			for i := 0; i < b.N; i++ {
				runtime.GC()
				runtime.ReadMemStats(&m)
				heapTotal -= int64(m.HeapInuse)
				_, err := in.Seek(io.SeekStart, 0)
				if err != nil {
					b.Fatal(err)
				}

				dec, err := NewReader(in, opts...)
				if err != nil {
					b.Fatal(err)
				}
				// Read 16 MB
				_, err = io.CopyBuffer(io.Discard, io.LimitReader(dec, 16<<20), buf[:])
				if err != nil {
					b.Fatal(err)
				}
				runtime.GC()
				runtime.ReadMemStats(&m)
				heapTotal += int64(m.HeapInuse)

				dec.Close()
			}
			b.ReportMetric(float64(heapTotal)/float64(b.N), "b/op")
		})
	}
	files := []string{"testdata/000002.map.win32K.zst", "testdata/000002.map.win1MB.zst", "testdata/000002.map.win8MB.zst"}
	for _, file := range files {
		if !strings.HasSuffix(file, ".zst") {
			continue
		}
		r, err := os.Open(file)
		if err != nil {
			b.Fatal(err)
		}
		defer r.Close()

		b.Run(file, func(b *testing.B) {
			bench("stream-single", b, []DOption{WithDecodeBuffersBelow(0), WithDecoderConcurrency(1)}, r)
			bench("stream-single-himem", b, []DOption{WithDecodeBuffersBelow(0), WithDecoderConcurrency(1), WithDecoderLowmem(false)}, r)
		})
	}
}

func BenchmarkDecoder_DecodeAll(b *testing.B) {
	zr := testCreateZipReader("testdata/benchdecoder.zip", b)
	dec, err := NewReader(nil, WithDecoderConcurrency(1))
	if err != nil {
		b.Fatal(err)
		return
	}
	defer dec.Close()
	for _, tt := range zr.File {
		if !strings.HasSuffix(tt.Name, ".zst") {
			continue
		}
		b.Run(tt.Name, func(b *testing.B) {
			r, err := tt.Open()
			if err != nil {
				b.Fatal(err)
			}
			defer r.Close()
			in, err := io.ReadAll(r)
			if err != nil {
				b.Fatal(err)
			}
			got, err := dec.DecodeAll(in, nil)
			if err != nil {
				b.Fatal(err)
			}
			b.SetBytes(int64(len(got)))
			b.ReportAllocs()
			b.ResetTimer()
			for i := 0; i < b.N; i++ {
				_, err = dec.DecodeAll(in, got[:0])
				if err != nil {
					b.Fatal(err)
				}
			}
		})
	}
}

func BenchmarkDecoder_DecodeAllFiles(b *testing.B) {
	filepath.Walk("../testdata/", func(path string, info os.FileInfo, err error) error {
		if info.IsDir() || info.Size() < 100 {
			return nil
		}
		b.Run(filepath.Base(path), func(b *testing.B) {
			raw, err := os.ReadFile(path)
			if err != nil {
				b.Error(err)
			}
			for i := SpeedFastest; i <= SpeedBestCompression; i++ {
				if testing.Short() && i > SpeedFastest {
					break
				}
				b.Run(i.String(), func(b *testing.B) {
					enc, err := NewWriter(nil, WithEncoderLevel(i), WithSingleSegment(true))
					if err != nil {
						b.Error(err)
					}
					encoded := enc.EncodeAll(raw, nil)
					if err != nil {
						b.Error(err)
					}
					dec, err := NewReader(nil, WithDecoderConcurrency(1))
					if err != nil {
						b.Error(err)
					}
					decoded, err := dec.DecodeAll(encoded, nil)
					if err != nil {
						b.Error(err)
					}
					b.SetBytes(int64(len(raw)))
					b.ReportAllocs()
					b.ResetTimer()
					for i := 0; i < b.N; i++ {
						decoded, err = dec.DecodeAll(encoded, decoded[:0])
						if err != nil {
							b.Error(err)
						}
					}
					b.ReportMetric(100*float64(len(encoded))/float64(len(raw)), "pct")
				})
			}
		})
		return nil
	})
}

func BenchmarkDecoder_DecodeAllFilesP(b *testing.B) {
	filepath.Walk("../testdata/", func(path string, info os.FileInfo, err error) error {
		if info.IsDir() || info.Size() < 100 {
			return nil
		}
		b.Run(filepath.Base(path), func(b *testing.B) {
			raw, err := os.ReadFile(path)
			if err != nil {
				b.Error(err)
			}
			for i := SpeedFastest; i <= SpeedBestCompression; i++ {
				if testing.Short() && i > SpeedFastest {
					break
				}
				b.Run(i.String(), func(b *testing.B) {
					enc, err := NewWriter(nil, WithEncoderLevel(i), WithSingleSegment(true))
					if err != nil {
						b.Error(err)
					}
					encoded := enc.EncodeAll(raw, nil)
					if err != nil {
						b.Error(err)
					}
					dec, err := NewReader(nil, WithDecoderConcurrency(0))
					if err != nil {
						b.Error(err)
					}
					raw, err := dec.DecodeAll(encoded, nil)
					if err != nil {
						b.Error(err)
					}

					b.SetBytes(int64(len(raw)))
					b.ReportAllocs()
					b.ResetTimer()
					b.RunParallel(func(pb *testing.PB) {
						buf := make([]byte, cap(raw))
						var err error
						for pb.Next() {
							buf, err = dec.DecodeAll(encoded, buf[:0])
							if err != nil {
								b.Error(err)
							}
						}
					})
					b.ReportMetric(100*float64(len(encoded))/float64(len(raw)), "pct")
				})
			}
		})
		return nil
	})
}

func BenchmarkDecoder_DecodeAllParallel(b *testing.B) {
	zr := testCreateZipReader("testdata/benchdecoder.zip", b)
	dec, err := NewReader(nil, WithDecoderConcurrency(runtime.GOMAXPROCS(0)))
	if err != nil {
		b.Fatal(err)
		return
	}
	defer dec.Close()
	for _, tt := range zr.File {
		if !strings.HasSuffix(tt.Name, ".zst") {
			continue
		}
		b.Run(tt.Name, func(b *testing.B) {
			r, err := tt.Open()
			if err != nil {
				b.Fatal(err)
			}
			defer r.Close()
			in, err := io.ReadAll(r)
			if err != nil {
				b.Fatal(err)
			}
			got, err := dec.DecodeAll(in, nil)
			if err != nil {
				b.Fatal(err)
			}
			b.SetBytes(int64(len(got)))
			b.ReportAllocs()
			b.ResetTimer()
			b.RunParallel(func(pb *testing.PB) {
				got := make([]byte, cap(got))
				for pb.Next() {
					_, err = dec.DecodeAll(in, got[:0])
					if err != nil {
						b.Fatal(err)
					}
				}
			})
			b.ReportMetric(100*float64(len(in))/float64(len(got)), "pct")
		})
	}
}

func benchmarkDecoderWithFile(path string, b *testing.B) {
	_, err := os.Stat(path)
	if err != nil {
		if os.IsNotExist(err) {
			b.Skipf("Missing %s", path)
			return
		}
		b.Fatal(err)
	}

	data, err := os.ReadFile(path)
	if err != nil {
		b.Fatal(err)
	}
	dec, err := NewReader(bytes.NewBuffer(data), WithDecoderLowmem(false), WithDecoderConcurrency(1))
	if err != nil {
		b.Fatal(err)
	}
	n, err := io.Copy(io.Discard, dec)
	if err != nil {
		b.Fatal(err)
	}

	b.Run("multithreaded-writer", func(b *testing.B) {
		dec, err := NewReader(nil, WithDecoderLowmem(true))
		if err != nil {
			b.Fatal(err)
		}
		b.SetBytes(n)
		b.ReportAllocs()
		b.ResetTimer()
		for i := 0; i < b.N; i++ {
			err = dec.Reset(bytes.NewBuffer(data))
			if err != nil {
				b.Fatal(err)
			}
			_, err := io.CopyN(io.Discard, dec, n)
			if err != nil {
				b.Fatal(err)
			}
		}
	})

	b.Run("multithreaded-writer-himem", func(b *testing.B) {
		dec, err := NewReader(nil, WithDecoderLowmem(false))
		if err != nil {
			b.Fatal(err)
		}

		b.SetBytes(n)
		b.ReportAllocs()
		b.ResetTimer()
		for i := 0; i < b.N; i++ {
			err = dec.Reset(bytes.NewBuffer(data))
			if err != nil {
				b.Fatal(err)
			}
			_, err := io.CopyN(io.Discard, dec, n)
			if err != nil {
				b.Fatal(err)
			}
		}
	})

	b.Run("singlethreaded-writer", func(b *testing.B) {
		dec, err := NewReader(nil, WithDecoderConcurrency(1), WithDecoderLowmem(true))
		if err != nil {
			b.Fatal(err)
		}

		b.SetBytes(n)
		b.ReportAllocs()
		b.ResetTimer()
		for i := 0; i < b.N; i++ {
			err = dec.Reset(bytes.NewBuffer(data))
			if err != nil {
				b.Fatal(err)
			}
			_, err := io.CopyN(io.Discard, dec, n)
			if err != nil {
				b.Fatal(err)
			}
		}
	})

	b.Run("singlethreaded-writerto", func(b *testing.B) {
		dec, err := NewReader(nil, WithDecoderConcurrency(1), WithDecoderLowmem(true))
		if err != nil {
			b.Fatal(err)
		}

		b.SetBytes(n)
		b.ReportAllocs()
		b.ResetTimer()
		for i := 0; i < b.N; i++ {
			err = dec.Reset(bytes.NewBuffer(data))
			if err != nil {
				b.Fatal(err)
			}
			// io.Copy will use io.WriterTo
			_, err := io.Copy(io.Discard, dec)
			if err != nil {
				b.Fatal(err)
			}
		}
	})
	b.Run("singlethreaded-himem", func(b *testing.B) {
		dec, err := NewReader(nil, WithDecoderConcurrency(1), WithDecoderLowmem(false))
		if err != nil {
			b.Fatal(err)
		}

		b.SetBytes(n)
		b.ReportAllocs()
		b.ResetTimer()
		for i := 0; i < b.N; i++ {
			err = dec.Reset(bytes.NewBuffer(data))
			if err != nil {
				b.Fatal(err)
			}
			// io.Copy will use io.WriterTo
			_, err := io.Copy(io.Discard, dec)
			if err != nil {
				b.Fatal(err)
			}
		}
	})
}

func BenchmarkDecoderSilesia(b *testing.B) {
	benchmarkDecoderWithFile("testdata/silesia.tar.zst", b)
}

// TestSilesiaCLIDecode decodes the encodings of Silesia made outside this
// package by the zstd CLI, among them one of several concatenated frames,
// with DecodeAll and with the Reader using one goroutine and the default
// number.
func TestSilesiaCLIDecode(t *testing.T) {
	want := silesiatest.Tar(t)
	files := silesiatest.ZstdFiles()
	if len(files) == 0 {
		t.Skip("No testdata/silesia.tar*.zst; run testdata/fetch_silesia.sh -cli")
	}
	dec, err := NewReader(nil, WithDecoderConcurrency(1))
	if err != nil {
		t.Fatal(err)
	}
	defer dec.Close()
	for _, f := range files {
		comp, err := os.ReadFile(f)
		if err != nil {
			t.Fatal(err)
		}
		t.Run(filepath.Base(f), func(t *testing.T) {
			got, err := dec.DecodeAll(comp, make([]byte, 0, len(want)))
			if err != nil {
				t.Fatal("DecodeAll:", err)
			}
			if !bytes.Equal(got, want) {
				t.Fatal("DecodeAll: output differs from silesia.tar")
			}
			for _, conc := range []int{1, 0} {
				r, err := NewReader(bytes.NewReader(comp), WithDecoderConcurrency(conc))
				if err != nil {
					t.Fatal(err)
				}
				got, err := io.ReadAll(r)
				r.Close()
				if err != nil {
					t.Fatalf("Reader, concurrency %d: %v", conc, err)
				}
				if !bytes.Equal(got, want) {
					t.Fatalf("Reader, concurrency %d: output differs from silesia.tar", conc)
				}
			}
		})
	}
}

// BenchmarkSilesia encodes testdata/silesia.tar at each level and decodes
// the result, then decodes the C CLI's encodings in testdata/silesia.tar*.zst.
func BenchmarkSilesia(b *testing.B) {
	in := silesiatest.Tar(b)
	dec, err := NewReader(nil, WithDecoderConcurrency(1))
	if err != nil {
		b.Fatal(err)
	}
	defer dec.Close()
	dst := make([]byte, 0, len(in))
	decode := func(name string, comp []byte) {
		b.Run("decode/"+name, func(b *testing.B) {
			b.SetBytes(int64(len(in)))
			b.ReportAllocs()
			for i := 0; i < b.N; i++ {
				if _, err := dec.DecodeAll(comp, dst[:0]); err != nil {
					b.Fatal(err)
				}
			}
		})
	}
	for level := SpeedFastest; level < speedLast; level++ {
		enc, err := NewWriter(nil, WithEncoderLevel(level), WithEncoderConcurrency(1))
		if err != nil {
			b.Fatal(err)
		}
		var comp []byte
		b.Run("encode/"+level.String(), func(b *testing.B) {
			b.SetBytes(int64(len(in)))
			b.ReportAllocs()
			for i := 0; i < b.N; i++ {
				comp = enc.EncodeAll(in, comp[:0])
			}
		})
		if comp == nil {
			// The encode benchmark was filtered out.
			comp = enc.EncodeAll(in, nil)
		}
		enc.Close()
		decode(level.String(), comp)
	}
	for _, f := range silesiatest.ZstdFiles() {
		comp, err := os.ReadFile(f)
		if err != nil {
			b.Fatal(err)
		}
		decode(filepath.Base(f), comp)
	}
}

// BenchmarkCorpus decodes the files in the directory named by ZSTD_CORPUS,
// such as the real-world corpora at https://klauspost.com/files/compress/.
// NAME.zst is decoded as it is; any other file is first encoded here at
// SpeedDefault. DecodeAll runs on one goroutine into a preallocated buffer
// (skipped for outputs over 1 GiB); the Reader runs with one goroutine and
// with the default number, writing to io.Discard.
func BenchmarkCorpus(b *testing.B) {
	dir := os.Getenv("ZSTD_CORPUS")
	if dir == "" {
		b.Skip("ZSTD_CORPUS not set")
	}
	ents, err := os.ReadDir(dir)
	if err != nil {
		b.Fatal(err)
	}
	opts := []DOption{WithDecoderMaxWindow(1 << 31), WithDecoderMaxMemory(1 << 40)}
	for _, e := range ents {
		if e.IsDir() {
			continue
		}
		name := e.Name()
		comp, err := os.ReadFile(filepath.Join(dir, name))
		if err != nil {
			b.Fatal(err)
		}
		if !strings.HasSuffix(name, ".zst") {
			enc, err := NewWriter(nil)
			if err != nil {
				b.Fatal(err)
			}
			comp = enc.EncodeAll(comp, nil)
			enc.Close()
			name += ".go.zst"
		}
		r, err := NewReader(bytes.NewReader(comp), opts...)
		if err != nil {
			b.Fatal(err)
		}
		n, err := io.Copy(io.Discard, r)
		r.Close()
		if err != nil {
			b.Fatal(name, err)
		}
		b.Run(name, func(b *testing.B) {
			if n <= 1<<30 {
				b.Run("DecodeAll", func(b *testing.B) {
					dec, err := NewReader(nil, append(opts, WithDecoderConcurrency(1))...)
					if err != nil {
						b.Fatal(err)
					}
					defer dec.Close()
					dst := make([]byte, 0, n)
					b.SetBytes(n)
					b.ReportAllocs()
					b.ResetTimer()
					for i := 0; i < b.N; i++ {
						if _, err := dec.DecodeAll(comp, dst[:0]); err != nil {
							b.Fatal(err)
						}
					}
				})
			}
			for _, c := range []struct {
				name string
				conc int
			}{{"Reader", 1}, {"Reader-concurrent", 0}} {
				b.Run(c.name, func(b *testing.B) {
					r, err := NewReader(nil, append(opts, WithDecoderConcurrency(c.conc))...)
					if err != nil {
						b.Fatal(err)
					}
					defer r.Close()
					b.SetBytes(n)
					b.ReportAllocs()
					b.ResetTimer()
					for i := 0; i < b.N; i++ {
						if err := r.Reset(bytes.NewReader(comp)); err != nil {
							b.Fatal(err)
						}
						if _, err := io.Copy(io.Discard, r); err != nil {
							b.Fatal(err)
						}
					}
				})
			}
		})
	}
}

func BenchmarkDecoderEnwik9(b *testing.B) {
	benchmarkDecoderWithFile("testdata/enwik9.zst", b)
}

func BenchmarkDecoderWithCustomFiles(b *testing.B) {
	const info = "To run benchmark on custom .zst files, please place your files in subdirectory 'testdata/benchmark-custom'.\nEach file is tested in a separate benchmark, thus it is possible to select files with the standard command 'go test -bench BenchmarkDecoderWithCustomFiles/<pattern>."

	const subdir = "testdata/benchmark-custom"

	if _, err := os.Stat(subdir); os.IsNotExist(err) {
		b.Skip(info)
	}

	files, err := filepath.Glob(filepath.Join(subdir, "*.zst"))
	if err != nil {
		b.Error(err)
		return
	}

	if len(files) == 0 {
		b.Skip(info)
	}

	for _, path := range files {
		name := filepath.Base(path)
		b.Run(name, func(b *testing.B) { benchmarkDecoderWithFile(path, b) })
	}
}

// BenchmarkDecodeFramesConcurrently re-encodes up to 256 MiB of each custom
// file as independent 8 MiB frames and decodes them as a stream.
func BenchmarkDecodeFramesConcurrently(b *testing.B) {
	files, _ := filepath.Glob("testdata/benchmark-custom/*.zst")
	if len(files) == 0 {
		b.Skip("place .zst files in testdata/benchmark-custom")
	}
	const frameSize = 8 << 20
	for _, path := range files {
		f, err := os.Open(path)
		if err != nil {
			b.Fatal(err)
		}
		dec, err := NewReader(f)
		if err != nil {
			b.Fatal(err)
		}
		in, err := io.ReadAll(io.LimitReader(dec, 256<<20))
		dec.Close()
		f.Close()
		if err != nil {
			b.Fatal(err)
		}
		for _, level := range []EncoderLevel{SpeedDefault, SpeedBestCompression} {
			enc, err := NewWriter(nil, WithEncoderLevel(level), WithEncoderConcurrency(1))
			if err != nil {
				b.Fatal(err)
			}
			var stream []byte
			for chunk := range slices.Chunk(in, frameSize) {
				stream = enc.EncodeAll(chunk, stream)
			}
			enc.Close()
			for _, mode := range []struct {
				name string
				opts []DOption
			}{
				{"sync", []DOption{WithDecoderConcurrency(1)}},
				{"stream", []DOption{WithDecoderConcurrency(0)}},
				{"frames", []DOption{WithDecoderConcurrency(0), WithDecodeFramesConcurrently(frameSize)}},
			} {
				b.Run(filepath.Base(path)+"/"+level.String()+"/"+mode.name, func(b *testing.B) {
					if mode.name != "sync" && runtime.GOMAXPROCS(0) == 1 {
						b.Skip("decodes synchronously with GOMAXPROCS=1")
					}
					dec, err := NewReader(nil, mode.opts...)
					if err != nil {
						b.Fatal(err)
					}
					defer dec.Close()
					b.SetBytes(int64(len(in)))
					b.ReportAllocs()
					for b.Loop() {
						if err := dec.Reset(bytes.NewReader(stream)); err != nil {
							b.Fatal(err)
						}
						n, err := io.Copy(io.Discard, dec)
						if err != nil || n != int64(len(in)) {
							b.Fatal(n, err)
						}
					}
				})
			}
		}
	}
}

func testDecoderDecodeAll(t *testing.T, fn string, dec *Decoder) {
	zr := testCreateZipReader(fn, t)
	var want = make(map[string][]byte)
	for _, tt := range zr.File {
		if strings.HasSuffix(tt.Name, ".zst") {
			continue
		}
		r, err := tt.Open()
		if err != nil {
			t.Fatal(err)
			return
		}
		want[tt.Name+".zst"], _ = io.ReadAll(r)
	}
	var wg sync.WaitGroup
	for i, tt := range zr.File {
		if !strings.HasSuffix(tt.Name, ".zst") || (testing.Short() && i > 20) {
			continue
		}
		wg.Add(1)
		t.Run("DecodeAll-"+tt.Name, func(t *testing.T) {
			defer wg.Done()
			t.Parallel()
			r, err := tt.Open()
			if err != nil {
				t.Fatal(err)
			}
			in, err := io.ReadAll(r)
			if err != nil {
				t.Fatal(err)
			}
			in = guard.Input(t, in)
			wantB := want[tt.Name]
			// Exactly the output's size, so writes past it fault.
			got, err := dec.DecodeAll(in, guard.Output(t, len(wantB))[:0])
			if err != nil || !bytes.Equal(got, wantB) {
				t.Fatalf("exact capacity: %v, output equal: %v", err, bytes.Equal(got, wantB))
			}
			// make a buffer that is too small.
			got, err = dec.DecodeAll(in, make([]byte, 10, 200))
			if err != nil {
				t.Error(err)
			}
			if len(got) < 10 {
				t.Fatal("didn't get input back")
			}
			got = got[10:]
			if !bytes.Equal(wantB, got) {
				if len(wantB)+len(got) < 1000 {
					t.Logf(" got: %v\nwant: %v", got, wantB)
				} else {
					fileName, _ := filepath.Abs(filepath.Join("testdata", t.Name()+"-want.bin"))
					_ = os.MkdirAll(filepath.Dir(fileName), os.ModePerm)
					err := os.WriteFile(fileName, wantB, os.ModePerm)
					t.Log("Wrote file", fileName, err)

					fileName, _ = filepath.Abs(filepath.Join("testdata", t.Name()+"-got.bin"))
					_ = os.MkdirAll(filepath.Dir(fileName), os.ModePerm)
					err = os.WriteFile(fileName, got, os.ModePerm)
					t.Log("Wrote file", fileName, err)
				}
				t.Logf("Length, want: %d, got: %d", len(wantB), len(got))
				t.Error("Output mismatch")
				return
			}
			t.Log(len(got), "bytes returned, matches input, ok!")
		})
	}
	go func() {
		wg.Wait()
		dec.Close()
	}()
}

func testDecoderDecodeAllError(t *testing.T, fn string, dec *Decoder, errMap map[string]string) {
	zr := testCreateZipReader(fn, t)

	var wg sync.WaitGroup
	for _, tt := range zr.File {
		if !strings.HasSuffix(tt.Name, ".zst") {
			continue
		}
		wg.Add(1)
		t.Run(tt.Name, func(t *testing.T) {
			defer wg.Done()
			r, err := tt.Open()
			if err != nil {
				t.Fatal(err)
			}
			in, err := io.ReadAll(r)
			if err != nil {
				t.Fatal(err)
			}
			in = guard.Input(t, in)
			// make a buffer that is small.
			got, err := dec.DecodeAll(in, make([]byte, 0, 20))
			if err == nil {
				t.Error("Did not get expected error, got", len(got), "bytes")
				return
			}
			t.Log(err)
			if errMap[tt.Name] == "" {
				t.Error("cannot check error")
			} else {
				want := errMap[tt.Name]
				if want != err.Error() {
					if want == ErrFrameSizeMismatch.Error() && err == ErrDecoderSizeExceeded {
						return
					}
					if want == ErrWindowSizeExceeded.Error() && err == ErrDecoderSizeExceeded {
						return
					}
					t.Errorf("error mismatch, prev run got %s, now got %s", want, err.Error())
				}
				return
			}
		})
	}
	go func() {
		wg.Wait()
		dec.Close()
	}()
}

// Test our predefined tables are correct.
// We don't predefine them, since this also tests our transformations.
// Reference from here: https://github.com/facebook/zstd/blob/ededcfca57366461021c922720878c81a5854a0a/lib/decompress/zstd_decompress_block.c#L234
func TestPredefTables(t *testing.T) {
	initPredefined()
	x := func(nextState uint16, nbAddBits, nbBits uint8, baseVal uint32) decSymbol {
		return newDecSymbol(nbBits, nbAddBits, nextState, baseVal)
	}
	for i := range fsePredef[:] {
		var want []decSymbol
		switch tableIndex(i) {
		case tableLiteralLengths:
			want = []decSymbol{
				/* nextState, nbAddBits, nbBits, baseVal */
				x(0, 0, 4, 0), x(16, 0, 4, 0),
				x(32, 0, 5, 1), x(0, 0, 5, 3),
				x(0, 0, 5, 4), x(0, 0, 5, 6),
				x(0, 0, 5, 7), x(0, 0, 5, 9),
				x(0, 0, 5, 10), x(0, 0, 5, 12),
				x(0, 0, 6, 14), x(0, 1, 5, 16),
				x(0, 1, 5, 20), x(0, 1, 5, 22),
				x(0, 2, 5, 28), x(0, 3, 5, 32),
				x(0, 4, 5, 48), x(32, 6, 5, 64),
				x(0, 7, 5, 128), x(0, 8, 6, 256),
				x(0, 10, 6, 1024), x(0, 12, 6, 4096),
				x(32, 0, 4, 0), x(0, 0, 4, 1),
				x(0, 0, 5, 2), x(32, 0, 5, 4),
				x(0, 0, 5, 5), x(32, 0, 5, 7),
				x(0, 0, 5, 8), x(32, 0, 5, 10),
				x(0, 0, 5, 11), x(0, 0, 6, 13),
				x(32, 1, 5, 16), x(0, 1, 5, 18),
				x(32, 1, 5, 22), x(0, 2, 5, 24),
				x(32, 3, 5, 32), x(0, 3, 5, 40),
				x(0, 6, 4, 64), x(16, 6, 4, 64),
				x(32, 7, 5, 128), x(0, 9, 6, 512),
				x(0, 11, 6, 2048), x(48, 0, 4, 0),
				x(16, 0, 4, 1), x(32, 0, 5, 2),
				x(32, 0, 5, 3), x(32, 0, 5, 5),
				x(32, 0, 5, 6), x(32, 0, 5, 8),
				x(32, 0, 5, 9), x(32, 0, 5, 11),
				x(32, 0, 5, 12), x(0, 0, 6, 15),
				x(32, 1, 5, 18), x(32, 1, 5, 20),
				x(32, 2, 5, 24), x(32, 2, 5, 28),
				x(32, 3, 5, 40), x(32, 4, 5, 48),
				x(0, 16, 6, 65536), x(0, 15, 6, 32768),
				x(0, 14, 6, 16384), x(0, 13, 6, 8192),
			}
		case tableOffsets:
			want = []decSymbol{
				/* nextState, nbAddBits, nbBits, baseVal */
				x(0, 0, 5, 0), x(0, 6, 4, 61),
				x(0, 9, 5, 509), x(0, 15, 5, 32765),
				x(0, 21, 5, 2097149), x(0, 3, 5, 5),
				x(0, 7, 4, 125), x(0, 12, 5, 4093),
				x(0, 18, 5, 262141), x(0, 23, 5, 8388605),
				x(0, 5, 5, 29), x(0, 8, 4, 253),
				x(0, 14, 5, 16381), x(0, 20, 5, 1048573),
				x(0, 2, 5, 1), x(16, 7, 4, 125),
				x(0, 11, 5, 2045), x(0, 17, 5, 131069),
				x(0, 22, 5, 4194301), x(0, 4, 5, 13),
				x(16, 8, 4, 253), x(0, 13, 5, 8189),
				x(0, 19, 5, 524285), x(0, 1, 5, 1),
				x(16, 6, 4, 61), x(0, 10, 5, 1021),
				x(0, 16, 5, 65533), x(0, 28, 5, 268435453),
				x(0, 27, 5, 134217725), x(0, 26, 5, 67108861),
				x(0, 25, 5, 33554429), x(0, 24, 5, 16777213),
			}
		case tableMatchLengths:
			want = []decSymbol{
				/* nextState, nbAddBits, nbBits, baseVal */
				x(0, 0, 6, 3), x(0, 0, 4, 4),
				x(32, 0, 5, 5), x(0, 0, 5, 6),
				x(0, 0, 5, 8), x(0, 0, 5, 9),
				x(0, 0, 5, 11), x(0, 0, 6, 13),
				x(0, 0, 6, 16), x(0, 0, 6, 19),
				x(0, 0, 6, 22), x(0, 0, 6, 25),
				x(0, 0, 6, 28), x(0, 0, 6, 31),
				x(0, 0, 6, 34), x(0, 1, 6, 37),
				x(0, 1, 6, 41), x(0, 2, 6, 47),
				x(0, 3, 6, 59), x(0, 4, 6, 83),
				x(0, 7, 6, 131), x(0, 9, 6, 515),
				x(16, 0, 4, 4), x(0, 0, 4, 5),
				x(32, 0, 5, 6), x(0, 0, 5, 7),
				x(32, 0, 5, 9), x(0, 0, 5, 10),
				x(0, 0, 6, 12), x(0, 0, 6, 15),
				x(0, 0, 6, 18), x(0, 0, 6, 21),
				x(0, 0, 6, 24), x(0, 0, 6, 27),
				x(0, 0, 6, 30), x(0, 0, 6, 33),
				x(0, 1, 6, 35), x(0, 1, 6, 39),
				x(0, 2, 6, 43), x(0, 3, 6, 51),
				x(0, 4, 6, 67), x(0, 5, 6, 99),
				x(0, 8, 6, 259), x(32, 0, 4, 4),
				x(48, 0, 4, 4), x(16, 0, 4, 5),
				x(32, 0, 5, 7), x(32, 0, 5, 8),
				x(32, 0, 5, 10), x(32, 0, 5, 11),
				x(0, 0, 6, 14), x(0, 0, 6, 17),
				x(0, 0, 6, 20), x(0, 0, 6, 23),
				x(0, 0, 6, 26), x(0, 0, 6, 29),
				x(0, 0, 6, 32), x(0, 16, 6, 65539),
				x(0, 15, 6, 32771), x(0, 14, 6, 16387),
				x(0, 13, 6, 8195), x(0, 12, 6, 4099),
				x(0, 11, 6, 2051), x(0, 10, 6, 1027),
			}
		}
		pre := fsePredef[i]
		got := pre.dt[:1<<pre.actualTableLog]
		if !reflect.DeepEqual(got, want) {
			t.Logf("want: %v", want)
			t.Logf("got : %v", got)
			t.Errorf("Predefined table %d incorrect, len(got) = %d, len(want) = %d", i, len(got), len(want))
		}
	}
}

func TestResetNil(t *testing.T) {
	dec, err := NewReader(nil)
	if err != nil {
		t.Fatal(err)
	}
	defer dec.Close()

	_, err = io.ReadAll(dec)
	if err != ErrDecoderNilInput {
		t.Fatalf("Expected ErrDecoderNilInput when decoding from a nil reader, got %v", err)
	}

	emptyZstdBlob := []byte{40, 181, 47, 253, 32, 0, 1, 0, 0}

	dec.Reset(bytes.NewBuffer(emptyZstdBlob))

	result, err := io.ReadAll(dec)
	if err != nil && err != io.EOF {
		t.Fatal(err)
	}
	if len(result) != 0 {
		t.Fatalf("Expected to read 0 bytes, actually read %d", len(result))
	}

	dec.Reset(nil)

	_, err = io.ReadAll(dec)
	if err != ErrDecoderNilInput {
		t.Fatalf("Expected ErrDecoderNilInput when decoding from a nil reader, got %v", err)
	}

	dec.Reset(bytes.NewBuffer(emptyZstdBlob))

	result, err = io.ReadAll(dec)
	if err != nil && err != io.EOF {
		t.Fatal(err)
	}
	if len(result) != 0 {
		t.Fatalf("Expected to read 0 bytes, actually read %d", len(result))
	}
}

func TestDecoderResetNilReleasesStreamReader(t *testing.T) {
	payload := bytes.Repeat([]byte("payload"), 64*1024)
	payloadRand := make([]byte, 1<<20)
	rand.New(rand.NewSource(1)).Read(payloadRand)
	enc, err := NewWriter(nil)
	if err != nil {
		t.Fatal(err)
	}
	compressed := enc.EncodeAll(payload, nil)
	compressedRand := enc.EncodeAll(payloadRand, nil)
	enc.Close()

	tests := []struct {
		name       string
		opts       []DOption
		payload    []byte
		compressed []byte
	}{
		{"async", []DOption{WithDecoderConcurrency(2)}, payload, compressed},
		{"sync", []DOption{WithDecoderConcurrency(1)}, payload, compressed},
		{"frames", []DOption{WithDecoderConcurrency(2), WithDecodeFramesConcurrently(1 << 20)}, payload, compressed},
		{"frames fall-back", []DOption{WithDecoderConcurrency(2), WithDecodeFramesConcurrently(64 << 10)}, payloadRand, compressedRand},
	}
	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			dec, err := NewReader(nil, tc.opts...)
			if err != nil {
				t.Fatal(err)
			}
			defer dec.Close()

			var ref weak.Pointer[streamSource]
			func() {
				src := &streamSource{bytes.NewReader(tc.compressed)}
				ref = weak.Make(src)
				if err := dec.Reset(src); err != nil {
					t.Fatal(err)
				}
				if _, err := io.ReadFull(dec, make([]byte, 1)); err != nil {
					t.Fatal(err)
				}
			}()

			if err := dec.Reset(nil); err != nil {
				t.Fatal(err)
			}
			for range 20 {
				runtime.GC()
			}
			if ref.Value() != nil {
				t.Fatal("previous stream reader still reachable after Reset(nil)")
			}

			if err := dec.Reset(bytes.NewReader(tc.compressed)); err != nil {
				t.Fatal(err)
			}
			got, err := io.ReadAll(dec)
			if err != nil {
				t.Fatal(err)
			}
			if !bytes.Equal(got, tc.payload) {
				t.Fatalf("got %d bytes after Reset(nil), want %d", len(got), len(tc.payload))
			}
		})
	}
}

type streamSource struct{ io.Reader }

func TestIgnoreChecksum(t *testing.T) {
	// zstd file containing text "compress\n" and has an xxhash checksum
	zstdBlob := []byte{0x28, 0xb5, 0x2f, 0xfd, 0x24, 0x09, 0x49, 0x00, 0x00, 'C', 'o', 'm', 'p', 'r', 'e', 's', 's', '\n', 0x79, 0x6e, 0xe0, 0xd2}

	// replace letter 'c' with 'C', so decoding should fail.
	zstdBlob[9] = 'C'

	{
		// Check if the file is indeed incorrect
		dec, err := NewReader(nil)
		if err != nil {
			t.Fatal(err)
		}
		defer dec.Close()

		dec.Reset(bytes.NewBuffer(zstdBlob))

		_, err = io.ReadAll(dec)
		if err == nil {
			t.Fatal("Expected decoding error")
		}

		if !errors.Is(err, ErrCRCMismatch) {
			t.Fatalf("Expected checksum error, got '%s'", err)
		}
	}

	{
		// Ignore CRC error and decompress the content
		dec, err := NewReader(nil, IgnoreChecksum(true))
		if err != nil {
			t.Fatal(err)
		}
		defer dec.Close()

		dec.Reset(bytes.NewBuffer(zstdBlob))

		res, err := io.ReadAll(dec)
		if err != nil {
			t.Fatalf("Unexpected error: '%s'", err)
		}

		want := []byte{'C', 'o', 'm', 'p', 'r', 'e', 's', 's', '\n'}
		if !bytes.Equal(res, want) {
			t.Logf("want: %s", want)
			t.Logf("got:  %s", res)
			t.Fatalf("Wrong output")
		}
	}
}

func timeout(after time.Duration) (cancel func()) {
	if isRaceTest {
		return func() {}
	}
	c := time.After(after)
	cc := make(chan struct{})
	go func() {
		select {
		case <-cc:
			return
		case <-c:
			buf := make([]byte, 1<<20)
			stacklen := runtime.Stack(buf, true)
			log.Printf("=== Timeout, assuming deadlock ===\n*** goroutine dump...\n%s\n*** end\n", string(buf[:stacklen]))
			os.Exit(2)
		}
	}()
	return func() {
		close(cc)
	}
}

// A destination prefix is not part of the decoded-size limit.
func TestDecodeAllPrefixWithMaxMemory(t *testing.T) {
	const maxMemory = 1024
	prefix := bytes.Repeat([]byte("p"), 2*maxMemory)
	enc, err := NewWriter(nil, WithZeroFrames(true), WithSingleSegment(true))
	if err != nil {
		t.Fatal(err)
	}
	defer enc.Close()
	for _, limitToCap := range []bool{false, true} {
		for _, tt := range []struct {
			name   string
			size   int
			frames int
		}{
			{"empty", 0, 1},
			{"single", 256, 1},
			{"concatenated", 512, 2},
		} {
			t.Run(fmt.Sprintf("cap=%v/%s", limitToCap, tt.name), func(t *testing.T) {
				dec, err := NewReader(nil, WithDecoderMaxMemory(maxMemory), WithDecodeAllCapLimit(limitToCap), WithDecoderConcurrency(1))
				if err != nil {
					t.Fatal(err)
				}
				defer dec.Close()
				input := bytes.Repeat([]byte("abcd"), tt.size/4)
				compressed := bytes.Repeat(enc.EncodeAll(input, nil), tt.frames)
				dst := make([]byte, len(prefix), len(prefix)+2*maxMemory)
				copy(dst, prefix)
				got, err := dec.DecodeAll(compressed, dst)
				if err != nil {
					t.Fatalf("DecodeAll error = %v", err)
				}
				want := append(append([]byte(nil), prefix...), bytes.Repeat(input, tt.frames)...)
				if !bytes.Equal(got, want) {
					t.Fatal("decoded output does not match prefix and payload")
				}
			})
		}
	}
}

func TestWithDecodeAllCapLimit(t *testing.T) {
	var encs []*Encoder
	var decs []*Decoder
	addEnc := func(e *Encoder, _ error) {
		encs = append(encs, e)
	}
	addDec := func(d *Decoder, _ error) {
		decs = append(decs, d)
	}
	addEnc(NewWriter(nil, WithZeroFrames(true), WithWindowSize(4<<10)))
	addEnc(NewWriter(nil, WithEncoderConcurrency(1), WithWindowSize(4<<10)))
	addEnc(NewWriter(nil, WithZeroFrames(false), WithWindowSize(4<<10)))
	addEnc(NewWriter(nil, WithWindowSize(128<<10)))
	addDec(NewReader(nil, WithDecodeAllCapLimit(true)))
	addDec(NewReader(nil, WithDecodeAllCapLimit(true), WithDecoderConcurrency(1)))
	addDec(NewReader(nil, WithDecodeAllCapLimit(true), WithDecoderLowmem(true)))
	addDec(NewReader(nil, WithDecodeAllCapLimit(true), WithDecoderMaxWindow(128<<10)))
	addDec(NewReader(nil, WithDecodeAllCapLimit(true), WithDecoderMaxMemory(1<<20)))
	for sz := 0; sz < 1<<20; sz = (sz + 1) * 2 {
		sz := sz
		t.Run(strconv.Itoa(sz), func(t *testing.T) {
			t.Parallel()
			for ei, enc := range encs {
				for di, dec := range decs {
					t.Run(fmt.Sprintf("e%d:d%d", ei, di), func(t *testing.T) {
						encoded := enc.EncodeAll(make([]byte, sz), nil)
						for i := sz - 1; i < sz+1; i++ {
							if i < 0 {
								continue
							}
							const existinglen = 5
							got, err := dec.DecodeAll(encoded, make([]byte, existinglen, i+existinglen))
							if i < sz {
								if err != ErrDecoderSizeExceeded {
									t.Errorf("cap: %d, want %v, got %v", i, ErrDecoderSizeExceeded, err)
								}
							} else {
								if err != nil {
									t.Errorf("cap: %d, want %v, got %v", i, nil, err)
									continue
								}
								if len(got) != existinglen+i {
									t.Errorf("cap: %d, want output size %d, got %d", i, existinglen+i, len(got))
								}
							}
						}
					})
				}
			}
		})
	}
}

func encodeUnknownSizeFrame(t testing.TB, src []byte, window int) []byte {
	t.Helper()
	var buf bytes.Buffer
	enc, err := NewWriter(&buf, WithEncoderConcurrency(1), WithWindowSize(window), WithEncoderCRC(false))
	if err != nil {
		t.Fatal(err)
	}
	if _, err := enc.Write(src); err != nil {
		t.Fatal(err)
	}
	if err := enc.Flush(); err != nil {
		t.Fatal(err)
	}
	if err := enc.Close(); err != nil {
		t.Fatal(err)
	}
	var header Header
	if err := header.Decode(buf.Bytes()); err != nil {
		t.Fatal(err)
	}
	if header.HasFCS {
		t.Fatal("encoder wrote a known frame size")
	}
	return buf.Bytes()
}

func TestWithDecodeAllCapLimitUnknownSize(t *testing.T) {
	raw := make([]byte, 300)
	rand.New(rand.NewSource(1)).Read(raw)
	seq := bytes.Repeat([]byte("abcd"), 75)
	tail := append(bytes.Clone(seq), []byte("0123456789XYZ")...)
	tests := []struct {
		name            string
		src, compressed []byte
	}{
		{name: "raw", src: raw},
		{name: "rle", src: bytes.Repeat([]byte("a"), 300)},
		{name: "sequences", src: seq},
		{name: "final-literals", src: tail},
		{name: "multiple-blocks", src: bytes.Repeat(seq, 12)},
		{name: "multiple-frames", src: bytes.Repeat(seq, 2), compressed: append(encodeUnknownSizeFrame(t, seq, 1024), encodeUnknownSizeFrame(t, seq, 1024)...)},
	}
	// A compressed block can contain raw literals and no sequences.
	literals := []byte("abcdefghijklmnopqrst")
	body := append([]byte{byte(len(literals) << 3)}, literals...)
	body = append(body, 0)
	blockHeader := uint32(len(body)<<3) | uint32(blockTypeCompressed)<<1 | 1
	compressed := (frameHeader{WindowSize: 1024}).appendTo(nil)
	compressed = append(compressed, byte(blockHeader), byte(blockHeader>>8), byte(blockHeader>>16))
	compressed = append(compressed, body...)
	tests = append(tests, struct {
		name            string
		src, compressed []byte
	}{"literal-only-compressed", literals, compressed})

	for _, mode := range []string{"one-pass", "generic", "two-pass"} {
		t.Run(mode, func(t *testing.T) {
			defer forceTwoPass(mode == "two-pass")()
			decodeSyncGoOnly = mode == "generic"
			defer func() { decodeSyncGoOnly = false }()
			dec, err := NewReader(nil, WithDecoderConcurrency(1), WithDecoderLowmem(true), WithDecodeAllCapLimit(true))
			if err != nil {
				t.Fatal(err)
			}
			defer dec.Close()
			for _, tt := range tests {
				t.Run(tt.name, func(t *testing.T) {
					comp := tt.compressed
					if comp == nil {
						comp = encodeUnknownSizeFrame(t, tt.src, 1024)
					}
					for _, prefixLen := range []int{0, 5} {
						for _, limit := range []int{0, 1, len(tt.src) - 1, len(tt.src), len(tt.src) + 17} {
							dst := make([]byte, prefixLen, prefixLen+limit)
							for i := range dst {
								dst[i] = 0xaa
							}
							got, err := dec.DecodeAll(comp, dst)
							if limit < len(tt.src) {
								if !errors.Is(err, ErrDecoderSizeExceeded) {
									t.Fatalf("prefix=%d limit=%d: got %v, want %v", prefixLen, limit, err, ErrDecoderSizeExceeded)
								}
							} else if err != nil || !bytes.Equal(got[prefixLen:], tt.src) {
								t.Fatalf("prefix=%d limit=%d: len=%d err=%v", prefixLen, limit, len(got), err)
							}
							if len(got) < prefixLen || len(got) > cap(dst) || cap(got) != cap(dst) || !bytes.Equal(got[:prefixLen], bytes.Repeat([]byte{0xaa}, prefixLen)) {
								t.Fatalf("prefix=%d limit=%d: output grew beyond dst or changed its prefix: len=%d cap=%d", prefixLen, limit, len(got), cap(got))
							}
						}
					}
				})
			}
		})
	}
}

func TestWithDecodeAllCapLimitBlockError(t *testing.T) {
	comp := encodeUnknownSizeFrame(t, bytes.Repeat([]byte("abcd"), 750), 4096)
	var header Header
	if err := header.Decode(comp); err != nil {
		t.Fatal(err)
	}
	// Declare a smaller window without changing the compressed block.
	bad := append((frameHeader{WindowSize: 1024}).appendTo(nil), comp[header.HeaderSize:]...)
	for _, mode := range []string{"one-pass", "generic", "two-pass"} {
		t.Run(mode, func(t *testing.T) {
			defer forceTwoPass(mode == "two-pass")()
			decodeSyncGoOnly = mode == "generic"
			defer func() { decodeSyncGoOnly = false }()
			dec, err := NewReader(nil, WithDecoderConcurrency(1), WithDecodeAllCapLimit(true))
			if err != nil {
				t.Fatal(err)
			}
			defer dec.Close()
			for _, prefix := range []int{0, 5} {
				for _, limit := range []int{100, 4096} {
					_, err := dec.DecodeAll(bad, make([]byte, prefix, prefix+limit))
					if err == nil || err.Error() != "output bigger than max block size (1024)" {
						t.Fatalf("prefix=%d limit=%d: got %v", prefix, limit, err)
					}
				}
			}
		})
	}
}

func TestDecoderResetWithOptions(t *testing.T) {
	dec, err := NewReader(nil, WithDecoderConcurrency(1), WithDecoderLowmem(true))
	if err != nil {
		t.Fatal(err)
	}
	defer dec.Close()

	// Test changing safe options
	t.Run("change-maxmemory", func(t *testing.T) {
		err := dec.ResetWithOptions(nil, WithDecoderMaxMemory(1<<20))
		if err != nil {
			t.Errorf("ResetWithOptions should allow changing maxMemory: %v", err)
		}
	})

	t.Run("change-maxwindow", func(t *testing.T) {
		err := dec.ResetWithOptions(nil, WithDecoderMaxWindow(1<<20))
		if err != nil {
			t.Errorf("ResetWithOptions should allow changing maxWindow: %v", err)
		}
	})

	t.Run("change-ignorechecksum", func(t *testing.T) {
		err := dec.ResetWithOptions(nil, IgnoreChecksum(true))
		if err != nil {
			t.Errorf("ResetWithOptions should allow changing ignoreChecksum: %v", err)
		}
	})

	// Test error when changing unsafe options
	t.Run("change-concurrency-error", func(t *testing.T) {
		err := dec.ResetWithOptions(nil, WithDecoderConcurrency(4))
		if err == nil {
			t.Error("ResetWithOptions should error when changing concurrency")
		}
	})

	t.Run("change-lowmem-error", func(t *testing.T) {
		err := dec.ResetWithOptions(nil, WithDecoderLowmem(false))
		if err == nil {
			t.Error("ResetWithOptions should error when changing lowmem")
		}
	})

	// Test same value is allowed
	t.Run("same-concurrency-ok", func(t *testing.T) {
		err := dec.ResetWithOptions(nil, WithDecoderConcurrency(1))
		if err != nil {
			t.Errorf("ResetWithOptions should allow same concurrency: %v", err)
		}
	})
}

func TestDecoderResetWithOptionsAppliesToDecodeAll(t *testing.T) {
	const limit = 1 << 20
	input := make([]byte, 2*limit)
	var compressed bytes.Buffer
	enc, err := NewWriter(&compressed,
		WithEncoderConcurrency(1),
		WithEncoderCRC(false),
		WithWindowSize(64<<10),
	)
	if err != nil {
		t.Fatal(err)
	}
	if _, err := enc.Write(input); err != nil {
		t.Fatal(err)
	}
	if err := enc.Close(); err != nil {
		t.Fatal(err)
	}
	var header Header
	if err := header.Decode(compressed.Bytes()); err != nil {
		t.Fatal(err)
	}
	if header.HasFCS {
		t.Fatal("encoder produced a frame with a content size")
	}

	t.Run("max-memory", func(t *testing.T) {
		dec, err := NewReader(nil, WithDecoderConcurrency(4))
		if err != nil {
			t.Fatal(err)
		}
		defer dec.Close()
		if err := dec.ResetWithOptions(nil, WithDecoderMaxMemory(limit)); err != nil {
			t.Fatal(err)
		}
		for range 4 {
			got, err := dec.DecodeAll(compressed.Bytes(), nil)
			if !errors.Is(err, ErrDecoderSizeExceeded) {
				t.Fatalf("got error %v, want %v", err, ErrDecoderSizeExceeded)
			}
			if len(got) > limit+maxCompressedBlockSize {
				t.Fatalf("got %d output bytes after a %d-byte limit was installed", len(got), limit)
			}
		}
	})

	t.Run("cap-limit", func(t *testing.T) {
		dec, err := NewReader(nil, WithDecoderConcurrency(4))
		if err != nil {
			t.Fatal(err)
		}
		defer dec.Close()
		if err := dec.ResetWithOptions(nil, WithDecodeAllCapLimit(true)); err != nil {
			t.Fatal(err)
		}
		for range 4 {
			got, err := dec.DecodeAll(compressed.Bytes(), make([]byte, 0, limit))
			if !errors.Is(err, ErrDecoderSizeExceeded) {
				t.Fatalf("got output=%d, error=%v; want %v", len(got), err, ErrDecoderSizeExceeded)
			}
			if len(got) > limit+maxCompressedBlockSize {
				t.Fatalf("got %d output bytes with a %d-byte destination cap", len(got), limit)
			}
		}
	})

	t.Run("checksum", func(t *testing.T) {
		compressed := []byte{0x28, 0xb5, 0x2f, 0xfd, 0x24, 0x09, 0x49, 0x00, 0x00, 'C', 'o', 'm', 'p', 'r', 'e', 's', 's', '\n', 0x79, 0x6e, 0xe0, 0xd2}
		var header Header
		if err := header.Decode(compressed); err != nil {
			t.Fatal(err)
		}
		if !header.HasCheckSum {
			t.Fatal("test frame has no checksum")
		}
		dec, err := NewReader(nil, WithDecoderConcurrency(4), IgnoreChecksum(true))
		if err != nil {
			t.Fatal(err)
		}
		defer dec.Close()
		got, err := dec.DecodeAll(compressed, nil)
		if err != nil {
			t.Fatalf("decoding with checksum ignored: %v", err)
		}
		if want := []byte("Compress\n"); !bytes.Equal(got, want) {
			t.Fatalf("got %q, want %q", got, want)
		}
		if err := dec.ResetWithOptions(nil, IgnoreChecksum(false)); err != nil {
			t.Fatal(err)
		}
		for range 4 {
			if _, err := dec.DecodeAll(compressed, nil); !errors.Is(err, ErrCRCMismatch) {
				t.Fatalf("got error %v, want %v", err, ErrCRCMismatch)
			}
		}
	})

	t.Run("options-before-error", func(t *testing.T) {
		dec, err := NewReader(nil, WithDecoderConcurrency(4))
		if err != nil {
			t.Fatal(err)
		}
		defer dec.Close()
		// Options preceding an error have historically remained applied.
		err = dec.ResetWithOptions(nil,
			WithDecoderMaxMemory(limit),
			WithDecoderConcurrency(5),
		)
		if err == nil {
			t.Fatal("expected concurrency change to fail")
		}
		got, err := dec.DecodeAll(compressed.Bytes(), nil)
		if !errors.Is(err, ErrDecoderSizeExceeded) {
			t.Fatalf("got error %v, want %v", err, ErrDecoderSizeExceeded)
		}
		if len(got) > limit+maxCompressedBlockSize {
			t.Fatalf("got %d output bytes after a %d-byte limit was installed", len(got), limit)
		}
	})
}

func TestDecoderResetWithOptionsAppliesToReusedAsyncStream(t *testing.T) {
	makeFrame := func(window byte) []byte {
		var compressed bytes.Buffer
		enc, err := NewWriter(&compressed,
			WithEncoderConcurrency(1),
			WithEncoderCRC(false),
			WithWindowSize(64<<10),
		)
		if err != nil {
			t.Fatal(err)
		}
		if _, err := enc.Write([]byte("small payload")); err != nil {
			t.Fatal(err)
		}
		if err := enc.Close(); err != nil {
			t.Fatal(err)
		}
		frame := bytes.Clone(compressed.Bytes())
		if len(frame) < 6 || frame[4]&(1<<5) != 0 {
			t.Fatalf("encoder produced unexpected frame header: %x", frame[:min(len(frame), 8)])
		}
		frame[5] = window
		return frame
	}

	smallWindowFrame := makeFrame(0x30) // 64 KiB
	largeWindowFrame := makeFrame(0x68) // 8 MiB
	var header Header
	if err := header.Decode(smallWindowFrame); err != nil {
		t.Fatal(err)
	}
	if header.SingleSegment || header.WindowSize != 64<<10 {
		t.Fatalf("got single-segment=%v, window=%d; want false, %d", header.SingleSegment, header.WindowSize, 64<<10)
	}
	if err := header.Decode(largeWindowFrame); err != nil {
		t.Fatal(err)
	}
	if header.SingleSegment || header.WindowSize != 8<<20 {
		t.Fatalf("got single-segment=%v, window=%d; want false, %d", header.SingleSegment, header.WindowSize, 8<<20)
	}
	dec, err := NewReader(bytes.NewReader(smallWindowFrame),
		WithDecoderConcurrency(2),
		WithDecodeBuffersBelow(0),
	)
	if err != nil {
		t.Fatal(err)
	}
	defer dec.Close()
	if _, err := io.ReadAll(dec); err != nil {
		t.Fatal(err)
	}
	if err := dec.ResetWithOptions(bytes.NewReader(largeWindowFrame), WithDecoderMaxMemory(1<<20)); err != nil {
		t.Fatal(err)
	}
	got, err := io.ReadAll(dec)
	if len(got) != 0 || !errors.Is(err, ErrWindowSizeExceeded) {
		t.Fatalf("got output=%q, error=%v; want no output and %v", got, err, ErrWindowSizeExceeded)
	}
}

func TestDecoderResetWithOptionsConcurrentDecodeAll(t *testing.T) {
	want := []byte("concurrent reset and decode")
	enc, err := NewWriter(nil)
	if err != nil {
		t.Fatal(err)
	}
	compressed := enc.EncodeAll(want, nil)
	enc.Close()

	dec, err := NewReader(nil, WithDecoderConcurrency(2))
	if err != nil {
		t.Fatal(err)
	}
	defer dec.Close()

	const iterations = 100
	start := make(chan struct{})
	var wg sync.WaitGroup
	for range 4 {
		wg.Go(func() {
			<-start
			for range iterations {
				got, err := dec.DecodeAll(compressed, nil)
				if err != nil {
					t.Errorf("DecodeAll: %v", err)
					return
				}
				if !bytes.Equal(got, want) {
					t.Errorf("got %q, want %q", got, want)
					return
				}
			}
		})
	}
	wg.Go(func() {
		<-start
		const id = 1
		for j := range iterations {
			var dictOption DOption
			if j%2 == 0 {
				dictOption = WithDecoderDictRaw(id, []byte("dictionary"))
			} else {
				dictOption = WithDecoderDictDelete(id)
			}
			if err := dec.ResetWithOptions(nil,
				IgnoreChecksum(j%2 == 0),
				WithDecoderMaxMemory(uint64(1+j%2)<<20),
				dictOption,
			); err != nil {
				t.Errorf("ResetWithOptions: %v", err)
				return
			}
		}
	})
	close(start)
	wg.Wait()
}

func TestDecoderResetWithOptionsAppliesToDictionaries(t *testing.T) {
	const dictID = 42
	dict := []byte("the source content used as a raw dictionary")
	want := []byte("the target content uses the raw dictionary")
	enc, err := NewWriter(nil, WithEncoderDictRaw(dictID, dict))
	if err != nil {
		t.Fatal(err)
	}
	compressed := enc.EncodeAll(want, nil)
	enc.Close()

	dec, err := NewReader(nil, WithDecoderConcurrency(4), WithDecoderDictRaw(dictID, dict))
	if err != nil {
		t.Fatal(err)
	}
	defer dec.Close()
	decode := func() {
		t.Helper()
		got, err := dec.DecodeAll(compressed, nil)
		if err != nil {
			t.Fatal(err)
		}
		if !bytes.Equal(got, want) {
			t.Fatalf("got %q, want %q", got, want)
		}
	}
	decode()
	if err := dec.ResetWithOptions(nil, WithDecoderDictDelete(dictID)); err != nil {
		t.Fatal(err)
	}
	for range 4 {
		if _, err := dec.DecodeAll(compressed, nil); !errors.Is(err, ErrUnknownDictionary) {
			t.Fatalf("got error %v, want %v", err, ErrUnknownDictionary)
		}
	}
	err = dec.ResetWithOptions(nil,
		WithDecoderDictRaw(dictID, dict),
		WithDecoderConcurrency(5),
	)
	if err == nil {
		t.Fatal("expected concurrency change to fail")
	}
	for range 4 {
		decode()
	}
}

func TestDecoderDictDelete(t *testing.T) {
	dictContent := []byte("test dictionary content for decompression testing purposes")

	dec, err := NewReader(nil, WithDecoderDictRaw(100, dictContent), WithDecoderDictRaw(200, dictContent))
	if err != nil {
		t.Fatal(err)
	}
	defer dec.Close()

	if dicts := dec.publishedOptions.Load().dicts; len(dicts) != 2 {
		t.Fatalf("expected 2 dicts, got %d", len(dicts))
	}

	// Delete specific dict
	err = dec.ResetWithOptions(nil, WithDecoderDictDelete(100))
	if err != nil {
		t.Fatal(err)
	}
	dicts := dec.publishedOptions.Load().dicts
	if len(dicts) != 1 {
		t.Errorf("expected 1 dict after delete, got %d", len(dicts))
	}
	if _, ok := dicts[200]; !ok {
		t.Error("dict 200 should still exist")
	}

	// Add another dict
	err = dec.ResetWithOptions(nil, WithDecoderDictRaw(300, dictContent))
	if err != nil {
		t.Fatal(err)
	}
	if dicts := dec.publishedOptions.Load().dicts; len(dicts) != 2 {
		t.Errorf("expected 2 dicts after add, got %d", len(dicts))
	}

	// Delete all dicts with no arguments
	err = dec.ResetWithOptions(nil, WithDecoderDictDelete())
	if err != nil {
		t.Fatal(err)
	}
	if dicts := dec.publishedOptions.Load().dicts; len(dicts) != 0 {
		t.Errorf("expected 0 dicts after delete all, got %d", len(dicts))
	}
}

func TestDecoderDictDeleteMultiple(t *testing.T) {
	dictContent := []byte("test dictionary content")

	dec, err := NewReader(nil,
		WithDecoderDictRaw(100, dictContent),
		WithDecoderDictRaw(200, dictContent),
		WithDecoderDictRaw(300, dictContent))
	if err != nil {
		t.Fatal(err)
	}
	defer dec.Close()

	if dicts := dec.publishedOptions.Load().dicts; len(dicts) != 3 {
		t.Fatalf("expected 3 dicts, got %d", len(dicts))
	}

	// Delete multiple dicts in one call
	err = dec.ResetWithOptions(nil, WithDecoderDictDelete(100, 300))
	if err != nil {
		t.Fatal(err)
	}
	dicts := dec.publishedOptions.Load().dicts
	if len(dicts) != 1 {
		t.Errorf("expected 1 dict after delete, got %d", len(dicts))
	}
	if _, ok := dicts[200]; !ok {
		t.Error("dict 200 should still exist")
	}
}

// TestDecoderBufferShortcutFallsBackToStreaming covers #1206. A Reader over a
// source with Bytes and Len shorter than WithDecodeBuffersBelow is decoded in
// memory, where WithDecoderMaxMemory caps the total decoded size; a Reader is
// documented with the streaming contract, where the option caps the window.
// When the in-memory decode exceeds the cap, Reset must fall back to streaming
// so the Reader behaves the same as over a plain io.Reader.
func TestDecoderBufferShortcutFallsBackToStreaming(t *testing.T) {
	// 4 MiB of zeros with a 64 KiB window compresses to a few hundred bytes,
	// far below the buffers-below threshold, and streams back within a
	// 1 MiB window cap while exceeding a 1 MiB total-size cap.
	input := make([]byte, 4<<20)
	var buf bytes.Buffer
	enc, err := NewWriter(&buf, WithWindowSize(64<<10), WithEncoderCRC(false))
	if err != nil {
		t.Fatal(err)
	}
	if _, err := enc.Write(input); err != nil {
		t.Fatal(err)
	}
	if err := enc.Close(); err != nil {
		t.Fatal(err)
	}
	compressed := buf.Bytes()
	if len(compressed) >= 128<<10 {
		t.Fatalf("compressed input is %d bytes, not below the buffers-below threshold", len(compressed))
	}
	const limit = 1 << 20

	// In-memory decoding is documented to cap the total decoded size.
	dec, err := NewReader(nil, WithDecoderMaxMemory(limit))
	if err != nil {
		t.Fatal(err)
	}
	if _, err := dec.DecodeAll(compressed, nil); !errors.Is(err, ErrDecoderSizeExceeded) {
		t.Fatalf("DecodeAll: got %v, want %v", err, ErrDecoderSizeExceeded)
	}
	dec.Close()

	// A Reader must succeed regardless of whether the source takes the
	// in-memory shortcut.
	for _, tc := range []struct {
		name string
		r    io.Reader
	}{
		{"bytes.Buffer (shortcut)", bytes.NewBuffer(compressed)},
		{"plain reader (streaming)", struct{ io.Reader }{bytes.NewReader(compressed)}},
	} {
		t.Run(tc.name, func(t *testing.T) {
			dec, err := NewReader(tc.r, WithDecoderMaxMemory(limit))
			if err != nil {
				t.Fatal(err)
			}
			defer dec.Close()
			got, err := io.ReadAll(dec)
			if err != nil {
				t.Fatalf("read: %v", err)
			}
			if !bytes.Equal(got, input) {
				t.Fatalf("output mismatch: got %d bytes, want %d", len(got), len(input))
			}
		})
	}
}

// TestDecoderResetConsumesBuffer checks that a *bytes.Buffer is drained once
// the stream is read, on each decode path of Reset.
func TestDecoderResetConsumesBuffer(t *testing.T) {
	input := make([]byte, 4<<20)
	enc, err := NewWriter(nil, WithWindowSize(64<<10))
	if err != nil {
		t.Fatal(err)
	}
	compressed := enc.EncodeAll(input, nil)
	for _, tc := range []struct {
		name string
		opts []DOption
	}{
		{"in-memory", nil},
		{"stream", []DOption{WithDecodeBuffersBelow(0)}},
		// The output exceeds the in-memory limit, so Reset streams instead.
		{"fallback", []DOption{WithDecoderMaxMemory(1 << 20)}},
	} {
		t.Run(tc.name, func(t *testing.T) {
			src := bytes.NewBuffer(compressed)
			dec, err := NewReader(src, tc.opts...)
			if err != nil {
				t.Fatal(err)
			}
			defer dec.Close()
			got, err := io.ReadAll(dec)
			if err != nil || !bytes.Equal(got, input) {
				t.Fatalf("got %d bytes, %v; want %d bytes", len(got), err, len(input))
			}
			if src.Len() != 0 {
				t.Fatalf("source has %d unread bytes", src.Len())
			}
		})
	}
}

// TestDecoderExecuteErrorNoOutput checks that a block whose sequences fail to
// execute produces no output. The concurrent decoder used to return the block
// decoder's output from an earlier stream before the error.
func TestDecoderExecuteErrorNoOutput(t *testing.T) {
	// One compressed block: 3 literals, then a match at offset 1000.
	bad := []byte{
		0x28, 0xb5, 0x2f, 0xfd, 0x60, 0xeb, 0x02, 0x65, 0x00, 0x00, 0x18,
		0x61, 0x62, 0x63, 0x01, 0x54, 0x03, 0x09, 0x2d, 0xe5, 0xd7, 0x07,
	}
	var input bytes.Buffer
	for i := 0; input.Len() < 1<<20; i++ {
		fmt.Fprintf(&input, "record %d\n", i)
	}
	enc, err := NewWriter(nil)
	if err != nil {
		t.Fatal(err)
	}
	good := enc.EncodeAll(input.Bytes(), nil)
	for _, concurrent := range []int{1, 4} {
		for _, writeTo := range []bool{false, true} {
			t.Run(fmt.Sprintf("concurrent=%d,writeTo=%v", concurrent, writeTo), func(t *testing.T) {
				dec, err := NewReader(bytes.NewReader(good), WithDecoderConcurrency(concurrent))
				if err != nil {
					t.Fatal(err)
				}
				defer dec.Close()
				got, err := io.ReadAll(dec)
				if err != nil || !bytes.Equal(got, input.Bytes()) {
					t.Fatalf("got %d bytes, %v; want %d bytes", len(got), err, input.Len())
				}
				if err := dec.Reset(bytes.NewReader(bad)); err != nil {
					t.Fatal(err)
				}
				if writeTo {
					var buf bytes.Buffer
					_, err = dec.WriteTo(&buf)
					got = buf.Bytes()
				} else {
					got, err = io.ReadAll(dec)
				}
				if err == nil || len(got) != 0 {
					t.Fatalf("got %d bytes, %v; want no output and an error", len(got), err)
				}
			})
		}
	}
}

// TestStreamRingWraps streams frames long enough to wrap the decoder's
// history ring many times, so matches start in the previous lap and continue
// into the current one. "mixed" has back-references at random distances up
// to a window; "far" repeats a random chunk of 15/16 of the window, which can
// only compress through matches at nearly the full window distance, so its
// compressed size shows those matches are in the frame. "raw+rle" alternates
// raw and RLE blocks, which the encoder does not produce on its own. Each
// configuration uses one decoder, Reset for every stream, so the ring is
// reused across frames with different windows, including two such frames in
// one stream. Output must match the input for the synchronous and the
// concurrent decoder, both memory modes and both read paths.
func TestStreamRingWraps(t *testing.T) {
	rng := rand.New(rand.NewSource(1))
	const size = 6 << 20
	mixed := func(window int) []byte {
		input := make([]byte, 0, size)
		for len(input) < size {
			n := 16 + rng.Intn(512)
			if len(input) > 1024 && rng.Intn(3) > 0 {
				// Copy from up to a window back.
				back := 1 + rng.Intn(min(window, len(input)))
				start := len(input) - back
				for i := range n {
					input = append(input, input[start+i])
				}
				continue
			}
			for range n {
				input = append(input, byte('a'+rng.Intn(8)))
			}
		}
		return input
	}
	far := func(window int) []byte {
		chunk := make([]byte, window-window/16)
		rng.Read(chunk)
		return bytes.Repeat(chunk, size/len(chunk)+1)
	}
	type stream struct {
		name        string
		comp, input []byte
	}
	var streams []stream
	for _, window := range []int{MinWindowSize, 64 << 10, 1 << 20} {
		for _, kind := range []string{"mixed", "far"} {
			input := mixed(window)
			if kind == "far" {
				input = far(window)
			}
			enc, err := NewWriter(nil, WithWindowSize(window), WithEncoderConcurrency(1))
			if err != nil {
				t.Fatal(err)
			}
			comp := enc.EncodeAll(input, nil)
			enc.Close()
			if kind == "far" {
				// Random bytes only compress through the repeats, which are
				// all at the chunk's distance.
				t.Logf("window=%d: far input compressed to %.1f%%", window, 100*float64(len(comp))/float64(len(input)))
				if len(comp) > len(input)/2 {
					t.Fatalf("window=%d: %d random bytes repeated compressed to %d; expected window-distance matches", window, len(input), len(comp))
				}
			}
			streams = append(streams, stream{fmt.Sprintf("window=%d/%s", window, kind), comp, input})
		}
	}

	// A 64 KiB-window frame of alternating raw and RLE blocks.
	var rawRLE, rawRLEWant []byte
	rawRLE = append(rawRLE, 0x28, 0xb5, 0x2f, 0xfd, 0x00, 6<<3) // magic, no FCS, 64 KiB window
	for i := 0; len(rawRLEWant) < 4<<20; i++ {
		raw := make([]byte, 1+rng.Intn(32<<10))
		rng.Read(raw)
		rawRLE = append(rawRLE, testBlockHeader(len(raw), blockTypeRaw, false)...)
		rawRLE = append(rawRLE, raw...)
		n := 1 + rng.Intn(60<<10)
		rawRLE = append(rawRLE, testBlockHeader(n, blockTypeRLE, len(rawRLEWant)+len(raw)+n >= 4<<20)...)
		rawRLE = append(rawRLE, byte(i))
		rawRLEWant = append(append(rawRLEWant, raw...), bytes.Repeat([]byte{byte(i)}, n)...)
	}
	streams = append(streams, stream{"window=65536/raw+rle", rawRLE, rawRLEWant})

	// Two frames with different windows in one stream.
	a, b := streams[5], streams[2] // window=1048576/far, window=65536/mixed
	streams = append(streams, stream{"two-frames",
		append(append([]byte(nil), a.comp...), b.comp...),
		append(append([]byte(nil), a.input...), b.input...)})

	// twopass=true sends every synchronous block through the two-pass path,
	// whatever the architecture or data, so the ring is tested with it too.
	for _, twoPass := range []bool{false, true} {
		restore := func() {}
		if twoPass {
			restore = forceTwoPass(true)
		}
		for _, concurrent := range []int{1, 4} {
			for _, lowMem := range []bool{true, false} {
				for _, viaRead := range []bool{false, true} {
					dec, err := NewReader(nil, WithDecoderConcurrency(concurrent), WithDecoderLowmem(lowMem))
					if err != nil {
						t.Fatal(err)
					}
					for _, s := range streams {
						t.Run(fmt.Sprintf("twopass=%v/conc=%d/lowmem=%v/read=%v/%s", twoPass, concurrent, lowMem, viaRead, s.name), func(t *testing.T) {
							if err := dec.Reset(bytes.NewReader(s.comp)); err != nil {
								t.Fatal(err)
							}
							var got []byte
							if !viaRead {
								var buf bytes.Buffer
								_, err = dec.WriteTo(&buf)
								got = buf.Bytes()
							} else {
								got, err = io.ReadAll(struct{ io.Reader }{dec})
							}
							if err != nil {
								t.Fatal(err)
							}
							if !bytes.Equal(got, s.input) {
								t.Fatalf("output mismatch: got %d bytes, want %d", len(got), len(s.input))
							}
						})
					}
					dec.Close()
				}
			}
		}
		restore()
	}
}

// TestDecodeAllChecksumPerBlock checks DecodeAll's frame checksum, which is
// accumulated block by block, over multi-block frames appended to empty and
// non-empty destinations: a valid frame decodes, a wrong checksum is
// reported unless checksums are ignored.
func TestDecodeAllChecksumPerBlock(t *testing.T) {
	rng := rand.New(rand.NewSource(1))
	input := make([]byte, 1<<20)
	for i := range input {
		input[i] = byte('a' + rng.Intn(4))
	}
	enc, err := NewWriter(nil, WithEncoderCRC(true))
	if err != nil {
		t.Fatal(err)
	}
	comp := enc.EncodeAll(input, nil)
	enc.Close()
	bad := append([]byte(nil), comp...)
	bad[len(bad)-1] ^= 0xff

	prefix := []byte("existing output")
	tests := []struct {
		name    string
		in      []byte
		dst     []byte
		ignore  bool
		wantErr error
	}{
		{"valid", comp, nil, false, nil},
		{"valid/prefix", comp, prefix, false, nil},
		{"bad checksum", bad, nil, false, ErrCRCMismatch},
		{"bad checksum/prefix", bad, prefix, false, ErrCRCMismatch},
		{"bad checksum/ignored", bad, prefix, true, nil},
	}
	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			dec, err := NewReader(nil, WithDecoderConcurrency(1), IgnoreChecksum(tt.ignore))
			if err != nil {
				t.Fatal(err)
			}
			defer dec.Close()
			dst := append([]byte(nil), tt.dst...)
			got, err := dec.DecodeAll(tt.in, dst)
			if !errors.Is(err, tt.wantErr) {
				t.Fatalf("got error %v, want %v", err, tt.wantErr)
			}
			if tt.wantErr != nil {
				return
			}
			if !bytes.Equal(got[:len(tt.dst)], tt.dst) || !bytes.Equal(got[len(tt.dst):], input) {
				t.Fatal("output mismatch")
			}
		})
	}
}

// TestDecodeAllExactCapacity decodes into a destination with exactly the
// room the frame needs, on both sequence paths: the output must land in the
// caller's buffer, not in a reallocated copy. The frame ends with matches
// 2 MiB back, far enough for the two-pass path to accept its last blocks.
func TestDecodeAllExactCapacity(t *testing.T) {
	rng := rand.New(rand.NewSource(1))
	input := make([]byte, 2<<20, 2<<20+512<<10)
	rng.Read(input)
	input = append(input, input[:512<<10]...)
	enc, err := NewWriter(nil, WithEncoderCRC(false), WithWindowSize(4<<20))
	if err != nil {
		t.Fatal(err)
	}
	comp := enc.EncodeAll(input, nil)
	enc.Close()

	prefix := []byte("existing output")
	// slack is the spare capacity past the output; at compressedBlockOverAlloc
	// the last block may use the extended copies, which must stay within cap.
	const guard = 256
	for _, twoPass := range []bool{false, true} {
		for _, pre := range [][]byte{nil, prefix} {
			for _, slack := range []int{0, compressedBlockOverAlloc - 1, compressedBlockOverAlloc} {
				t.Run(fmt.Sprintf("twopass=%v/prefix=%d/slack=%d", twoPass, len(pre), slack), func(t *testing.T) {
					defer forceTwoPass(twoPass)()
					dec, err := NewReader(nil, WithDecoderConcurrency(1))
					if err != nil {
						t.Fatal(err)
					}
					defer dec.Close()
					size := len(pre) + len(input) + slack
					backing := make([]byte, size+guard)
					for i := range backing[size:] {
						backing[size+i] = 0xa5
					}
					dst := append(backing[:0:size], pre...)
					got, err := dec.DecodeAll(comp, dst)
					if err != nil {
						t.Fatal(err)
					}
					if !bytes.Equal(got[:len(pre)], pre) || !bytes.Equal(got[len(pre):], input) {
						t.Fatal("output mismatch")
					}
					if &got[:1][0] != &backing[0] {
						t.Fatal("output was reallocated instead of using dst")
					}
					for i, b := range backing[size:] {
						if b != 0xa5 {
							t.Fatalf("wrote %d bytes past cap(dst)", i+1)
						}
					}
				})
			}
		}
	}
}

// TestDecoderTableLogLimits checks the accuracy log limits of sequence
// tables: offset tables may use up to log 8, the others up to log 9.
func TestDecoderTableLogLimits(t *testing.T) {
	// Two symbols with equal probability, at log 8 and log 9.
	const log8, log9 = "\x13\xf8\x0f", "\x14\xf0\x3f"
	// frame returns a raw block of 8 bytes, then a block with one sequence
	// without literals, with offset code 0 and match length code 0 from the
	// given tables. Initial states of 0 select symbol 0.
	frame := func(modes byte, tables, bits string) []byte {
		blk := "\x00\x01" + string(modes) + tables + bits
		hdr := string([]byte{byte(len(blk)<<3 | 5), 0, 0})
		return []byte("\x28\xb5\x2f\xfd\x00\x18\x40\x00\x00abcdefgh" + hdr + blk)
	}
	tests := []struct {
		name string
		in   []byte
		want string // empty when decoding must fail
	}{
		// Offsets in FSE mode, the others in RLE mode.
		{"offsets-log-8", frame(0x64, "\x00"+log8+"\x00", "\x00\x01"), "abcdefghefg"},
		{"offsets-log-9", frame(0x64, "\x00"+log9+"\x00", "\x00\x02"), ""},
		// Match lengths in FSE mode, the others in RLE mode.
		{"match-lengths-log-9", frame(0x58, "\x00\x00"+log9, "\x00\x02"), "abcdefghefg"},
	}
	for _, tt := range tests {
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

// TestDecodeAllContentSizeAlloc decodes frames that declare far more content
// than they hold. DecodeAll must fail without allocating the declared size,
// which on 32-bit platforms also overflowed an int.
func TestDecodeAllContentSizeAlloc(t *testing.T) {
	dec, err := NewReader(nil, WithDecoderConcurrency(1))
	if err != nil {
		t.Fatal(err)
	}
	defer dec.Close()
	for _, fcs := range []uint64{1 << 30, 1<<31 - 8, 60 << 30} {
		t.Run(strconv.FormatUint(fcs, 10), func(t *testing.T) {
			// Header with an 8-byte content size and a 1 KiB window,
			// followed by a last raw block of one byte.
			in := []byte{0x28, 0xb5, 0x2f, 0xfd, 0xc0, 0x00}
			in = binary.LittleEndian.AppendUint64(in, fcs)
			in = append(in, 0x09, 0x00, 0x00, 'a')
			got, err := dec.DecodeAll(in, nil)
			if err != ErrFrameSizeMismatch {
				t.Errorf("want %v, got %v", ErrFrameSizeMismatch, err)
			}
			if cap(got) > 1<<20 {
				t.Errorf("allocated %d bytes for a %d byte input", cap(got), len(in))
			}
		})
	}
}

// TestDecoderSingleSymbolTables decodes sequence tables that give one symbol
// the whole probability. The format allows them, and the reference decoder
// accepts them, though its encoder uses RLE mode instead.
func TestDecoderSingleSymbolTables(t *testing.T) {
	tests := []struct {
		name  string
		opts  []DOption
		frame string
		want  string
	}{
		// A raw block, then a block with three "\xf0\x03" tables, each symbol 0 with
		// probability 32 of 32: no literals, repeat offset 2 (4), match length 3.
		{"block", nil, "\x28\xb5\x2f\xfd\x00\x00\x20\x00\x00abcd\x5d\x00\x00\x00\x01\xa8\xf0\x03\xf0\x03\xf0\x03\x00\x80", "abcdabc"},
		// The same sequence from the tables of singleSymbolDict, in repeat mode.
		{"dict", []DOption{WithDecoderDicts(singleSymbolDict)}, "\x28\xb5\x2f\xfd\x03\x00\x01\x00\x00\x00\x2d\x00\x00\x00\x01\xfc\x00\x80", "AAA"},
	}
	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			for _, c := range []int{1, 4} {
				dec, err := NewReader(nil, append([]DOption{WithDecoderConcurrency(c)}, tt.opts...)...)
				if err != nil {
					t.Fatal(err)
				}
				got, err := dec.DecodeAll([]byte(tt.frame), nil)
				if err != nil || string(got) != tt.want {
					t.Errorf("DecodeAll, concurrency %d: got %q, %v, want %q", c, got, err, tt.want)
				}
				if err := dec.Reset(strings.NewReader(tt.frame)); err != nil {
					t.Fatal(err)
				}
				got, err = io.ReadAll(dec)
				if err != nil || string(got) != tt.want {
					t.Errorf("stream, concurrency %d: got %q, %v, want %q", c, got, err, tt.want)
				}
				dec.Close()
			}
		})
	}
}

// An Encoder or Decoder made inside a testing/synctest bubble must stay
// usable after the bubble ends: programs keep them for reuse, so the next
// user may be another bubble or none.

func synctestInput() []byte {
	return bytes.Repeat([]byte("synctest bubbles and zstd "), 1000)
}

func synctestCompressed(t *testing.T) (in, comp []byte) {
	t.Helper()
	in = synctestInput()
	enc, err := NewWriter(nil)
	if err != nil {
		t.Fatal(err)
	}
	defer enc.Close()
	return in, enc.EncodeAll(in, nil)
}

// waitForWaiters returns once n calls of Get wait on p. A Get waits on a
// Mutex, which synctest.Wait does not see as blocked, so this yields instead.
func waitForWaiters[T any](p *pool.Bounded[T], n int) {
	for p.Waiting() < n {
		runtime.Gosched()
	}
}

func TestSynctestDecoderOutlivesBubble(t *testing.T) {
	in := synctestInput()
	enc, err := NewWriter(nil)
	if err != nil {
		t.Fatal(err)
	}
	comp := enc.EncodeAll(in, nil)
	enc.Close()

	var dec *Decoder
	synctest.Test(t, func(t *testing.T) {
		var err error
		dec, err = NewReader(nil, WithDecoderConcurrency(2))
		if err != nil {
			t.Fatal(err)
		}
		got, err := dec.DecodeAll(comp, nil)
		if err != nil {
			t.Fatal(err)
		}
		if !bytes.Equal(got, in) {
			t.Fatal("decoded output differs inside the bubble")
		}
	})
	defer dec.Close()

	got, err := dec.DecodeAll(comp, nil)
	if err != nil {
		t.Fatal(err)
	}
	if !bytes.Equal(got, in) {
		t.Fatal("decoded output differs outside the bubble")
	}
	synctest.Test(t, func(t *testing.T) {
		got, err := dec.DecodeAll(comp, nil)
		if err != nil {
			t.Fatal(err)
		}
		if !bytes.Equal(got, in) {
			t.Fatal("decoded output differs in a second bubble")
		}
	})
}

// A Decoder made outside any bubble, as a package variable is, has its
// only block decoder busy outside. A DecodeAll inside a bubble waits for
// it and is woken by the holder outside. A wait on a sync.Cond would be
// a fatal error here: "semaphore wake of synctest goroutine from outside
// bubble".
func TestSynctestOutsideWakesBubbleWaiter(t *testing.T) {
	in, comp := synctestCompressed(t)
	dec, err := NewReader(nil, WithDecoderConcurrency(1))
	if err != nil {
		t.Fatal(err)
	}
	defer dec.Close()

	block, ok := dec.decoders.Get()
	if !ok {
		t.Fatal("no block decoder")
	}
	release := make(chan struct{})
	returned := make(chan struct{})
	go func() {
		<-release
		dec.decoders.Put(block)
		close(returned)
	}()
	synctest.Test(t, func(t *testing.T) {
		var finished atomic.Bool
		go func() {
			got, err := dec.DecodeAll(comp, nil)
			if err != nil {
				t.Error(err)
			} else if !bytes.Equal(got, in) {
				t.Error("decoded output differs")
			}
			finished.Store(true)
		}()
		waitForWaiters(dec.decoders, 1)
		close(release)
		for !finished.Load() {
			runtime.Gosched()
		}
	})
	<-returned
}

// With concurrency 1, DecodeAll calls wait while the one block decoder
// is in use, and all finish once it is given back.
func TestDecodeAllWaitsForBlockDecoder(t *testing.T) {
	in, comp := synctestCompressed(t)
	dec, err := NewReader(nil, WithDecoderConcurrency(1))
	if err != nil {
		t.Fatal(err)
	}
	defer dec.Close()

	block, ok := dec.decoders.Get()
	if !ok {
		t.Fatal("no block decoder")
	}
	const calls = 4
	var wg sync.WaitGroup
	var done atomic.Int32
	for range calls {
		wg.Go(func() {
			got, err := dec.DecodeAll(comp, nil)
			if err != nil {
				t.Error(err)
			} else if !bytes.Equal(got, in) {
				t.Error("decoded output differs")
			}
			done.Add(1)
		})
	}
	waitForWaiters(dec.decoders, calls)
	if n := done.Load(); n != 0 {
		t.Fatalf("%d DecodeAll calls finished while the block decoder was held", n)
	}
	dec.decoders.Put(block)
	wg.Wait()
	if n := done.Load(); n != calls {
		t.Fatalf("%d DecodeAll calls finished; want %d", n, calls)
	}
}

// A DecodeAll that waits when the Decoder is closed, or that starts
// after, returns ErrDecoderClosed.
func TestDecodeAllAfterClose(t *testing.T) {
	_, comp := synctestCompressed(t)
	dec, err := NewReader(nil, WithDecoderConcurrency(1))
	if err != nil {
		t.Fatal(err)
	}
	block, ok := dec.decoders.Get()
	if !ok {
		t.Fatal("no block decoder")
	}
	errc := make(chan error, 1)
	go func() {
		_, err := dec.DecodeAll(comp, nil)
		errc <- err
	}()
	waitForWaiters(dec.decoders, 1)
	dec.Close()
	if err := <-errc; err != ErrDecoderClosed {
		t.Fatalf("waiting DecodeAll: err %v; want ErrDecoderClosed", err)
	}
	dec.decoders.Put(block)
	if _, err := dec.DecodeAll(comp, nil); err != ErrDecoderClosed {
		t.Fatalf("DecodeAll after Close: err %v; want ErrDecoderClosed", err)
	}
	var zero Decoder
	if _, err := zero.DecodeAll(comp, nil); err != ErrDecoderClosed {
		t.Fatalf("DecodeAll on a zero Decoder: err %v; want ErrDecoderClosed", err)
	}
}

// A stream decoder with several goroutines runs inside a bubble and is
// closed there.
func TestSynctestStreamDecoder(t *testing.T) {
	in := synctestInput()
	enc, err := NewWriter(nil)
	if err != nil {
		t.Fatal(err)
	}
	comp := enc.EncodeAll(in, nil)
	enc.Close()

	synctest.Test(t, func(t *testing.T) {
		dec, err := NewReader(bytes.NewReader(comp), WithDecoderConcurrency(4))
		if err != nil {
			t.Fatal(err)
		}
		defer dec.Close()
		got, err := io.ReadAll(dec)
		if err != nil {
			t.Fatal(err)
		}
		if !bytes.Equal(got, in) {
			t.Fatal("decoded output differs")
		}
	})
}

// An async stream decoder reads a stream to its end inside a bubble and
// is reset and used again outside it.
func TestSynctestStreamDecoderOutlivesBubble(t *testing.T) {
	in, comp := synctestCompressed(t)
	var dec *Decoder
	synctest.Test(t, func(t *testing.T) {
		var err error
		dec, err = NewReader(nil, WithDecoderConcurrency(4))
		if err != nil {
			t.Fatal(err)
		}
		if err := dec.Reset(bytes.NewReader(comp)); err != nil {
			t.Fatal(err)
		}
		got, err := io.ReadAll(dec)
		if err != nil {
			t.Fatal(err)
		}
		if !bytes.Equal(got, in) {
			t.Fatal("decoded output differs inside the bubble")
		}
	})
	defer dec.Close()
	if err := dec.Reset(bytes.NewReader(comp)); err != nil {
		t.Fatal(err)
	}
	got, err := io.ReadAll(dec)
	if err != nil {
		t.Fatal(err)
	}
	if !bytes.Equal(got, in) {
		t.Fatal("decoded output differs outside the bubble")
	}
}

func TestSynctestFrameDecoderOutlivesBubble(t *testing.T) {
	in, _ := synctestCompressed(t)
	enc, err := NewWriter(nil, WithEncoderConcurrency(1))
	if err != nil {
		t.Fatal(err)
	}
	var comp []byte
	for chunk := range slices.Chunk(in, max(len(in)/8, 1)) {
		comp = enc.EncodeAll(chunk, comp)
	}
	enc.Close()
	decode := func(t *testing.T, dec *Decoder, where string) {
		t.Helper()
		if err := dec.Reset(bytes.NewReader(comp)); err != nil {
			t.Fatal(err)
		}
		got, err := io.ReadAll(dec)
		if err != nil {
			t.Fatal(err)
		}
		if !bytes.Equal(got, in) {
			t.Fatalf("decoded output differs %s the bubble", where)
		}
	}
	var dec *Decoder
	synctest.Test(t, func(t *testing.T) {
		var err error
		dec, err = NewReader(nil, WithDecoderConcurrency(4), WithDecodeFramesConcurrently(1<<20))
		if err != nil {
			t.Fatal(err)
		}
		decode(t, dec, "inside")
	})
	defer dec.Close()
	decode(t, dec, "outside")
}

func TestDecodeFramesConcurrently(t *testing.T) {
	in, err := os.ReadFile("../testdata/Mark.Twain-Tom.Sawyer.txt")
	if err != nil {
		t.Fatal(err)
	}
	for len(in) < 2<<20 {
		in = append(in, in...)
	}
	const limit = 256 << 10
	encAll, err := NewWriter(nil, WithEncoderConcurrency(1))
	if err != nil {
		t.Fatal(err)
	}
	defer encAll.Close()
	encNoCRC, err := NewWriter(nil, WithEncoderConcurrency(1), WithEncoderCRC(false))
	if err != nil {
		t.Fatal(err)
	}
	defer encNoCRC.Close()
	sized := func(dst []byte, n int) []byte { return encAll.EncodeAll(in[len(in)-n:], dst) }
	noCRC := func(dst []byte, n int) []byte { return encNoCRC.EncodeAll(in[:n], dst) }
	unsized := func(dst []byte, n int) []byte {
		var buf bytes.Buffer
		enc, err := NewWriter(&buf, WithEncoderConcurrency(1))
		if err != nil {
			t.Fatal(err)
		}
		// A flush before the end leaves the content size out of the header.
		if _, err := enc.Write(in[:n/2]); err != nil {
			t.Fatal(err)
		}
		if err := enc.Flush(); err != nil {
			t.Fatal(err)
		}
		if _, err := enc.Write(in[n/2 : n]); err != nil {
			t.Fatal(err)
		}
		if err := enc.Close(); err != nil {
			t.Fatal(err)
		}
		var h Header
		if err := h.Decode(buf.Bytes()); err != nil || h.HasFCS {
			t.Fatalf("frame has a content size: %v", err)
		}
		return append(dst, buf.Bytes()...)
	}
	skippable := func(dst []byte, n int) []byte {
		dst = binary.LittleEndian.AppendUint32(dst, 0x184D2A5f)
		dst = binary.LittleEndian.AppendUint32(dst, uint32(n))
		return append(dst, in[:n]...)
	}
	chunks := func(f func([]byte, int) []byte, size, n int) []byte {
		var dst []byte
		for range n {
			dst = f(dst, size)
		}
		return dst
	}
	join := func(parts ...[]byte) []byte { return slices.Concat(parts...) }
	many := chunks(sized, 100<<10, 20)
	small := sized(nil, 1000)

	tests := []struct {
		name    string
		stream  []byte
		wantErr bool
		wantOut []byte
	}{
		{name: "empty"},
		{name: "sized", stream: many},
		{name: "no-crc", stream: chunks(noCRC, 200<<10, 10)},
		{name: "empty-frames", stream: join(chunks(sized, 0, 5), many)},
		{name: "skippable", stream: join(skippable(nil, 10), many, skippable(nil, 0), many, skippable(nil, 100))},
		{name: "unsized", stream: chunks(unsized, 100<<10, 10)},
		{name: "unsized-large", stream: join(many, unsized(nil, limit+1), many)},
		{name: "sized-large", stream: join(many, sized(nil, limit+1), many)},
		{name: "truncated", stream: many[:len(many)-10], wantErr: true},
		{name: "truncated-header", stream: join(many, small[:6]), wantErr: true},
		{name: "truncated-skippable", stream: join(many, skippable(nil, 100)[:50]), wantErr: true},
		{name: "trailing-garbage", stream: join(many, []byte("garbage!")), wantErr: true},
		{name: "not-skippable", stream: join(many, []byte{0x60, 0x2a, 0x4d, 0x18, 0, 0, 0, 0}, many), wantErr: true},
		{name: "corrupt", stream: func() []byte {
			b := slices.Clone(many)
			b[len(b)/2] ^= 0x55
			return b
		}(), wantErr: true},
		{name: "corrupt-crc", stream: func() []byte {
			b := join(many, small, many)
			b[len(many)+len(small)-1] ^= 1
			return b
		}(), wantErr: true, wantOut: bytes.Repeat(in[len(in)-100<<10:], 20)},
	}
	serial, err := NewReader(nil, WithDecoderConcurrency(1))
	if err != nil {
		t.Fatal(err)
	}
	defer serial.Close()
	dec, err := NewReader(nil, WithDecoderConcurrency(4), WithDecodeFramesConcurrently(limit))
	if err != nil {
		t.Fatal(err)
	}
	defer dec.Close()
	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			if err := serial.Reset(bytes.NewReader(tt.stream)); err != nil {
				t.Fatal(err)
			}
			want, wantErr := io.ReadAll(serial)
			if (wantErr != nil) != tt.wantErr {
				t.Fatalf("serial decoder: got error %v, want error: %v", wantErr, tt.wantErr)
			}
			for _, writeTo := range []bool{false, true} {
				if err := dec.Reset(bytes.NewReader(tt.stream)); err != nil {
					t.Fatal(err)
				}
				var got []byte
				if writeTo {
					var buf bytes.Buffer
					_, err = dec.WriteTo(&buf)
					got = buf.Bytes()
				} else {
					got, err = io.ReadAll(struct{ io.Reader }{dec})
				}
				if (err != nil) != tt.wantErr {
					t.Fatalf("WriteTo %v: got error %v, want error: %v", writeTo, err, tt.wantErr)
				}
				if tt.wantOut != nil && !bytes.Equal(got, tt.wantOut) {
					t.Fatalf("WriteTo %v: got %d bytes, want exactly the %d bytes of the frames before the corrupt one", writeTo, len(got), len(tt.wantOut))
				}
				if !bytes.HasPrefix(want, got) || (err == nil && len(got) != len(want)) {
					t.Fatalf("WriteTo %v: output mismatch, got %d bytes, want %d", writeTo, len(got), len(want))
				}
			}
		})
	}

	// Which frames readParallelFrame hands to the stream decoder.
	dictOpts, err := NewReader(nil, WithDecoderDictRaw(77, in[:32<<10]))
	if err != nil {
		t.Fatal(err)
	}
	knownDicts := dictOpts.publishedOptions.Load().dicts
	dictOpts.Close()
	encDict77, err := NewWriter(nil, WithEncoderConcurrency(1), WithEncoderDictRaw(77, in[:32<<10]))
	if err != nil {
		t.Fatal(err)
	}
	dict77 := encDict77.EncodeAll(in[:1000], nil)
	encDict77.Close()
	for _, tc := range []struct {
		name      string
		frame     []byte
		maxWindow uint64
		dicts     map[uint32]*dict
		ok        bool
	}{
		{name: "sized", frame: sized(nil, 100<<10), ok: true},
		{name: "sized over limit", frame: sized(nil, limit+1)},
		{name: "unsized", frame: unsized(nil, 100<<10), ok: true},
		{name: "unsized over limit", frame: unsized(nil, limit+1)},
		{name: "unsized, flushed, within limit", frame: func() []byte {
			// Two compressed blocks and the empty last block that Close
			// writes after a Flush.
			var buf bytes.Buffer
			enc, err := NewWriter(&buf, WithEncoderConcurrency(1))
			if err != nil {
				t.Fatal(err)
			}
			for _, part := range [][]byte{in[:limit/2], in[limit/2 : limit]} {
				if _, err := enc.Write(part); err != nil {
					t.Fatal(err)
				}
				if err := enc.Flush(); err != nil {
					t.Fatal(err)
				}
			}
			if err := enc.Close(); err != nil {
				t.Fatal(err)
			}
			return buf.Bytes()
		}(), ok: true},
		{name: "window over maximum", frame: sized(nil, 100<<10), maxWindow: 64 << 10},
		{name: "known dictionary", frame: dict77, dicts: knownDicts, ok: true},
		{name: "unknown dictionary", frame: dict77},
	} {
		maxWindow := tc.maxWindow
		if maxWindow == 0 {
			maxWindow = MaxWindowSize
		}
		frame, _, ok, err := readParallelFrame(bytes.NewReader(tc.frame), nil, limit, maxWindow, tc.dicts)
		if err != nil || ok != tc.ok {
			t.Fatalf("readParallelFrame %s: ok %v, error %v; want ok %v", tc.name, ok, err, tc.ok)
		}
		if ok && !bytes.Equal(frame, tc.frame) {
			t.Fatalf("readParallelFrame %s: got %d bytes, want the %d-byte frame", tc.name, len(frame), len(tc.frame))
		}
	}

	// The buffers kept for reuse are dropped by Reset with a nil reader or
	// without the option.
	for _, reset := range []func() error{
		func() error { return dec.Reset(nil) },
		func() error { return dec.ResetWithOptions(bytes.NewReader(many), WithDecodeFramesConcurrently(0)) },
	} {
		if err := dec.ResetWithOptions(bytes.NewReader(many), WithDecodeFramesConcurrently(limit)); err != nil {
			t.Fatal(err)
		}
		if _, err := io.Copy(io.Discard, struct{ io.Reader }{dec}); err != nil {
			t.Fatal(err)
		}
		if len(dec.frameBufs.bufs) == 0 || len(dec.frameIn.bufs) == 0 {
			t.Fatal("no buffers kept after decoding frames")
		}
		if err := reset(); err != nil {
			t.Fatal(err)
		}
		if len(dec.frameBufs.bufs) != 0 || len(dec.frameIn.bufs) != 0 {
			t.Fatalf("kept %d decoded and %d compressed buffers after Reset", len(dec.frameBufs.bufs), len(dec.frameIn.bufs))
		}
	}
	if err := dec.ResetWithOptions(nil, WithDecodeFramesConcurrently(limit)); err != nil {
		t.Fatal(err)
	}

	// Frames are decoded concurrently: a second frame starts decoding while
	// the first waits for it.
	var mu sync.Mutex
	started, alone := 0, false
	both := make(chan struct{})
	frameDecodeHook = func() {
		mu.Lock()
		started++
		if started == 2 {
			close(both)
		}
		mu.Unlock()
		select {
		case <-both:
		case <-time.After(10 * time.Second):
			mu.Lock()
			alone = true
			mu.Unlock()
		}
	}
	if err := dec.Reset(bytes.NewReader(many)); err != nil {
		t.Fatal(err)
	}
	_, err = io.Copy(io.Discard, struct{ io.Reader }{dec})
	frameDecodeHook = nil
	if err != nil {
		t.Fatal(err)
	}
	if alone {
		t.Fatal("no two frames were decoded at the same time")
	}

	// Truncate a stream at every offset.
	short := join(sized(nil, 300), skippable(nil, 5), noCRC(nil, 200), sized(nil, 0), sized(nil, 300))
	for n := range len(short) {
		if err := serial.Reset(bytes.NewReader(short[:n])); err != nil {
			t.Fatal(err)
		}
		want, wantErr := io.ReadAll(serial)
		if err := dec.Reset(bytes.NewReader(short[:n])); err != nil {
			t.Fatal(err)
		}
		got, err := io.ReadAll(struct{ io.Reader }{dec})
		if (err != nil) != (wantErr != nil) || !bytes.HasPrefix(want, got) || (err == nil && len(got) != len(want)) {
			t.Fatalf("truncated to %d: got %d bytes, error %v; want %d bytes, error %v", n, len(got), err, len(want), wantErr)
		}
	}

	// Frames are decoded with the options of the stream: neither the cap limit
	// for DecodeAll nor a failed ResetWithOptions applies to them.
	unsizedStream := chunks(unsized, 100<<10, 10)
	capped, err := NewReader(bytes.NewReader(unsizedStream), WithDecoderConcurrency(4), WithDecodeAllCapLimit(true), WithDecodeFramesConcurrently(limit))
	if err != nil {
		t.Fatal(err)
	}
	head := make([]byte, 10)
	if _, err := io.ReadFull(capped, head); err != nil {
		t.Fatal(err)
	}
	if err := capped.ResetWithOptions(nil, WithDecoderMaxMemory(1024), WithDecoderConcurrency(1)); err == nil {
		t.Fatal("ResetWithOptions changed the concurrency")
	}
	rest, err := io.ReadAll(struct{ io.Reader }{capped})
	capped.Close()
	if err != nil || !bytes.Equal(slices.Concat(head, rest), slices.Repeat(in[:100<<10], 10)) {
		t.Fatalf("capped decoder: got %d bytes, error %v", len(head)+len(rest), err)
	}

	// Errors the stream decoder finds in a frame header or block header are
	// reported without waiting for more input.
	encDict, err := NewWriter(nil, WithEncoderConcurrency(1), WithEncoderDictRaw(77, in[:32<<10]))
	if err != nil {
		t.Fatal(err)
	}
	dictFrame := encDict.EncodeAll(in[:1000], nil)
	encDict.Close()
	var dictHeader, smallHeader Header
	if err := dictHeader.Decode(dictFrame); err != nil {
		t.Fatal(err)
	}
	if err := smallHeader.Decode(small); err != nil {
		t.Fatal(err)
	}
	blockHeader := func(bt blockType, size int) []byte {
		v := 1 | uint32(bt)<<1 | uint32(size)<<3
		return []byte{byte(v), byte(v >> 8), byte(v >> 16)}
	}
	for _, tc := range []struct {
		name string
		sent []byte
		want error
	}{
		{name: "unknown dictionary", sent: dictFrame, want: ErrUnknownDictionary},
		{name: "unknown dictionary, header only", sent: dictFrame[:dictHeader.HeaderSize], want: ErrUnknownDictionary},
		{name: "reserved descriptor bit", sent: []byte{0x28, 0xb5, 0x2f, 0xfd, 1 << 3}, want: ErrReservedFrameHeaderBit},
		{name: "oversized RLE block", sent: join(small[:smallHeader.HeaderSize], blockHeader(blockTypeRLE, 200<<10))},
		{name: "one-byte compressed block", sent: join(small[:smallHeader.HeaderSize], blockHeader(blockTypeCompressed, 1))},
	} {
		pr, pw := io.Pipe()
		go pw.Write(join(small, tc.sent))
		if err := dec.Reset(pr); err != nil {
			t.Fatal(err)
		}
		done := make(chan error, 1)
		go func() {
			_, err := io.Copy(io.Discard, struct{ io.Reader }{dec})
			done <- err
		}()
		select {
		case err := <-done:
			pw.Close()
			if err == nil || (tc.want != nil && !errors.Is(err, tc.want)) {
				t.Fatalf("%s: got error %v, want %v", tc.name, err, tc.want)
			}
		case <-time.After(10 * time.Second):
			// Let the copy finish before the decoder is closed.
			pw.Close()
			<-done
			t.Fatalf("%s: error not reported while input is pending", tc.name)
		}
	}

	// An error from the source that wraps an EOF is returned, not treated
	// as the end of the stream.
	errConn := fmt.Errorf("connection reset: %w", io.ErrUnexpectedEOF)
	if err := dec.Reset(&errOnceReader{r: bytes.NewReader(join(small, small[:len(small)/2])), err: errConn}); err != nil {
		t.Fatal(err)
	}
	if _, err := io.Copy(io.Discard, struct{ io.Reader }{dec}); err != errConn {
		t.Fatalf("wrapped EOF from the source: got %v, want %v", err, errConn)
	}

	// After a write error, WriteTo does not write the rest of the frame again.
	for _, opts := range [][]DOption{{WithDecoderConcurrency(4)}, {WithDecoderConcurrency(4), WithDecodeFramesConcurrently(limit)}} {
		wdec, err := NewReader(bytes.NewReader(many), opts...)
		if err != nil {
			t.Fatal(err)
		}
		w := &limitedWriter{n: 100}
		if _, err := wdec.WriteTo(w); err != errLimitedWriter {
			t.Fatalf("first WriteTo: got %v", err)
		}
		// A fresh writer, so a frame written again shows in n.
		var fresh bytes.Buffer
		n, err := wdec.WriteTo(&fresh)
		wdec.Close()
		if n != 0 || err != errLimitedWriter {
			t.Fatalf("second WriteTo: wrote %d bytes, error %v; want 0, %v", n, err, errLimitedWriter)
		}
	}

	// A read error is returned even if the source would go on.
	for _, cut := range [][2][]byte{
		{join(small, small[:len(small)/2]), small[len(small)/2:]},
		{join(small, skippable(nil, 100)[:50]), join(skippable(nil, 100)[50:], small)},
	} {
		if err := dec.Reset(&errOnceReader{r: bytes.NewReader(cut[0]), err: io.ErrUnexpectedEOF, then: bytes.NewReader(cut[1])}); err != nil {
			t.Fatal(err)
		}
		if _, err := io.Copy(io.Discard, struct{ io.Reader }{dec}); err != io.ErrUnexpectedEOF {
			t.Fatalf("read error, then more input: got %v, want %v", err, io.ErrUnexpectedEOF)
		}
	}

	// Reset and Close part-way through a stream.
	stream := join(many, many)
	for _, n := range []int{0, 1, 300 << 10, 1 << 20} {
		if err := dec.Reset(bytes.NewReader(stream)); err != nil {
			t.Fatal(err)
		}
		if _, err := io.ReadFull(dec, make([]byte, n)); err != nil {
			t.Fatal(err)
		}
	}
	d2, err := NewReader(bytes.NewReader(stream), WithDecoderConcurrency(4), WithDecodeFramesConcurrently(limit))
	if err != nil {
		t.Fatal(err)
	}
	if _, err := io.ReadFull(d2, make([]byte, 1<<20)); err != nil {
		t.Fatal(err)
	}
	d2.Close()
}

// errOnceReader reads r, then returns err once, then reads then, or
// returns io.EOF if then is nil.
type errOnceReader struct {
	r, then io.Reader
	err     error
}

func (e *errOnceReader) Read(p []byte) (int, error) {
	n, err := e.r.Read(p)
	if n > 0 || err != io.EOF {
		return n, err
	}
	if e.err != nil {
		err, e.err = e.err, nil
		return 0, err
	}
	if e.then != nil {
		e.r, e.then = e.then, nil
		return e.r.Read(p)
	}
	return 0, io.EOF
}

var errLimitedWriter = errors.New("writer full")

// limitedWriter accepts n bytes, then returns errLimitedWriter.
type limitedWriter struct{ n int }

func (w *limitedWriter) Write(p []byte) (int, error) {
	if len(p) <= w.n {
		w.n -= len(p)
		return len(p), nil
	}
	n := w.n
	w.n = 0
	return n, errLimitedWriter
}

// TestDecoderReadAfterValidationError checks that a rejected block never
// reaches Read or WriteTo, including after the error has already been returned.
func TestDecoderReadAfterValidationError(t *testing.T) {
	text, err := os.ReadFile("../testdata/gettysburg.txt")
	if err != nil {
		t.Fatal(err)
	}
	input := bytes.Repeat(text, 2)[:2048]
	for _, prefixSize := range []int{0, 1024} {
		var buf bytes.Buffer
		enc, err := NewWriter(&buf, WithEncoderConcurrency(1), WithEncoderCRC(true))
		if err != nil {
			t.Fatal(err)
		}
		enc.ResetContentSize(&buf, int64(len(input)))
		if prefixSize != 0 {
			if _, err := enc.Write(input[:prefixSize]); err != nil {
				t.Fatal(err)
			}
			if err := enc.Flush(); err != nil {
				t.Fatal(err)
			}
		}
		if _, err := enc.Write(input[prefixSize:]); err != nil {
			t.Fatal(err)
		}
		if err := enc.Close(); err != nil {
			t.Fatal(err)
		}
		var h Header
		if err := h.Decode(buf.Bytes()); err != nil {
			t.Fatal(err)
		}
		if !h.HasFCS || h.FrameContentSize != uint64(len(input)) || !h.HasCheckSum || h.FirstBlock.Last != (prefixSize == 0) {
			t.Fatalf("unexpected frame header: %+v", h)
		}
		for _, tt := range []struct {
			name string
			want error
		}{
			{"checksum", ErrCRCMismatch},
			{"short checksum", io.ErrUnexpectedEOF},
			{"size exceeded", ErrFrameSizeExceeded},
			{"size mismatch", ErrFrameSizeMismatch},
		} {
			bad := append([]byte(nil), buf.Bytes()...)
			switch tt.want {
			case ErrCRCMismatch:
				bad[len(bad)-1] ^= 1
			case io.ErrUnexpectedEOF:
				bad = bad[:len(bad)-1]
			case ErrFrameSizeExceeded:
				if prefixSize == 0 {
					// SingleSegment caps WindowSize to FCS; keep a non-single-segment header so
					// the block decodes before the FCS check runs.
					f := frameHeader{ContentSize: uint64(len(input) - 1), WindowSize: 64 << 10, Checksum: true}
					bad = append(f.appendTo(nil), bad[h.HeaderSize:]...)
				} else {
					binary.LittleEndian.PutUint16(bad[h.HeaderSize-2:], uint16(len(input)-256-1))
				}
			case ErrFrameSizeMismatch:
				binary.LittleEndian.PutUint16(bad[h.HeaderSize-2:], uint16(len(input)-256+1))
			}
			for _, mode := range []string{"sync", "async", "buffer"} {
				for _, writeTo := range []bool{false, true} {
					t.Run(fmt.Sprintf("%s/prefix=%d/%s/writeTo=%v", mode, prefixSize, tt.name, writeTo), func(t *testing.T) {
						concurrency := 1
						if mode == "async" {
							concurrency = 2
						}
						opts := []DOption{WithDecoderConcurrency(concurrency)}
						check := func(t *testing.T, opts ...DOption) {
							var r io.Reader = bytes.NewReader(bad)
							want := input[:prefixSize]
							if mode == "buffer" {
								buffered := bad
								if prefixSize != 0 {
									buffered = append(append([]byte(nil), buf.Bytes()...), bad...)
									want = append(append([]byte(nil), input...), want...)
								}
								r = bytes.NewBuffer(buffered)
							}
							checkValidationError(t, r, want, tt.want, writeTo, opts...)
						}
						if tt.want == io.ErrUnexpectedEOF {
							// IgnoreChecksum still has to consume the checksum bytes.
							for _, ignore := range []bool{false, true} {
								t.Run(fmt.Sprintf("ignoreCRC=%v", ignore), func(t *testing.T) {
									check(t, append(opts, IgnoreChecksum(ignore))...)
								})
							}
							return
						}
						check(t, opts...)
					})
				}
			}
		}
	}
}

func checkValidationError(t *testing.T, r io.Reader, wantPrefix []byte, wantErr error, writeTo bool, opts ...DOption) {
	t.Helper()
	dec, err := NewReader(r, opts...)
	if err != nil {
		t.Fatal(err)
	}
	defer dec.Close()
	var got []byte
	if writeTo {
		var out bytes.Buffer
		n, e := dec.WriteTo(&out)
		got, err = out.Bytes(), e
		if n != int64(len(got)) {
			t.Errorf("WriteTo count = %d, wrote %d", n, len(got))
		}
	} else {
		got, err = io.ReadAll(dec)
	}
	if err != wantErr || !bytes.Equal(got, wantPrefix) {
		t.Errorf("decoded %d bytes, %v; want %d valid bytes, %v", len(got), err, len(wantPrefix), wantErr)
	}
	for _, size := range []int{0, 1, 1024} {
		n, err := dec.Read(make([]byte, size))
		if n != 0 || err != wantErr {
			t.Errorf("Read(%d) after error = %d, %v; want 0, %v", size, n, err, wantErr)
		}
	}
	var out bytes.Buffer
	if n, err := dec.WriteTo(&out); n != 0 || out.Len() != 0 || err != wantErr {
		t.Errorf("WriteTo after error = %d (%d bytes written), %v; want 0, %v", n, out.Len(), err, wantErr)
	}
}

// Ultra wrote this frame with d0.dict. Its match length table description
// starts 3 bytes before the end of the block, which libzstd accepts.
func TestDecoderShortTableDescription(t *testing.T) {
	frame := []byte{
		0x28, 0xb5, 0x2f, 0xfd, 0x07, 0x00, 0x20, 0x84, 0x0b, 0x3f, 0xad, 0x00, 0x00,
		0x68, 0x59, 0xf2, 0x2e, 0x30, 0x31, 0x30, 0x30, 0x30, 0x30, 0x31, 0x31, 0x32, 0x32,
		0x05, 0x58, 0x01, 0x00, 0x70, 0x3e, 0x4d, 0x99, 0xbc, 0x0a, 0x00,
	}
	want := []byte("YYYYY\xf2\xf2\xf2\xf2\xf2.....00000111100001122")
	dicts := readDicts(t, testCreateZipReader("testdata/dict-tests-small.zip", t))
	dec, err := NewReader(nil, WithDecoderConcurrency(1), WithDecoderDicts(dicts...))
	if err != nil {
		t.Fatal(err)
	}
	defer dec.Close()
	got, err := dec.DecodeAll(frame, nil)
	if err != nil || !bytes.Equal(got, want) {
		t.Fatalf("DecodeAll: %v, got %q", err, got)
	}
	if err := dec.Reset(bytes.NewReader(frame)); err != nil {
		t.Fatal(err)
	}
	if got, err = io.ReadAll(dec); err != nil || !bytes.Equal(got, want) {
		t.Fatalf("stream: %v, got %q", err, got)
	}
}

// rleTestBlock is a block of a hand-built frame; an RLE payload is its byte.
type rleTestBlock struct {
	typ     blockType
	size    int
	payload []byte
}

// rleTestFrame builds a frame with a 1 MiB window and no content size.
func rleTestFrame(blocks ...rleTestBlock) []byte {
	frame := []byte{0x28, 0xb5, 0x2f, 0xfd, 0x00, 0x50}
	for i, b := range blocks {
		frame = append(frame, testBlockHeader(b.size, b.typ, i == len(blocks)-1)...)
		frame = append(frame, b.payload...)
	}
	return frame
}

// rleBlockTypes returns the block types of a single frame.
func rleBlockTypes(t *testing.T, frame []byte) []blockType {
	t.Helper()
	var h Header
	if err := h.Decode(frame); err != nil {
		t.Fatal(err)
	}
	var types []blockType
	for p := h.HeaderSize; p+3 <= len(frame); {
		v := uint32(frame[p]) | uint32(frame[p+1])<<8 | uint32(frame[p+2])<<16
		bt, size := blockType(v>>1&3), int(v>>3)
		types = append(types, bt)
		p += 3
		if bt == blockTypeRLE {
			size = 1
		}
		p += size
		if v&1 != 0 {
			break
		}
	}
	return types
}

// TestFillRLE checks fillRLE for every length around the doubling steps,
// over a dirty buffer, and that it writes nothing outside dst.
func TestFillRLE(t *testing.T) {
	// An empty dst is a no-op; indexing dst[0] would panic.
	fillRLE(nil, 1)
	fillRLE([]byte{}, 1)
	for _, v := range []byte{0, 1, 0xff} {
		for n := 1; n <= 600; n++ {
			buf := bytes.Repeat([]byte{0xaa}, n+16)
			fillRLE(buf[8:8+n], v)
			if !bytes.Equal(buf[:8], bytes.Repeat([]byte{0xaa}, 8)) || !bytes.Equal(buf[8+n:], bytes.Repeat([]byte{0xaa}, 8)) {
				t.Fatalf("v=%d n=%d: wrote outside dst", v, n)
			}
			if !bytes.Equal(buf[8:8+n], bytes.Repeat([]byte{v}, n)) {
				t.Fatalf("v=%d n=%d: dst not filled", v, n)
			}
		}
	}
}

// TestDecodeRLEBlocks checks RLE blocks of zero and non-zero bytes, of sizes
// from 0 to the maximum, as the first block or after other data, through
// DecodeAll and streams, with and without low memory mode. The decoder fills
// them straight into the history buffer.
func TestDecodeRLEBlocks(t *testing.T) {
	const maxBlock = maxCompressedBlockSize
	rng := rand.New(rand.NewSource(7))
	raw := make([]byte, 5000)
	rng.Read(raw)
	rawBlock := rleTestBlock{blockTypeRaw, len(raw), raw}
	rle := func(v byte, n int) rleTestBlock { return rleTestBlock{blockTypeRLE, n, []byte{v}} }
	rep := func(v byte, n int) []byte { return bytes.Repeat([]byte{v}, n) }

	type tc struct {
		name  string
		frame []byte
		want  []byte
	}
	var cases []tc
	for _, v := range []byte{0, 'x', 0xff} {
		for _, n := range []int{0, 1, 2, 3, 15, 16, 17, 255, 4097, maxBlock - 1, maxBlock} {
			cases = append(cases,
				tc{fmt.Sprintf("first/v=%d/n=%d", v, n), rleTestFrame(rle(v, n)), rep(v, n)},
				tc{fmt.Sprintf("after raw/v=%d/n=%d", v, n), rleTestFrame(rawBlock, rle(v, n)), slices.Concat(raw, rep(v, n))},
			)
		}
	}
	cases = append(cases, tc{
		"mixed",
		rleTestFrame(rle(0, maxBlock), rle('a', 9), rawBlock, rle(0, 100), rle('b', maxBlock)),
		slices.Concat(rep(0, maxBlock), rep('a', 9), raw, rep(0, 100), rep('b', maxBlock)),
	})

	// An RLE block followed by compressed blocks whose matches reach into it.
	enc, err := NewWriter(nil, WithEncoderLevel(SpeedFastest), WithEncoderConcurrency(1))
	if err != nil {
		t.Fatal(err)
	}
	defer enc.Close()
	for _, v := range []byte{0, 'x'} {
		src := slices.Concat(rep(v, maxBlock), rep(v, 1000), raw, rep(v, 3000), raw[:100])
		frame := enc.EncodeAll(src, nil)
		types := rleBlockTypes(t, frame)
		if len(types) < 2 || types[0] != blockTypeRLE || !slices.Contains(types[1:], blockTypeCompressed) {
			t.Fatalf("encoder output for v=%d has block types %v; the test input needs adjusting", v, types)
		}
		cases = append(cases, tc{fmt.Sprintf("match into RLE/v=%d", v), frame, src})
	}

	for _, lowmem := range []bool{false, true} {
		for _, conc := range []int{1, 4} {
			dec, err := NewReader(nil, WithDecoderLowmem(lowmem), WithDecoderConcurrency(conc))
			if err != nil {
				t.Fatal(err)
			}
			defer dec.Close()
			for _, c := range cases {
				t.Run(fmt.Sprintf("lowmem=%v/conc=%d/%s", lowmem, conc, c.name), func(t *testing.T) {
					got, err := dec.DecodeAll(c.frame, nil)
					if err != nil || !bytes.Equal(got, c.want) {
						t.Fatalf("DecodeAll: err %v, got %d bytes, want %d", err, len(got), len(c.want))
					}
					// Appending to existing output keeps the prefix.
					prefix := []byte("prefix")
					want := append(slices.Clone(prefix), c.want...)
					got, err = dec.DecodeAll(c.frame, slices.Clone(prefix))
					if err != nil || !bytes.Equal(got, want) {
						t.Fatalf("DecodeAll with prefix: err %v, got %d bytes, want %d", err, len(got), len(want))
					}
					// Output buffer with room for the whole frame.
					got, err = dec.DecodeAll(c.frame, make([]byte, 0, len(c.want)))
					if err != nil || !bytes.Equal(got, c.want) {
						t.Fatalf("DecodeAll with capacity: err %v, got %d bytes, want %d", err, len(got), len(c.want))
					}
					if err := dec.Reset(bytes.NewReader(c.frame)); err != nil {
						t.Fatal(err)
					}
					got, err = io.ReadAll(dec)
					if err != nil || !bytes.Equal(got, c.want) {
						t.Fatalf("stream: err %v, got %d bytes, want %d", err, len(got), len(c.want))
					}
				})
			}
		}
	}
}

func TestDecoderReservedFrameHeaderBit(t *testing.T) {
	frame := append([]byte(frameMagic), 1<<3)
	var h Header
	if err := h.Decode(frame); !errors.Is(err, ErrReservedFrameHeaderBit) {
		t.Errorf("Header.Decode: got %v, want %v", err, ErrReservedFrameHeaderBit)
	}
	for _, concurrency := range []int{1, 4} {
		dec, err := NewReader(nil, WithDecoderConcurrency(concurrency))
		if err != nil {
			t.Fatal(err)
		}
		if _, err := dec.DecodeAll(frame, nil); !errors.Is(err, ErrReservedFrameHeaderBit) {
			t.Errorf("concurrency %d: DecodeAll: got %v, want %v", concurrency, err, ErrReservedFrameHeaderBit)
		}
		if err := dec.Reset(bytes.NewReader(frame)); err != nil {
			t.Fatal(err)
		}
		if _, err := io.ReadAll(dec); !errors.Is(err, ErrReservedFrameHeaderBit) {
			t.Errorf("concurrency %d: Read: got %v, want %v", concurrency, err, ErrReservedFrameHeaderBit)
		}
		dec.Close()
	}
}
