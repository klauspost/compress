// Copyright 2014 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package flate

import (
	"bufio"
	"bytes"
	stdflate "compress/flate"
	"crypto/rand"
	"encoding/hex"
	"errors"
	"fmt"
	"io"
	"math/bits"
	"os"
	"slices"
	"strconv"
	"strings"
	"testing"

	"github.com/klauspost/compress/internal/cpuinfo"
)

// partialWriter accepts n bytes on its first call and may also return an
// error. Later calls report a zero-byte write.
type partialWriter struct {
	done bool
	n    int
	err  error
}

func (w *partialWriter) Write(p []byte) (int, error) {
	if w.done {
		return 0, nil
	}
	w.done = true
	if len(p) > w.n {
		p = p[:w.n]
	}
	return len(p), w.err
}

func TestWriteToShortWriteDoesNotReplayData(t *testing.T) {
	const payload = "hello world, this is a reasonably long payload for flate"
	wantErr := errors.New("writer failed")
	wrappedEOF := fmt.Errorf("closed: %w", io.EOF)
	for _, tc := range []struct {
		name    string
		newW    func() io.Writer
		want    int64
		err     error // returned by WriteTo
		readErr error // returned by a later Read
	}{
		{"one byte, no error", func() io.Writer { return &partialWriter{n: 1} }, 1, io.ErrShortWrite, io.ErrShortWrite},
		{"zero bytes, no error", func() io.Writer { return &partialWriter{n: 0} }, 0, io.ErrShortWrite, io.ErrShortWrite},
		{"one byte with error", func() io.Writer { return &partialWriter{n: 1, err: wantErr} }, 1, wantErr, wantErr},
		{"zero bytes with error", func() io.Writer { return &partialWriter{n: 0, err: wantErr} }, 0, wantErr, wantErr},
		{"writer returns EOF", func() io.Writer { return &partialWriter{n: 1, err: io.EOF} }, 1, io.EOF, errors.New("flate: write: EOF")},
		{"writer returns wrapped EOF", func() io.Writer { return &partialWriter{n: 1, err: wrappedEOF} }, 1, wrappedEOF, errors.New("flate: write: closed: EOF")},
	} {
		t.Run(tc.name, func(t *testing.T) {
			var buf bytes.Buffer
			w, err := NewWriter(&buf, DefaultCompression)
			if err != nil {
				t.Fatal(err)
			}
			if _, err := w.Write([]byte(payload)); err != nil {
				t.Fatal(err)
			}
			if err := w.Close(); err != nil {
				t.Fatal(err)
			}

			r := NewReader(bytes.NewReader(buf.Bytes()))
			n, err := r.(io.WriterTo).WriteTo(tc.newW())
			if n != tc.want {
				t.Errorf("WriteTo wrote %d bytes, want %d", n, tc.want)
			}
			if err != tc.err {
				t.Fatalf("got %v, want %v", err, tc.err)
			}
			// The buffered output must not be handed out a second time by Read.
			p := make([]byte, 256)
			got, err := r.Read(p)
			if got != 0 {
				t.Errorf("Read returned %d bytes after the failed write: %q", got, p[:got])
			}
			ok := err == tc.readErr
			if errors.Is(tc.err, io.EOF) {
				// A writer's io.EOF is kept as a new error, so compare it by text.
				ok = err != nil && err.Error() == tc.readErr.Error() && !errors.Is(err, io.EOF)
			}
			if !ok {
				t.Errorf("Read got %v, want %v", err, tc.readErr)
			}
			// A fresh reader must not let io.ReadAll report success on
			// truncated output either.
			r2 := NewReader(bytes.NewReader(buf.Bytes()))
			if _, err := r2.(io.WriterTo).WriteTo(tc.newW()); err != tc.err {
				t.Fatalf("second WriteTo got %v, want %v", err, tc.err)
			}
			if _, err := io.ReadAll(r2); err == nil {
				t.Error("io.ReadAll reported success after the failed write")
			}
		})
	}
}

var inflateTestReaders = []struct {
	name string
	mk   func([]byte) io.Reader
}{
	{"bytes.Reader", func(b []byte) io.Reader { return bytes.NewReader(b) }},
	{"bytes.Buffer", func(b []byte) io.Reader { return bytes.NewBuffer(bytes.Clone(b)) }},
	{"strings.Reader", func(b []byte) io.Reader { return strings.NewReader(string(b)) }},
	{"bufio.Reader", func(b []byte) io.Reader { return bufio.NewReader(bytes.NewReader(b)) }},
	{"generic", func(b []byte) io.Reader { return struct{ Reader }{bytes.NewReader(b)} }},
}

func TestTruncatedDeflateReportsUnexpectedEOF(t *testing.T) {
	stream, err := hex.DecodeString("ca48cdc9c95728cf2fca495118658fb2a9c5060c00")
	if err != nil {
		t.Fatal(err)
	}
	for _, tc := range inflateTestReaders {
		t.Run(tc.name, func(t *testing.T) {
			for cut := 1; cut < len(stream); cut++ {
				for _, copyOutput := range []bool{false, true} {
					reader := NewReader(tc.mk(stream[:cut]))
					var readErr error
					if copyOutput {
						_, readErr = io.Copy(io.Discard, reader)
					} else {
						_, readErr = io.ReadAll(reader)
					}
					reader.Close()
					if readErr != io.ErrUnexpectedEOF {
						t.Errorf("cut at %d, copy=%v: got %v, want io.ErrUnexpectedEOF", cut, copyOutput, readErr)
					}
				}
			}
			reader := NewReader(tc.mk(stream))
			decoded, err := io.ReadAll(reader)
			reader.Close()
			if err != nil || !bytes.Equal(decoded, bytes.Repeat([]byte("hello world "), 50)) {
				t.Errorf("complete stream: %d decoded bytes, error %v", len(decoded), err)
			}
		})
	}
}

func TestReset(t *testing.T) {
	ss := []string{
		"lorem ipsum izzle fo rizzle",
		"the quick brown fox jumped over",
	}

	deflated := make([]bytes.Buffer, 2)
	for i, s := range ss {
		w, _ := NewWriter(&deflated[i], 1)
		w.Write([]byte(s))
		w.Close()
	}

	inflated := make([]bytes.Buffer, 2)

	f := NewReader(&deflated[0])
	io.Copy(&inflated[0], f)
	f.(Resetter).Reset(&deflated[1], nil)
	io.Copy(&inflated[1], f)
	f.Close()

	for i, s := range ss {
		if s != inflated[i].String() {
			t.Errorf("inflated[%d]:\ngot  %q\nwant %q", i, inflated[i].String(), s)
		}
	}
}

func TestReaderTruncated(t *testing.T) {
	vectors := []struct{ input, output string }{
		{"\x00", ""},
		{"\x00\f", ""},
		{"\x00\f\x00", ""},
		{"\x00\f\x00\xf3\xff", ""},
		{"\x00\f\x00\xf3\xffhello", "hello"},
		{"\x00\f\x00\xf3\xffhello, world", "hello, world"},
		{"\x02", ""},
		{"\xf2H\xcd", "He"},
		{"\xf2H͙0a\u0084\t", "Hel\x90\x90\x90\x90\x90"},
		{"\xf2H͙0a\u0084\t\x00", "Hel\x90\x90\x90\x90\x90"},
	}

	for i, v := range vectors {
		r := strings.NewReader(v.input)
		zr := NewReader(r)
		b, err := io.ReadAll(zr)
		if err != io.ErrUnexpectedEOF {
			t.Errorf("test %d, error mismatch: got %v, want io.ErrUnexpectedEOF", i, err)
		}
		if string(b) != v.output {
			t.Errorf("test %d, output mismatch: got %q, want %q", i, b, v.output)
		}
	}
}

func TestResetDict(t *testing.T) {
	dict := []byte("the lorem fox")
	ss := []string{
		"lorem ipsum izzle fo rizzle",
		"the quick brown fox jumped over",
	}

	deflated := make([]bytes.Buffer, len(ss))
	for i, s := range ss {
		w, _ := NewWriterDict(&deflated[i], DefaultCompression, dict)
		w.Write([]byte(s))
		w.Close()
	}

	inflated := make([]bytes.Buffer, len(ss))

	f := NewReader(nil)
	for i := range inflated {
		f.(Resetter).Reset(&deflated[i], dict)
		io.Copy(&inflated[i], f)
	}
	f.Close()

	for i, s := range ss {
		if s != inflated[i].String() {
			t.Errorf("inflated[%d]:\ngot  %q\nwant %q", i, inflated[i].String(), s)
		}
	}
}

// Tests ported from zlib/test/infcover.c
type infTest struct {
	hex string
	id  string
	n   int
}

var infTests = []infTest{
	{"0 0 0 0 0", "invalid stored block lengths", 1},
	{"3 0", "fixed", 0},
	{"6", "invalid block type", 1},
	{"1 1 0 fe ff 0", "stored", 0},
	{"fc 0 0", "too many length or distance symbols", 1},
	{"4 0 fe ff", "invalid code lengths set", 1},
	{"4 0 24 49 0", "invalid bit length repeat", 1},
	{"4 0 24 e9 ff ff", "invalid bit length repeat", 1},
	{"4 0 24 e9 ff 6d", "invalid code -- missing end-of-block", 1},
	{"4 80 49 92 24 49 92 24 71 ff ff 93 11 0", "invalid literal/lengths set", 1},
	{"4 80 49 92 24 49 92 24 f b4 ff ff c3 84", "invalid distances set", 1},
	{"4 c0 81 8 0 0 0 0 20 7f eb b 0 0", "invalid literal/length code", 1},
	{"2 7e ff ff", "invalid distance code", 1},
	{"c c0 81 0 0 0 0 0 90 ff 6b 4 0", "invalid distance too far back", 1},

	// also trailer mismatch just in inflate()
	{"1f 8b 8 0 0 0 0 0 0 0 3 0 0 0 0 1", "incorrect data check", -1},
	{"1f 8b 8 0 0 0 0 0 0 0 3 0 0 0 0 0 0 0 0 1", "incorrect length check", -1},
	{"5 c0 21 d 0 0 0 80 b0 fe 6d 2f 91 6c", "pull 17", 0},
	{"5 e0 81 91 24 cb b2 2c 49 e2 f 2e 8b 9a 47 56 9f fb fe ec d2 ff 1f", "long code", 0},
	{"ed c0 1 1 0 0 0 40 20 ff 57 1b 42 2c 4f", "length extra", 0},
	{"ed cf c1 b1 2c 47 10 c4 30 fa 6f 35 1d 1 82 59 3d fb be 2e 2a fc f c", "long distance and extra", 0},
	{"ed c0 81 0 0 0 0 80 a0 fd a9 17 a9 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 6", "window end", 0},
}

func TestInflate(t *testing.T) {
	for _, test := range infTests {
		hex := strings.Split(test.hex, " ")
		data := make([]byte, len(hex))
		for i, h := range hex {
			b, _ := strconv.ParseInt(h, 16, 32)
			data[i] = byte(b)
		}
		buf := bytes.NewReader(data)
		r := NewReader(buf)

		_, err := io.Copy(io.Discard, r)
		if (test.n == 0 && err == nil) || (test.n != 0 && err != nil) {
			t.Logf("%q: OK:", test.id)
			t.Logf(" - got %v", err)
			continue
		}

		if test.n == 0 && err != nil {
			t.Errorf("%q: Expected no error, but got %v", test.id, err)
			continue
		}

		if test.n != 0 && err == nil {
			t.Errorf("%q:Expected an error, but got none", test.id)
			continue
		}
		t.Fatal(test.n, err)
	}

	for _, test := range infOutTests {
		hex := strings.Split(test.hex, " ")
		data := make([]byte, len(hex))
		for i, h := range hex {
			b, _ := strconv.ParseInt(h, 16, 32)
			data[i] = byte(b)
		}
		buf := bytes.NewReader(data)
		r := NewReader(buf)

		_, err := io.Copy(io.Discard, r)
		if test.err == (err != nil) {
			t.Logf("%q: OK:", test.id)
			t.Logf(" - got %v", err)
			continue
		}

		if test.err == false && err != nil {
			t.Errorf("%q: Expected no error, but got %v", test.id, err)
			continue
		}

		if test.err && err == nil {
			t.Errorf("%q: Expected an error, but got none", test.id)
			continue
		}
		t.Fatal(test.err, err)
	}

}

// Tests ported from zlib/test/infcover.c
// Since zlib inflate is push (writer) instead of pull (reader)
// some of the window size tests have been removed, since they
// are irrelevant.
type infOutTest struct {
	hex    string
	id     string
	step   int
	win    int
	length int
	err    bool
}

var infOutTests = []infOutTest{
	{"2 8 20 80 0 3 0", "inflate_fast TYPE return", 0, -15, 258, false},
	{"63 18 5 40 c 0", "window wrap", 3, -8, 300, false},
	{"e5 e0 81 ad 6d cb b2 2c c9 01 1e 59 63 ae 7d ee fb 4d fd b5 35 41 68 ff 7f 0f 0 0 0", "fast length extra bits", 0, -8, 258, true},
	{"25 fd 81 b5 6d 59 b6 6a 49 ea af 35 6 34 eb 8c b9 f6 b9 1e ef 67 49 50 fe ff ff 3f 0 0", "fast distance extra bits", 0, -8, 258, true},
	{"3 7e 0 0 0 0 0", "fast invalid distance code", 0, -8, 258, true},
	{"1b 7 0 0 0 0 0", "fast invalid literal/length code", 0, -8, 258, true},
	{"d c7 1 ae eb 38 c 4 41 a0 87 72 de df fb 1f b8 36 b1 38 5d ff ff 0", "fast 2nd level codes and too far back", 0, -8, 258, true},
	{"63 18 5 8c 10 8 0 0 0 0", "very common case", 0, -8, 259, false},
	{"63 60 60 18 c9 0 8 18 18 18 26 c0 28 0 29 0 0 0", "contiguous and wrap around window", 6, -8, 259, false},
	{"63 0 3 0 0 0 0 0", "copy direct from output", 0, -8, 259, false},
	{"1f 8b 0 0", "bad gzip method", 0, 31, 0, true},
	{"1f 8b 8 80", "bad gzip flags", 0, 31, 0, true},
	{"77 85", "bad zlib method", 0, 15, 0, true},
	{"78 9c", "bad zlib window size", 0, 8, 0, true},
	{"1f 8b 8 1e 0 0 0 0 0 0 1 0 0 0 0 0 0", "bad header crc", 0, 47, 1, true},
	{"1f 8b 8 2 0 0 0 0 0 0 1d 26 3 0 0 0 0 0 0 0 0 0", "check gzip length", 0, 47, 0, true},
	{"78 90", "bad zlib header check", 0, 47, 0, true},
	{"8 b8 0 0 0 1", "need dictionary", 0, 8, 0, true},
	{"63 18 68 30 d0 0 0", "force split window update", 4, -8, 259, false},
	{"3 0", "use fixed blocks", 0, -15, 1, false},
	{"", "bad window size", 0, 1, 0, true},
}

func TestWriteTo(t *testing.T) {
	input := make([]byte, 100000)
	n, err := rand.Read(input)
	if err != nil {
		t.Fatal(err)
	}
	if n != len(input) {
		t.Fatal("did not fill buffer")
	}
	compressed := &bytes.Buffer{}
	w, err := NewWriter(compressed, -2)
	if err != nil {
		t.Fatal(err)
	}
	n, err = w.Write(input)
	if err != nil {
		t.Fatal(err)
	}
	if n != len(input) {
		t.Fatal("did not fill buffer")
	}
	w.Close()
	buf := compressed.Bytes()

	dec := NewReader(bytes.NewBuffer(buf))
	// ReadAll does not use WriteTo, but we wrap it in a NopCloser to be sure.
	readall, err := io.ReadAll(io.NopCloser(dec))
	if err != nil {
		t.Fatal(err)
	}
	if len(readall) != len(input) {
		t.Fatal("did not decompress everything")
	}

	dec = NewReader(bytes.NewBuffer(buf))
	wtbuf := &bytes.Buffer{}
	written, err := dec.(io.WriterTo).WriteTo(wtbuf)
	if err != nil {
		t.Fatal(err)
	}
	if written != int64(len(input)) {
		t.Error("Returned length did not match, expected", len(input), "got", written)
	}
	if wtbuf.Len() != len(input) {
		t.Error("Actual Length did not match, expected", len(input), "got", wtbuf.Len())
	}
	if !bytes.Equal(wtbuf.Bytes(), input) {
		t.Fatal("output did not match input")
	}
}

func TestInflateCheckpointResume(t *testing.T) {
	// Compress a moderately large, varied input so the deflate writer emits
	// multiple blocks. Most boundaries land on non-byte-aligned bit positions,
	// which exercises BitOffset on resume.
	raw := make([]byte, 0, 256<<10)
	for range 4000 {
		raw = append(raw, "the quick brown fox jumps over the lazy dog "...)
		raw = append(raw, "Lorem ipsum dolor sit amet, consectetur "...)
	}

	var compressed bytes.Buffer
	w, err := NewWriter(&compressed, DefaultCompression)
	if err != nil {
		t.Fatal(err)
	}
	// Flushing adds stored blocks, which checkpoints after them must account for.
	for i := 0; i < len(raw); i += 64 << 10 {
		if _, err := w.Write(raw[i:min(i+64<<10, len(raw))]); err != nil {
			t.Fatal(err)
		}
		if err := w.Flush(); err != nil {
			t.Fatal(err)
		}
	}
	if err := w.Close(); err != nil {
		t.Fatal(err)
	}

	type cpRec struct {
		cp     InflateCheckpoint
		window []byte
	}
	var cps []cpRec
	var seenFinal bool
	var final InflateCheckpoint
	cb := func(cp InflateCheckpoint) {
		if cp.Final {
			if seenFinal {
				t.Fatalf("final callback called twice")
			}
			seenFinal = true
			final = cp
			final.Window = bytes.Clone(cp.Window)
			return
		}
		// Window is reused between callbacks, copy it.
		cps = append(cps, cpRec{cp: cp, window: append([]byte(nil), cp.Window...)})
	}

	r := NewReaderOpts(bytes.NewReader(compressed.Bytes()), WithEobCallback(cb))
	decoded, err := io.ReadAll(r)
	if err != nil {
		t.Fatalf("decode: %v", err)
	}
	if !bytes.Equal(decoded, raw) {
		t.Fatalf("decoded mismatch: %d vs %d", len(decoded), len(raw))
	}
	if len(cps) < 2 {
		t.Fatalf("expected multiple non-final block callbacks, got %d", len(cps))
	}
	t.Logf("got %d block(s)", len(cps))

	// Offsets must be monotonically non-decreasing.
	for i := 1; i < len(cps); i++ {
		prev, cur := cps[i-1].cp, cps[i].cp
		if cur.UncompressedOffset < prev.UncompressedOffset {
			t.Errorf("UncompressedOffset regressed at %d: %d -> %d", i, prev.UncompressedOffset, cur.UncompressedOffset)
		}
		pbits := prev.CompressedOffset*8 + int64(prev.BitOffset)
		cbits := cur.CompressedOffset*8 + int64(cur.BitOffset)
		if cbits < pbits {
			t.Errorf("CompressedOffset regressed at %d: %d -> %d", i, pbits, cbits)
		}
	}

	// Resume from every non-final checkpoint.
	sawBitOffset := false
	for i, rec := range cps {
		cp := rec.cp
		cp.Window = rec.window
		if cp.BitOffset != 0 {
			sawBitOffset = true
		}
		src := compressed.Bytes()[cp.CompressedOffset:]
		rr := NewReaderOpts(bytes.NewReader(src), WithResumeFrom(cp))
		got, err := io.ReadAll(rr)
		if err != nil {
			t.Errorf("resume %d (CompOff=%d BitOff=%d): %v", i, cp.CompressedOffset, cp.BitOffset, err)
			continue
		}
		want := raw[cp.UncompressedOffset:]
		if !bytes.Equal(got, want) {
			t.Errorf("resume %d: output mismatch (%d vs %d bytes)", i, len(got), len(want))
		}
	}
	if !sawBitOffset {
		t.Errorf("no non-zero BitOffset checkpoints — BitOffset resume path not exercised")
	}

	// The final checkpoint has nothing left to decode and must not read past the stream.
	in := bytes.NewReader(append(bytes.Clone(compressed.Bytes()[final.CompressedOffset:]), "trailer"...))
	got, err := io.ReadAll(NewReaderOpts(in, WithResumeFrom(final)))
	if err != nil || len(got) != 0 || in.Len() != len("trailer") {
		t.Errorf("resume from final: %d bytes, err %v, %d of trailer left", len(got), err, in.Len())
	}
}

func TestInflateCheckpointResetCP(t *testing.T) {
	// Verify ResetCP applies a checkpoint to an existing reader.
	var raw []byte
	for range 4000 {
		raw = append(raw, "the quick brown fox jumps over the lazy dog "...)
		raw = append(raw, "Lorem ipsum dolor sit amet, consectetur "...)
	}

	var compressed bytes.Buffer
	w, err := NewWriter(&compressed, DefaultCompression)
	if err != nil {
		t.Fatal(err)
	}
	w.Write(raw)
	w.Close()

	var cps []InflateCheckpoint
	var seenFinal bool
	cb := func(cp InflateCheckpoint) {
		if cp.Final {
			if seenFinal {
				t.Fatalf("final callback called twice")
			}
			seenFinal = true
			return
		}
		cp.Window = append([]byte(nil), cp.Window...)
		cps = append(cps, cp)
	}
	r := NewReaderOpts(bytes.NewReader(compressed.Bytes()), WithEobCallback(cb))
	if _, err := io.ReadAll(r); err != nil {
		t.Fatal(err)
	}
	if len(cps) < 2 {
		t.Skipf("only %d block(s); need at least 2 for ResetCP test", len(cps))
	}
	t.Logf("ResetCP test with %d block(s)", len(cps))

	cp := cps[len(cps)-1]
	dec, ok := NewReader(nil).(interface {
		ResetCP(io.Reader, InflateCheckpoint) error
	})
	if !ok {
		t.Fatal("reader does not implement ResetCP")
	}
	if err := dec.ResetCP(bytes.NewReader(compressed.Bytes()[cp.CompressedOffset:]), cp); err != nil {
		t.Fatalf("ResetCP: %v", err)
	}
	got, err := io.ReadAll(dec.(io.Reader))
	if err != nil {
		t.Fatalf("read after ResetCP: %v", err)
	}
	if want := raw[cp.UncompressedOffset:]; !bytes.Equal(got, want) {
		t.Fatalf("ResetCP output mismatch (%d vs %d bytes)", len(got), len(want))
	}
	if err := r.(*decompressor).ResetCP(bytes.NewReader(compressed.Bytes()[cp.CompressedOffset:]), cp); err != nil {
		t.Fatalf("ResetCP on callback reader: %v", err)
	}
	if r.(*decompressor).cpBuf != nil {
		t.Fatal("expected ResetCP to clear cpBuf")
	}
}

func TestInflateCheckpointBadBitOffset(t *testing.T) {
	var compressed bytes.Buffer
	w, err := NewWriter(&compressed, DefaultCompression)
	if err != nil {
		t.Fatal(err)
	}
	w.Write(bytes.Repeat([]byte("the quick brown fox "), 100))
	w.Close()

	want := CorruptInputError(0)
	for _, bitOff := range []uint8{8, 9, 255} {
		cp := InflateCheckpoint{BitOffset: bitOff}
		r := NewReaderOpts(bytes.NewReader(compressed.Bytes()), WithResumeFrom(cp))
		if _, err := io.ReadAll(r); err != want {
			t.Errorf("WithResumeFrom BitOffset %d: got %v, want %v", bitOff, err, want)
		}
		dec := NewReader(nil).(interface {
			io.Reader
			ResetCP(io.Reader, InflateCheckpoint) error
		})
		if err := dec.ResetCP(bytes.NewReader(compressed.Bytes()), cp); err != want {
			t.Errorf("ResetCP BitOffset %d: got %v, want %v", bitOff, err, want)
		}
		if _, err := io.ReadAll(dec); err != want {
			t.Errorf("Read after ResetCP BitOffset %d: got %v, want %v", bitOff, err, want)
		}
	}
}

type errOnceReader struct {
	err   error
	calls int
	next  *bytes.Reader
}

func (r *errOnceReader) Read(p []byte) (int, error) {
	r.calls++
	if r.calls == 1 {
		return 0, r.err
	}
	return r.next.Read(p)
}

type errOnceByteReader struct {
	errOnceReader
}

func (r *errOnceByteReader) ReadByte() (byte, error) {
	r.calls++
	if r.calls == 1 {
		return 0, r.err
	}
	return r.next.ReadByte()
}

func TestInflateCheckpointResetCPReadError(t *testing.T) {
	var compressed bytes.Buffer
	w, err := NewWriter(&compressed, DefaultCompression)
	if err != nil {
		t.Fatal(err)
	}
	w.Write(bytes.Repeat([]byte("the quick brown fox "), 100))
	w.Close()

	errReadFailed := errors.New("read failed")
	cases := []struct {
		name       string
		cp         InflateCheckpoint
		readErr    error
		wantErr    error
		byteReader bool
	}{
		{"byte reader error", InflateCheckpoint{BitOffset: 3}, errReadFailed, errReadFailed, true},
		{"byte reader eof", InflateCheckpoint{BitOffset: 7}, io.EOF, io.ErrUnexpectedEOF, true},
		{"byte reader final eof", InflateCheckpoint{BitOffset: 1, Final: true}, io.EOF, io.ErrUnexpectedEOF, true},
		{"bufio reader error", InflateCheckpoint{BitOffset: 3}, errReadFailed, errReadFailed, false},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			newReader := func() (io.Reader, *int) {
				r := errOnceReader{err: tc.readErr, next: bytes.NewReader(compressed.Bytes())}
				if tc.byteReader {
					br := &errOnceByteReader{errOnceReader: r}
					return br, &br.calls
				}
				return &r, &r.calls
			}

			in, calls := newReader()
			r := NewReaderOpts(in, WithResumeFrom(tc.cp))
			if _, err := io.ReadAll(r); err != tc.wantErr {
				t.Errorf("WithResumeFrom: got %v, want %v", err, tc.wantErr)
			}
			if *calls != 1 {
				t.Errorf("WithResumeFrom: reader called %d times, want 1", *calls)
			}

			in, calls = newReader()
			dec := NewReader(nil).(interface {
				io.Reader
				ResetCP(io.Reader, InflateCheckpoint) error
			})
			if err := dec.ResetCP(in, tc.cp); err != tc.wantErr {
				t.Fatalf("ResetCP: got %v, want %v", err, tc.wantErr)
			}
			if _, err := io.ReadAll(dec); err != tc.wantErr {
				t.Errorf("Read after ResetCP: got %v, want %v", err, tc.wantErr)
			}
			if *calls != 1 {
				t.Errorf("ResetCP: reader called %d times, want 1", *calls)
			}
		})
	}
}

func TestReaderPartialBlock(t *testing.T) {
	data, err := os.ReadFile("testdata/partial-block")
	if err != nil {
		t.Error(err)
	}

	r := NewReaderOpts(bytes.NewReader(data), WithPartialBlock())
	rb := make([]byte, 32)
	n, err := r.Read(rb)
	if err != nil {
		t.Fatalf("Read: %v", err)
	}

	expected := "hello, world"
	actual := string(rb[:n])
	if expected != actual {
		t.Fatalf("expected: %v, got: %v", expected, actual)
	}
}

func TestFastLoopCorruptBitOff(t *testing.T) {
	// Construct fixed and degenerate 1-symbol dynamic Huffman streams with enough
	// trailing bytes (forcing decodeFast) hitting invalid codes across all bit
	// offsets mod 8. Both CorruptInputError offset and f.nb must match stdlib.
	readers := append(append([]struct {
		name string
		mk   func([]byte) io.Reader
	}(nil), inflateTestReaders...), struct {
		name string
		mk   func([]byte) io.Reader
	}{"plainReader", func(b []byte) io.Reader { return struct{ io.Reader }{bytes.NewReader(b)} }})

	for _, kind := range []string{"dist31", "lit286", "lit1sym", "dist1sym"} {
		for numLits := range 12 {
			var bw []byte
			var acc uint64
			var nb uint
			putBits := func(v uint64, n uint) {
				acc |= (v & ((1 << n) - 1)) << nb
				nb += n
				for nb >= 8 {
					bw = append(bw, byte(acc))
					acc >>= 8
					nb -= 8
				}
			}
			switch kind {
			case "dist31", "lit286":
				putBits(1, 1) // BFINAL=1
				putBits(1, 2) // BTYPE=01 (fixed)
				for range numLits {
					putBits(0x013, 9) // sym 144 (9 bits), rotates bitOff mod 8
				}
				if kind == "dist31" {
					putBits(0x23, 8) // sym 284 (8 bits) + 5 extra bits
					putBits(0x1F, 5)
					putBits(0x1F, 5) // invalid distance sym 31
				} else {
					putBits(0x63, 8) // reserved litlen sym 286 (0xC6 bit-reversed)
				}
			case "lit1sym", "dist1sym":
				putBits(0, 1) // BFINAL=0
				putBits(1, 2) // BTYPE=01 (fixed)
				for range numLits {
					putBits(0x013, 9) // sym 144 (9 bits), rotates bitOff mod 8
				}
				putBits(0, 7) // EOB
				putBits(1, 1) // BFINAL=1
				putBits(2, 2) // BTYPE=10 (dynamic)
				if kind == "lit1sym" {
					putBits(0, 5) // HLIT=0 -> nlit=257 (sym 256 only)
				} else {
					putBits(1, 5) // HLIT=1 -> nlit=258 (syms 256, 257)
				}
				putBits(0, 5)  // HDIST=0 -> ndist=1 (dist 0 only)
				putBits(14, 4) // HCLEN=14 -> nclen=18
				// Precode: sym 1 -> len 1 (code 0), sym 18 -> len 1 (code 1).
				for i := range 18 {
					if i == 2 || i == 17 {
						putBits(1, 3)
					} else {
						putBits(0, 3)
					}
				}
				// 256 zero lengths for syms 0..255 via two sym-18 runs of 128.
				putBits(1, 1)
				putBits(117, 7)
				putBits(1, 1)
				putBits(117, 7)
				if kind == "lit1sym" {
					putBits(0, 1) // lit[256] = 1
					putBits(0, 1) // dist[0] = 1
					putBits(1, 1) // invalid 1-bit lit code
				} else {
					putBits(0, 1) // lit[256] = 1 (0 = EOB)
					putBits(0, 1) // lit[257] = 1 (1 = len 3)
					putBits(0, 1) // dist[0] = 1
					putBits(1, 1) // sym 257 (len 3, 0 extra bits)
					putBits(1, 1) // invalid 1-bit dist code
				}
			}
			putBits(0, 8)
			bw = append(bw, make([]byte, max(16, fastInputSlack+8))...)

			_, wantErr := io.ReadAll(stdflate.NewReader(bytes.NewReader(bw)))
			if _, ok := wantErr.(CorruptInputError); !ok {
				t.Fatalf("%s numLits=%d: stdlib err=%v, want CorruptInputError", kind, numLits, wantErr)
			}
			for _, tc := range readers {
				r := NewReader(tc.mk(bw))
				_, err := io.ReadAll(r)
				if err != wantErr {
					t.Fatalf("%s numLits=%d %s: err=%v, want %v", kind, numLits, tc.name, err, wantErr)
				}
				if d := r.(*decompressor); d.nb > 7 {
					t.Fatalf("%s numLits=%d %s: d.nb underflowed to %d", kind, numLits, tc.name, d.nb)
				}
			}
		}
	}
}

func TestInflateBoundarySizes(t *testing.T) {
	for _, sz := range []int{0, 1, 7, 8, 64, 256, 257, 4095, 4096, 4097, 32504, 32768, 65535, 65536, 65540, 131072} {
		raw := make([]byte, sz)
		for i := range raw {
			raw[i] = byte('a' + (i*7+i/11)%26)
		}
		roundtripBufio(t, raw, true)
	}
}

type singleShotReader struct {
	chunk []byte
	reads int
}

func (s *singleShotReader) Read(p []byte) (int, error) {
	s.reads++
	if s.reads > 1 {
		return 0, errors.New("unexpected second Read")
	}
	return copy(p, s.chunk), nil
}

func TestStreamingSyncFlushSingleRead(t *testing.T) {
	for _, msgSize := range []int{1, 8, 64, 1500} {
		msg := bytes.Repeat([]byte("websocket-frame-"), (msgSize+15)/16)[:msgSize]
		for _, lvl := range []int{0, 1, 6, 9} {
			var comp bytes.Buffer
			w, err := NewWriter(&comp, lvl)
			if err != nil {
				t.Fatal(err)
			}
			if _, err := w.Write(msg); err != nil {
				t.Fatal(err)
			}
			if err := w.Flush(); err != nil {
				t.Fatal(err)
			}
			wire := append([]byte(nil), comp.Bytes()...)
			for _, explicitBufio := range []bool{false, true} {
				sr := &singleShotReader{chunk: wire}
				var in io.Reader = sr
				if explicitBufio {
					in = bufio.NewReader(sr)
				}
				got := make([]byte, len(msg))
				if _, err := io.ReadFull(NewReader(in), got); err != nil {
					t.Fatalf("sz=%d lvl=%d bufio=%v: %v (reads=%d)", msgSize, lvl, explicitBufio, err, sr.reads)
				}
				if !bytes.Equal(got, msg) || sr.reads != 1 {
					t.Fatalf("sz=%d lvl=%d bufio=%v: mismatch or reads=%d", msgSize, lvl, explicitBufio, sr.reads)
				}
			}
		}
	}
}

func TestMaxCanonicalTableSizes(t *testing.T) {
	fillLens := func(dst []uint8, singles []uint8, specs [][2]int) {
		idx := 0
		for _, l := range singles {
			dst[idx] = l
			idx++
		}
		for _, spec := range specs {
			for range spec[1] {
				dst[idx] = uint8(spec[0])
				idx++
			}
		}
		if idx != len(dst) {
			t.Fatalf("filled %d of %d symbols", idx, len(dst))
		}
	}

	// Worst-case canonical litTable: 286 syms -> 1332 entries, 288 syms -> 1334 entries.
	for _, tc := range []struct {
		n     int
		specs [][2]int
	}{
		{286, [][2]int{{11, 1}, {12, 229}, {13, 49}, {14, 1}, {15, 2}}},
		{288, [][2]int{{11, 3}, {12, 221}, {13, 57}, {14, 1}, {15, 2}}},
	} {
		lens := make([]uint8, tc.n)
		fillLens(lens, []uint8{1, 2, 3, 4}, tc.specs)
		var lt litTable
		if !lt.init(lens) {
			t.Fatalf("max-size valid litTable (%d syms) rejected", tc.n)
		}
	}

	// Worst-case canonical distTable: 30 syms -> 592 entries, 32 syms -> 594 entries.
	for _, tc := range []struct {
		n     int
		specs [][2]int
	}{
		{30, [][2]int{{10, 1}, {11, 9}, {12, 9}, {13, 1}, {14, 1}, {15, 2}}},
		{32, [][2]int{{10, 3}, {11, 1}, {12, 17}, {13, 1}, {14, 1}, {15, 2}}},
	} {
		lens := make([]uint8, tc.n)
		fillLens(lens, []uint8{1, 2, 3, 4, 5, 6, 7}, tc.specs)
		var dt distTable
		if !dt.init(lens) {
			t.Fatalf("max-size valid distTable (%d syms) rejected", tc.n)
		}
	}
}

func TestStoredBlockTransitions(t *testing.T) {
	appendStored := func(dst, payload []byte, final bool) []byte {
		var hdr byte
		if final {
			hdr = 1
		}
		n := uint16(len(payload))
		nn := ^n
		dst = append(dst, hdr, byte(n), byte(n>>8), byte(nn), byte(nn>>8))
		return append(dst, payload...)
	}
	mkData := func(n int, seed byte) []byte {
		b := make([]byte, n)
		for i := range b {
			b[i] = byte((i*17+int(seed)*31)%61 + 32)
		}
		return b
	}
	compressBlock := func(dict, payload []byte, final bool) []byte {
		var buf bytes.Buffer
		w, _ := NewWriterDict(&buf, DefaultCompression, dict)
		w.Write(payload)
		if final {
			w.Close()
		} else {
			w.Flush()
		}
		return buf.Bytes()
	}

	// Stored blocks (single, multi-16 KiB circular, and followed by Huffman)
	// with EOB checkpoint and resume verification.
	t.Run("StoredCheckpointsAndResume", func(t *testing.T) {
		for _, tc := range []struct {
			name       string
			storedLens []int
			withHuff   bool
		}{
			{"1K_huff", []int{1000}, true},
			{"32K_huff", []int{32768}, true},
			{"40K_huff", []int{40000}, true},
			{"65535_huff", []int{65535}, true},
			{"16Kx5_pure", []int{16384, 16384, 16384, 16384, 16384}, false},
			{"16Kx4_huff", []int{16384, 16384, 16384, 16384}, true},
			{"16Kx5_huff", []int{16384, 16384, 16384, 16384, 16384}, true},
		} {
			t.Run(tc.name, func(t *testing.T) {
				var stream, want []byte
				for i, sz := range tc.storedLens {
					blk := mkData(sz, byte(i+1))
					stream = appendStored(stream, blk, !tc.withHuff && i == len(tc.storedLens)-1)
					want = append(want, blk...)
				}
				if tc.withHuff {
					win := want[max(0, len(want)-maxMatchOffset):]
					huffPayload := append(bytes.Clone(win[:min(4096, len(win))]), win[max(0, len(win)-4096):]...)
					stream = append(stream, compressBlock(win, huffPayload, true)...)
					want = append(want, huffPayload...)
				}
				if !tc.withHuff {
					for _, rt := range inflateTestReaders {
						got, err := io.ReadAll(NewReader(rt.mk(stream)))
						if err != nil || !bytes.Equal(got, want) {
							t.Fatalf("%s: err=%v len=%d want=%d", rt.name, err, len(got), len(want))
						}
					}
				}
				var cps []InflateCheckpoint
				r := NewReaderOpts(bytes.NewReader(stream), WithEobCallback(func(cp InflateCheckpoint) {
					cp.Window = bytes.Clone(cp.Window)
					cps = append(cps, cp)
				}))
				got, err := io.ReadAll(r)
				if err != nil || !bytes.Equal(got, want) {
					t.Fatalf("decode err=%v len=%d want=%d", err, len(got), len(want))
				}
				minCPs := len(tc.storedLens)
				if tc.withHuff {
					minCPs++
				}
				if len(cps) < minCPs {
					t.Fatalf("got %d checkpoints, want >=%d", len(cps), minCPs)
				}
				if cps[0].UncompressedOffset != int64(tc.storedLens[0]) {
					t.Fatalf("cp0 UncompressedOffset = %d, want %d", cps[0].UncompressedOffset, tc.storedLens[0])
				}
				for i, cp := range cps {
					if cp.Final {
						continue
					}
					resumed, err := io.ReadAll(NewReaderOpts(bytes.NewReader(stream[cp.CompressedOffset:]), WithResumeFrom(cp)))
					if err != nil || !bytes.Equal(resumed, want[cp.UncompressedOffset:]) {
						t.Fatalf("cp[%d] (uncomp=%d): resume err=%v len=%d want=%d",
							i, cp.UncompressedOffset, err, len(resumed), len(want[cp.UncompressedOffset:]))
					}
				}
			})
		}
	})

	// Truncated large stored block returns partial data and io.ErrUnexpectedEOF.
	t.Run("TruncatedLargeStored", func(t *testing.T) {
		payload := bytes.Repeat([]byte("0123456789abcdef"), 4096)[:65535]
		full := appendStored(nil, payload, true)
		got, err := io.ReadAll(NewReader(bytes.NewReader(full[:5+40000])))
		if err != io.ErrUnexpectedEOF {
			t.Fatalf("err = %v, want io.ErrUnexpectedEOF", err)
		}
		if !bytes.Equal(got, payload[:40000]) {
			t.Fatalf("partial output mismatch: got %d bytes", len(got))
		}
	})

	// Mixed transitions across linear/wrapped boundaries. Positive block sizes
	// emit stored blocks; negative sizes emit Huffman+Flush blocks. Each case
	// ends with a trailing Huffman block referencing both ends of the 32 KiB window.
	t.Run("MixedLinearWrappedTransitions", func(t *testing.T) {
		for idx, tc := range []struct {
			name   string
			preset int
			blocks []int
		}{
			{"PresetDict_Stored650_Huffman", 4600, []int{650}},
			{"Huffman40K_Stored16Kx3_Huffman", 0, []int{-40000, 16384, 16384, 16384}},
			{"Huffman40K_Stored500_Huffman", 0, []int{-40000, 500}},
			{"Dict32K_Stored16K_Huffman", 32768, []int{16384}},
			{"Dict20K_Stored16K_Huffman", 20000, []int{16384}},
			{"Stored65535_Stored16K_Huffman", 0, []int{65535, 16384}},
			{"Stored32600_Huffman", 0, []int{32600}},
		} {
			t.Run(tc.name, func(t *testing.T) {
				var preset, hist, stream, want []byte
				seed := byte(idx*10 + 1)
				if tc.preset > 0 {
					preset = mkData(tc.preset, seed)
					hist = append(hist, preset...)
					seed++
				}
				for _, sz := range tc.blocks {
					if sz < 0 {
						blk := mkData(-sz, seed)
						win := hist[max(0, len(hist)-maxMatchOffset):]
						stream = append(stream, compressBlock(win, blk, false)...)
						hist = append(hist, blk...)
						want = append(want, blk...)
					} else {
						blk := mkData(sz, seed)
						stream = appendStored(stream, blk, false)
						hist = append(hist, blk...)
						want = append(want, blk...)
					}
					seed++
				}
				win := hist[max(0, len(hist)-maxMatchOffset):]
				h2 := append(bytes.Clone(win[:min(4000, len(win))]), win[max(0, len(win)-4000):]...)
				stream = append(stream, compressBlock(win, h2, true)...)
				want = append(want, h2...)

				for _, rt := range inflateTestReaders {
					var r io.ReadCloser
					if preset != nil {
						r = NewReaderDict(rt.mk(stream), preset)
					} else {
						r = NewReader(rt.mk(stream))
					}
					got, err := io.ReadAll(r)
					if err != nil || !bytes.Equal(got, want) {
						t.Fatalf("%s: err=%v len=%d want=%d", rt.name, err, len(got), len(want))
					}
				}
			})
		}
	})

	// Non-periodic wrapped history with explicit dist=32768 + short fixed
	// matches and empty/non-empty/corrupt/truncated dynamic blocks.
	pack := func(pad bool, segs ...[2]uint64) []byte {
		var b []byte
		var acc uint64
		var nb uint
		for _, s := range segs {
			acc |= (s[0] & ((uint64(1) << s[1]) - 1)) << nb
			for nb += uint(s[1]); nb >= 8; nb -= 8 {
				b = append(b, byte(acc))
				acc >>= 8
			}
		}
		if pad && nb > 0 {
			b = append(b, byte(acc))
		}
		return b
	}
	// Dynamic headers: 1-sym EOB (0=EOB, 1=invalid, 89b) and 15-bit subtable
	// (lit[0]=1b 0, lit[14]=15b 0x3FFF, EOB=15b 0x7FFF, 168b byte-aligned).
	dyn1 := func(fin uint64, tail ...[2]uint64) [][2]uint64 {
		return append([][2]uint64{{fin | 4 | (14 << 13), 17}, {(1 << 6) | (1 << 51), 54}, {0xEBEB, 18}}, tail...)
	}
	dyn15 := func(fin uint64, tail ...[2]uint64) [][2]uint64 {
		return append([][2]uint64{
			{fin | 4 | (15 << 13), 17}, {0o500, 9}, {0o444444444444444, 45}, {5, 3},
			{0xE6A2C48, 28}, {0x7B3D591, 28}, {0x0F | (0x1F << 5) | (117 << 10), 17}, {0x1F | (102 << 5) | (0x0F << 12) | (8 << 17), 21},
		}, tail...)
	}
	// Final fixed block: dist=32768(len 10), dist=15(len 5), dist=4(len 10), EOB.
	fixedMatches := [][2]uint64{{3 | (0x08 << 3) | (0x17 << 10) | ((32768 - 24577) << 15), 28}, {0x60 | (0x1C << 7) | (2 << 12) | (0x08 << 14) | (0x18 << 21), 33}}

	t.Run("NonPeriodicAndEmptyDynamic", func(t *testing.T) {
		raw := make([]byte, 3*16384+1)
		for i, s := 0, uint32(0x9e3779b9); i < len(raw); i++ {
			s ^= s << 13
			s ^= s >> 17
			s ^= s << 5
			raw[i] = byte(s)
		}
		pfx := appendStored(appendStored(appendStored(nil, raw[:16384], false), raw[16384:32768], false), raw[32768:49152], false)
		cat := func(parts ...[]byte) []byte { return bytes.Join(parts, nil) }
		for _, tc := range []struct {
			name   string
			stream []byte
			ok, cb bool
		}{
			{"Stored16Kx3_Fixed", cat(pfx, pack(true, fixedMatches...)), true, false},
			{"Stored16Kx3_EmptyDyn_Stored1B_EmptyDyn_Fixed", cat(pfx, pack(true, dyn1(0, [2]uint64{0, 4})...), []byte{1, 0, 0xfe, 0xff, raw[49152]}, pack(true, dyn15(0, append([][2]uint64{{0x7FFF, 15}}, fixedMatches...)...)...)), true, true},
			{"EmptyDyn15b", cat(pfx, pack(true, dyn15(1, [2]uint64{0x7FFF, 15})...)), true, true},
			{"Lit15b", cat(pfx, pack(true, dyn15(1, [2]uint64{0x3FFF, 15}, [2]uint64{0x7FFF, 15})...)), true, false},
			{"AllZeroLit", cat(pfx, pack(true, [2]uint64{1 | 4 | (14 << 13), 17}, [2]uint64{(1 << 6) | (1 << 51), 54}, [2]uint64{0xEBED, 18})), false, false},
			{"OneSymInvalid", cat(pfx, pack(true, dyn1(1, [2]uint64{1, 1})...)), false, false},
			{"TruncSubtable", cat(pfx, pack(false, append(dyn1(0, [2]uint64{0, 1}), dyn15(1, [2]uint64{0x3FFF, 14})...)...)), false, false},
		} {
			t.Run(tc.name, func(t *testing.T) {
				want, wantErr := io.ReadAll(stdflate.NewReader(bytes.NewReader(tc.stream)))
				if tc.ok != (wantErr == nil) {
					t.Fatalf("stdlib err=%v, wantOK=%v", wantErr, tc.ok)
				}
				for _, rt := range inflateTestReaders {
					got, err := io.ReadAll(NewReader(rt.mk(tc.stream)))
					if err != wantErr || (wantErr == nil && !bytes.Equal(got, want)) {
						t.Fatalf("%s: err=%v wantErr=%v len=%d want=%d", rt.name, err, wantErr, len(got), len(want))
					}
				}
				if tc.cb {
					br := bytes.NewReader(append(bytes.Clone(tc.stream), "TRAILER!"...))
					var lastCP InflateCheckpoint
					got, err := io.ReadAll(NewReaderOpts(struct{ Reader }{br}, WithEobCallback(func(cp InflateCheckpoint) {
						cp.Window = bytes.Clone(cp.Window)
						lastCP = cp
					})))
					if err != nil || !bytes.Equal(got, want) || !lastCP.Final || !bytes.Equal(lastCP.Window, want[len(want)-maxMatchOffset:]) || br.Len() != 8 {
						t.Fatalf("cb/trailer err=%v final=%v rem=%d", err, lastCP.Final, br.Len())
					}
				}
			})
		}
	})

	// Empty, corrupt, and zero-byte streams must behave safely across Read,
	// WriteTo, Reset, and EOB callbacks before any dictionary data is written.
	t.Run("LazyNilHistSafety", func(t *testing.T) {
		for _, tc := range []struct {
			name    string
			input   []byte
			wantErr error
		}{
			{"empty", nil, io.ErrUnexpectedEOF},
			{"reservedBlockType", []byte{0x06}, CorruptInputError(1)},
			{"badStoredLen", []byte{0x00, 0x01, 0x00, 0x00, 0x00}, CorruptInputError(5)},
			{"zeroByteFinalStored", []byte{0x01, 0x00, 0x00, 0xff, 0xff}, nil},
			{"emptyFinalFixed", []byte{0x03, 0x00}, nil},
			{"emptyFinalDynamic1Bit", pack(true, dyn1(1, [2]uint64{0, 1})...), nil},
			{"emptyFinalDynamic15Bit", pack(true, dyn15(1, [2]uint64{0x7FFF, 15})...), nil},
		} {
			t.Run(tc.name, func(t *testing.T) {
				var cbCalled bool
				r := NewReaderOpts(bytes.NewReader(tc.input), WithEobCallback(func(cp InflateCheckpoint) {
					cbCalled = true
					if len(cp.Window) != 0 || cp.UncompressedOffset != 0 {
						t.Errorf("unexpected cp: win=%d off=%d", len(cp.Window), cp.UncompressedOffset)
					}
				}))
				got, err := io.ReadAll(r)
				if err != tc.wantErr || len(got) != 0 {
					t.Fatalf("ReadAll: got %d bytes err=%v, want 0 err=%v", len(got), err, tc.wantErr)
				}
				if tc.wantErr == nil {
					if !cbCalled {
						t.Fatalf("expected EOB callback on %s", tc.name)
					}
					br := bytes.NewReader(append(bytes.Clone(tc.input), "TRAILER!"...))
					if g2, err := io.ReadAll(NewReader(struct{ Reader }{br})); err != nil || len(g2) != 0 || br.Len() != 8 {
						t.Fatalf("trailer: got %d err=%v rem=%d", len(g2), err, br.Len())
					}
				}
				d := r.(*decompressor)
				if err := d.Reset(bytes.NewReader(tc.input), nil); err != nil {
					t.Fatal(err)
				}
				n, err := d.WriteTo(io.Discard)
				if err != tc.wantErr || n != 0 {
					t.Fatalf("WriteTo: n=%d err=%v, want 0 err=%v", n, err, tc.wantErr)
				}
			})
		}
	})
}

func runDecodeFastVariants(t *testing.T, fn func(*testing.T)) {
	t.Helper()
	t.Run("default", fn)
	if decodeFastAsmEnabled && cpuinfo.HasBMI2() {
		t.Run("noBMI2", func(t *testing.T) {
			defer cpuinfo.DisableBMI2()()
			fn(t)
		})
	}
}

type testBitBuf struct {
	buf []byte
	acc uint64
	nb  uint
}

func (b *testBitBuf) write(val uint64, n uint) {
	b.acc |= (val & ((uint64(1) << n) - 1)) << b.nb
	for b.nb += n; b.nb >= 8; b.nb -= 8 {
		b.buf = append(b.buf, byte(b.acc))
		b.acc >>= 8
	}
}

func (b *testBitBuf) finish(padBytes int) []byte {
	if b.nb > 0 {
		b.buf = append(b.buf, byte(b.acc))
		b.acc, b.nb = 0, 0
	}
	for range padBytes {
		b.buf = append(b.buf, 0)
	}
	return b.buf
}

func canonicalCodes(lens []uint8) []uint16 {
	var blCount [maxCodeLen + 1]int
	for _, l := range lens {
		if l > 0 {
			blCount[l]++
		}
	}
	var nextCode [maxCodeLen + 1]uint16
	var code uint16
	for l := 1; l <= maxCodeLen; l++ {
		code = (code + uint16(blCount[l-1])) << 1
		nextCode[l] = code
	}
	rev := make([]uint16, len(lens))
	for sym, l := range lens {
		if l > 0 {
			c := nextCode[l]
			nextCode[l]++
			rev[sym] = bits.Reverse16(c) >> (16 - l)
		}
	}
	return rev
}

func encodeFixedSym(b *testBitBuf, sym int) {
	switch {
	case sym < 144:
		b.write(uint64(bits.Reverse8(uint8(0x30+sym))), 8)
	case sym < 256:
		b.write(uint64(bits.Reverse16(uint16(0x190+(sym-144)))>>7), 9)
	case sym < 280:
		b.write(uint64(bits.Reverse8(uint8(sym-256))>>1), 7)
	default:
		b.write(uint64(bits.Reverse8(uint8(0xc0+(sym-280)))), 8)
	}
}

func encodeMatch(b *testBitBuf, emitSym func(int), emitDist func(int), length, dist int) {
	// Find length symbol 257..285.
	var lSym int
	if length == 258 {
		lSym = 285
	} else {
		for s := 257; s < 285; s++ {
			base := int(inflateLenBase[s-257])
			extra := uint(lengthExtraBits[s-257])
			if length >= base && length < base+(1<<extra) {
				lSym = s
				break
			}
		}
	}
	emitSym(lSym)
	if extra := uint(lengthExtraBits[lSym-257]); extra > 0 {
		b.write(uint64(length-int(inflateLenBase[lSym-257])), extra)
	}
	// Find distance symbol 0..29.
	var dSym int
	for s := range 30 {
		base := int(distBase[s])
		extra := uint(distExtraBits[s])
		if dist >= base && dist < base+(1<<extra) {
			dSym = s
			break
		}
	}
	emitDist(dSym)
	if extra := uint(distExtraBits[dSym]); extra > 0 {
		b.write(uint64(dist-int(distBase[dSym])), extra)
	}
}

func encodeFixedDist(b *testBitBuf, dSym int) {
	b.write(uint64(bits.Reverse8(uint8(dSym))>>3), 5)
}

// makeSubtableFixture builds a 15-bit litlen table and a 15-bit distance table
// exercising both root and subtable paths, reserved invalid symbols (286, 30),
// and missing invalid codes.
func makeSubtableFixture(t *testing.T) (litTable, distTable, []uint8, []uint16, []uint8, []uint16) {
	t.Helper()
	litLens := make([]uint8, 288)
	litLens['A'] = 2
	litLens['B'] = 2
	litLens['C'] = 3
	litLens[256] = 3 // EOB
	litLens[257] = 3 // len 3
	// Symbols 4..13 have lengths 4..13 (so 8, 9, 10 are 8/9/10-bit root literals).
	for i := 4; i <= 13; i++ {
		litLens[i] = uint8(i)
	}
	litLens['Z'] = 15
	litLens[284] = 15 // len 227..257 (5 extra bits, worst-case 48-bit match with dist 29)
	litLens[286] = 15 // reserved invalid litlen symbol
	litLens[287] = 15
	var lt litTable
	if !lt.init(litLens) {
		t.Fatal("subtable litTable.init failed")
	}

	distLens := make([]uint8, 32)
	distLens[0] = 1 // dist 1
	for i := 2; i <= 13; i++ {
		distLens[i] = uint8(i)
	}
	distLens[28] = 15
	distLens[29] = 15 // dist 24577..32768 (13 extra bits, worst-case 28-bit dist)
	distLens[30] = 15 // reserved invalid dist symbol
	distLens[31] = 15
	var dt distTable
	if !dt.init(distLens) {
		t.Fatal("subtable distTable.init failed")
	}
	return lt, dt, litLens, canonicalCodes(litLens), distLens, canonicalCodes(distLens)
}

func runDecodeFastCanary(
	t *testing.T,
	pbuf []byte, pos int, fb uint64, fnb uint,
	prefix []byte, limit int,
	litTab *[litTableSize]uint32, distTab *[distTableSize]uint32,
) (int, uint64, uint, int, fastStatus, []byte) {
	t.Helper()
	const canary, pad = 0x5a, 64
	histLen := limit + dictPad
	backing := bytes.Repeat([]byte{canary}, pad+histLen+pad)
	hist := backing[pad : pad+histLen : pad+histLen]
	copy(hist, prefix)

	aPos, aFb, aFnb, aWr, aSt := decodeFast(pbuf, pos, fb, fnb, hist, len(prefix), limit, litTab, distTab)

	if i := slices.IndexFunc(backing[:pad], func(b byte) bool { return b != canary }); i >= 0 {
		t.Fatalf("pre-canary corrupted at %d: 0x%02x", i, backing[i])
	}
	if i := slices.IndexFunc(backing[pad+histLen:], func(b byte) bool { return b != canary }); i >= 0 {
		t.Fatalf("post-canary corrupted at +%d: 0x%02x", i, backing[pad+histLen+i])
	}
	if aFnb > 7 || (aFb>>aFnb) != 0 || aPos < 0 || aPos > len(pbuf) {
		t.Fatalf("invalid asm bit/pos invariant: pos=%d/%d fb=0x%x fnb=%d", aPos, len(pbuf), aFb, aFnb)
	}
	return aPos, aFb, aFnb, aWr, aSt, hist[:aWr]
}

func checkDecodeFastExact(
	t *testing.T,
	pbuf []byte, pos int, fb uint64, fnb uint,
	prefix []byte, limit int,
	litTab *[litTableSize]uint32, distTab *[distTableSize]uint32,
	wantStatus fastStatus,
) {
	t.Helper()
	goHist := make([]byte, limit+dictPad)
	copy(goHist, prefix)

	gPos, gFb, gFnb, gWr, gSt := decodeFastGo(pbuf, pos, fb, fnb, goHist, len(prefix), limit, litTab, distTab)
	aPos, aFb, aFnb, aWr, aSt, aOut := runDecodeFastCanary(t, pbuf, pos, fb, fnb, prefix, limit, litTab, distTab)

	if aSt != wantStatus {
		t.Fatalf("status=%d, want %d (go=%d)", aSt, wantStatus, gSt)
	}
	if aSt != gSt || aPos != gPos || aFb != gFb || aFnb != gFnb || aWr != gWr || !bytes.Equal(aOut, goHist[:gWr]) {
		t.Fatalf("asm vs go mismatch:\nasm=(pos=%d fb=0x%x fnb=%d wr=%d st=%d)\ngo =(pos=%d fb=0x%x fnb=%d wr=%d st=%d)",
			aPos, aFb, aFnb, aWr, aSt, gPos, gFb, gFnb, gWr, gSt)
	}
}

func TestDecodeFastAsm(t *testing.T) {
	fixedHuffmanDecoderInit()

	t.Run("dist_len_matrix", func(t *testing.T) {
		dists := []int{1, 2, 3, 4, 5, 6, 7, 8, 9, 15, 16, 17, 32, 256, 4096, 32768}
		lens := []int{3, 4, 7, 8, 9, 15, 16, 17, 31, 32, 33, 64, 128, 258}
		prefix := make([]byte, 32768)
		for i := range prefix {
			prefix[i] = byte(i*131 + i/7 + 1)
		}
		runDecodeFastVariants(t, func(t *testing.T) {
			for _, d := range dists {
				for _, l := range lens {
					var b testBitBuf
					// 3 literals before the match exercises literal unroll + match fallthrough
					// at the exact wrPos = limit-1 boundary on the tightest canary test.
					for _, c := range []int{'x', 'y', 'z'} {
						encodeFixedSym(&b, c)
					}
					encodeMatch(&b, func(s int) { encodeFixedSym(&b, s) }, func(s int) { encodeFixedDist(&b, s) }, l, d)
					encodeFixedSym(&b, 256)
					pbuf := b.finish(32)
					checkDecodeFastExact(t, pbuf, 0, 0, 0, prefix, len(prefix)+512, &fixedLitTable.table, &fixedDistTable.table, fastEOB)
				}
			}
			// Tightest output boundary: wrPos = limit-1 followed by 3 literals + 258B match.
			for _, d := range []int{1, 2, 3, 4, 5, 6, 7, 8, 15, 16, 32, 32768} {
				var b testBitBuf
				for _, c := range []int{'a', 'b', 'c'} {
					encodeFixedSym(&b, c)
				}
				encodeMatch(&b, func(s int) { encodeFixedSym(&b, s) }, func(s int) { encodeFixedDist(&b, s) }, 258, d)
				encodeFixedSym(&b, 256)
				pbuf := b.finish(32)
				limit := len(prefix) + 1
				goHist := make([]byte, len(prefix)+300+dictPad)
				copy(goHist, prefix)
				_, _, _, gWr, gSt := decodeFastGo(pbuf, 0, 0, 0, goHist, len(prefix), len(prefix)+300, &fixedLitTable.table, &fixedDistTable.table)
				if gSt != fastEOB {
					t.Fatalf("ref status=%d, want fastEOB", gSt)
				}
				aPos, aFb, aFnb, aWr, aSt, aOut := runDecodeFastCanary(t, pbuf, 0, 0, 0, prefix, limit, &fixedLitTable.table, &fixedDistTable.table)
				if aSt != fastFlush || aWr < limit || aWr > gWr || !bytes.Equal(aOut, goHist[:aWr]) {
					t.Fatalf("d=%d tight flush mismatch: st=%d wr=%d/%d", d, aSt, aWr, gWr)
				}
				// Continue from returned state to verify exact completion to EOB.
				contHist := make([]byte, len(prefix)+300+dictPad)
				copy(contHist, aOut)
				_, _, _, cWr, cSt := decodeFastGo(pbuf, aPos, aFb, aFnb, contHist, aWr, len(prefix)+300, &fixedLitTable.table, &fixedDistTable.table)
				if cSt != fastEOB || cWr != gWr || !bytes.Equal(contHist[:cWr], goHist[:gWr]) {
					t.Fatalf("d=%d continuation mismatch: st=%d wr=%d/%d", d, cSt, cWr, gWr)
				}
			}
		})
	})

	t.Run("lit_unroll_subtables_corrupt", func(t *testing.T) {
		lt, dt, lLens, lCodes, dLens, dCodes := makeSubtableFixture(t)
		emitLit := func(b *testBitBuf, sym int) { b.write(uint64(lCodes[sym]), uint(lLens[sym])) }
		emitDst := func(b *testBitBuf, sym int) { b.write(uint64(dCodes[sym]), uint(dLens[sym])) }
		prefix := make([]byte, 32768)
		for i := range prefix {
			prefix[i] = byte(i*29 + 7)
		}
		shiftInitBits := func(raw []byte, initFnb uint) ([]byte, uint64) {
			if initFnb == 0 {
				return raw, 0
			}
			fb0 := uint64(raw[0]) & ((uint64(1) << initFnb) - 1)
			pbuf := make([]byte, len(raw)-1)
			for i := range pbuf {
				pbuf[i] = byte((uint16(raw[i]) | uint16(raw[i+1])<<8) >> initFnb)
			}
			return pbuf, fb0
		}

		// Table with EOB (sym 256) in a 15-bit subtable (> litRootBits) to cover
		// _lit_sub_non_lit EOB dispatch directly.
		subEOBLens := make([]uint8, 288)
		subEOBLens['A'] = 1
		for i := 2; i <= 15; i++ {
			subEOBLens[i] = uint8(i)
		}
		subEOBLens[256] = 15
		var subEOBLit litTable
		if !subEOBLit.init(subEOBLens) {
			t.Fatal("subtable EOB litTable.init failed")
		}
		subEOBCodes := canonicalCodes(subEOBLens)

		runDecodeFastVariants(t, func(t *testing.T) {
			for nLit := 0; nLit <= 5; nLit++ {
				for _, initFnb := range []uint{0, 1, 3, 7} {
					cases := []struct {
						name   string
						prefix []byte
						status fastStatus
						emit   func(*testBitBuf)
					}{
						{"eob", prefix[:64], fastEOB, func(b *testBitBuf) { emitLit(b, 256) }},
						{"root_match_d1", prefix[:64], fastEOB, func(b *testBitBuf) {
							emitLit(b, 257)
							emitDst(b, 0)
							emitLit(b, 256)
						}},
						{"subtable_lit_then_eob", prefix[:64], fastEOB, func(b *testBitBuf) {
							emitLit(b, 'Z')
							emitLit(b, 'A')
							emitLit(b, 256)
						}},
						{"subtable_len_and_dist_48bit", prefix, fastEOB, func(b *testBitBuf) {
							emitLit(b, 284)
							b.write(30, 5) // len = 227 + 30 = 257 (15+5+15+13 = 48-bit match)
							emitDst(b, 29)
							b.write(32768-24577, 13)
							emitLit(b, 256)
						}},
						{"invalid_lit_reserved_286", prefix[:64], fastCorrupt, func(b *testBitBuf) { emitLit(b, 286) }},
						{"invalid_lit_reserved_287", prefix[:64], fastCorrupt, func(b *testBitBuf) { emitLit(b, 287) }},
						{"invalid_dist_reserved_30", prefix[:64], fastCorrupt, func(b *testBitBuf) {
							emitLit(b, 257)
							emitDst(b, 30)
						}},
						{"invalid_dist_reserved_31", prefix[:64], fastCorrupt, func(b *testBitBuf) {
							emitLit(b, 257)
							emitDst(b, 31)
						}},
						{"oob_dist_exact", prefix[:10], fastCorrupt, func(b *testBitBuf) {
							emitLit(b, 257)
							emitDst(b, 29)
							b.write(0, 13)
						}},
					}
					for _, tc := range cases {
						var b testBitBuf
						for i := range nLit {
							if i&1 == 0 {
								emitLit(&b, 'A')
							} else {
								emitLit(&b, 'B')
							}
						}
						tc.emit(&b)
						pbuf, fb0 := shiftInitBits(b.finish(33), initFnb)
						checkDecodeFastExact(t, pbuf, 0, fb0, initFnb, tc.prefix, len(tc.prefix)+512, &lt.table, &dt.table, tc.status)
					}
					// Subtable EOB across all literal unroll slots and initial bit offsets.
					var bSubEOB testBitBuf
					for range nLit {
						bSubEOB.write(uint64(subEOBCodes['A']), uint(subEOBLens['A']))
					}
					bSubEOB.write(uint64(subEOBCodes[256]), uint(subEOBLens[256]))
					pbuf, fb0 := shiftInitBits(bSubEOB.finish(33), initFnb)
					checkDecodeFastExact(t, pbuf, 0, fb0, initFnb, prefix[:64], 512, &subEOBLit.table, &dt.table, fastEOB)
				}
			}
			// Slot-0 8/9/10-bit root literal followed by true 48-bit subtable match:
			//   - 8-bit lit (initFnb=0): fnb=48 -> subtable shift fnb==38 (skips refill) -> fnb==0 before post-match refill
			//   - 9/10-bit lit (initFnb=0): fnb=47/46 -> subtable shift fnb=37/36 < 38 (takes subtable refill)
			for _, leadLit := range []int{8, 9, 10} {
				for _, initFnb := range []uint{0, 1, 3, 7} {
					var b testBitBuf
					emitLit(&b, leadLit)
					emitLit(&b, 284)
					b.write(30, 5)
					emitDst(&b, 29)
					b.write(32768-24577, 13)
					emitLit(&b, 'A')
					emitLit(&b, 256)
					pbuf, fb0 := shiftInitBits(b.finish(33), initFnb)
					checkDecodeFastExact(t, pbuf, 0, fb0, initFnb, prefix, len(prefix)+512, &lt.table, &dt.table, fastEOB)
				}
			}
			// Degenerate 1-symbol lit table (code 1 = invalid) and empty dist table (codeLen 0 = invalid).
			var oneLit litTable
			oneLens := make([]uint8, 288)
			oneLens[256] = 1
			if !oneLit.init(oneLens) {
				t.Fatal("1-sym litTable.init failed")
			}
			var emptyDist distTable
			if !emptyDist.init(make([]uint8, 32)) {
				t.Fatal("empty distTable.init failed")
			}
			p1 := append([]byte{1}, make([]byte, 32)...)
			checkDecodeFastExact(t, p1, 0, 0, 0, prefix[:64], 512, &oneLit.table, &emptyDist.table, fastCorrupt)
			var bEmpty testBitBuf
			emitLit(&bEmpty, 257)
			checkDecodeFastExact(t, bEmpty.finish(32), 0, 0, 0, prefix[:64], 512, &lt.table, &emptyDist.table, fastCorrupt)
		})
	})

	t.Run("slack_boundaries", func(t *testing.T) {
		var b testBitBuf
		for i := range 200 {
			encodeFixedSym(&b, 'a'+(i%26))
		}
		encodeFixedSym(&b, 256)
		full := b.finish(32)
		refHist := make([]byte, 1024+dictPad)
		_, _, _, refWr, refSt := decodeFastGo(full, 0, 0, 0, refHist, 0, 1024, &fixedLitTable.table, &fixedDistTable.table)
		if refSt != fastEOB || refWr != 200 {
			t.Fatalf("ref: st=%d wr=%d", refSt, refWr)
		}
		runDecodeFastVariants(t, func(t *testing.T) {
			for _, inLen := range []int{0, 1, 7, 8, 15, 16, 23, 24, 25, 31, 32, 48, len(full)} {
				for _, lim := range []int{0, 1, 2, 3, 4, 5, 16, 256} {
					hist := make([]byte, lim+dictPad)
					pos, fb, fnb, wr, st := decodeFast(full[:inLen], 0, 0, 0, hist, 0, lim, &fixedLitTable.table, &fixedDistTable.table)
					if fnb > 7 || (fb>>fnb) != 0 || pos < 0 || pos > inLen {
						t.Fatalf("inLen=%d lim=%d invalid state: pos=%d fb=0x%x fnb=%d", inLen, lim, pos, fb, fnb)
					}
					if wr > refWr || !bytes.Equal(hist[:wr], refHist[:wr]) {
						t.Fatalf("inLen=%d lim=%d output mismatch at wr=%d", inLen, lim, wr)
					}
					if st == fastCorrupt {
						t.Fatalf("inLen=%d lim=%d unexpected corrupt", inLen, lim)
					}
					switch {
					case lim == 0:
						if st != fastFlush || wr != 0 || pos != 0 {
							t.Fatalf("inLen=%d lim=0: st=%d wr=%d pos=%d, want fastFlush/0/0", inLen, st, wr, pos)
						}
					case inLen < fastInputSlack:
						if st != fastMoreInput || wr != 0 || pos != 0 {
							t.Fatalf("inLen=%d lim=%d: st=%d wr=%d pos=%d, want fastMoreInput/0/0", inLen, lim, st, wr, pos)
						}
					default:
						if wr <= 0 || pos <= 0 {
							t.Fatalf("inLen=%d lim=%d: expected progress, got wr=%d pos=%d st=%d", inLen, lim, wr, pos, st)
						}
					}
					if st != fastEOB {
						cont := make([]byte, 1024+dictPad)
						copy(cont, hist[:wr])
						_, _, _, cWr, cSt := decodeFastGo(full, pos, fb, fnb, cont, wr, 1024, &fixedLitTable.table, &fixedDistTable.table)
						if cSt != fastEOB || cWr != refWr || !bytes.Equal(cont[:cWr], refHist[:refWr]) {
							t.Fatalf("inLen=%d lim=%d continuation failed: st=%d wr=%d/%d", inLen, lim, cSt, cWr, refWr)
						}
					}
				}
			}
			// Direct non-zero pos calls at exact fastInputSlack and fastInputSlack-1 boundaries.
			for _, startPos := range []int{1, 7, 16} {
				padded := append(bytes.Repeat([]byte{0xff}, startPos), full...)
				hist := make([]byte, 64+dictPad)
				// len(pbuf)-pos == fastInputSlack-1 -> fastMoreInput without advancing wr/pos.
				pos, fb, fnb, wr, st := decodeFast(padded[:startPos+fastInputSlack-1], startPos, 0, 0, hist, 0, 64, &fixedLitTable.table, &fixedDistTable.table)
				if st != fastMoreInput || wr != 0 || pos != startPos || fb != 0 || fnb != 0 {
					t.Fatalf("startPos=%d rem=%d: st=%d wr=%d pos=%d fb=0x%x fnb=%d, want fastMoreInput/0/%d",
						startPos, fastInputSlack-1, st, wr, pos, fb, fnb, startPos)
				}
				// len(pbuf)-pos == fastInputSlack -> must enter loop and make progress.
				pos, fb, fnb, wr, st = decodeFast(padded[:startPos+fastInputSlack], startPos, 0, 0, hist, 0, 64, &fixedLitTable.table, &fixedDistTable.table)
				if st == fastCorrupt || wr <= 0 || pos <= startPos || pos > startPos+fastInputSlack || fnb > 7 || (fb>>fnb) != 0 || !bytes.Equal(hist[:wr], refHist[:wr]) {
					t.Fatalf("startPos=%d rem=%d: st=%d wr=%d pos=%d fb=0x%x fnb=%d", startPos, fastInputSlack, st, wr, pos, fb, fnb)
				}
				cont := make([]byte, 1024+dictPad)
				copy(cont, hist[:wr])
				_, _, _, cWr, cSt := decodeFastGo(full, pos-startPos, fb, fnb, cont, wr, 1024, &fixedLitTable.table, &fixedDistTable.table)
				if cSt != fastEOB || cWr != refWr || !bytes.Equal(cont[:cWr], refHist[:refWr]) {
					t.Fatalf("startPos=%d continuation failed: st=%d wr=%d/%d", startPos, cSt, cWr, refWr)
				}
			}
			// Verify precondition guards panic on invalid dictionary or bit-buffer bounds.
			if decodeFastAsmEnabled {
				for _, fn := range []func(){
					func() {
						decodeFast(full, 0, 0, 0, make([]byte, dictPad), -1, 0, &fixedLitTable.table, &fixedDistTable.table)
					},
					func() {
						decodeFast(full, 0, 0, 0, make([]byte, dictPad), 0, -1, &fixedLitTable.table, &fixedDistTable.table)
					},
					func() {
						decodeFast(full, 0, 0, 0, make([]byte, dictPad), 0, 1, &fixedLitTable.table, &fixedDistTable.table)
					},
					func() {
						decodeFast(full, -1, 0, 0, make([]byte, 16+dictPad), 0, 16, &fixedLitTable.table, &fixedDistTable.table)
					},
					func() {
						decodeFast(full, 0, 0, 8, make([]byte, 16+dictPad), 0, 16, &fixedLitTable.table, &fixedDistTable.table)
					},
				} {
					panicked := false
					func() {
						defer func() { panicked = recover() != nil }()
						fn()
					}()
					if !panicked {
						t.Fatal("expected guard panic on invalid decodeFast preconditions")
					}
				}
			}
		})
	})

	t.Run("levels_e2e", func(t *testing.T) {
		raw := make([]byte, 128<<10)
		for i := range raw {
			if i%512 < 64 {
				raw[i] = byte('A' + (i/64)%26)
			} else if i%512 < 192 {
				raw[i] = raw[i-(1+(i%15))]
			} else {
				raw[i] = byte((i*37 + i/13) ^ (i >> 5))
			}
		}
		dict := raw[:8192]
		levels := []int{HuffmanOnly, BestSpeed, 3, 6, BestCompression, UltraCompression}
		compressed := make([][]byte, len(levels))
		for i, lvl := range levels {
			var comp bytes.Buffer
			w, err := NewWriter(&comp, lvl)
			if err != nil {
				t.Fatalf("lvl %d: %v", lvl, err)
			}
			if _, err := w.Write(raw); err != nil {
				t.Fatalf("lvl %d write: %v", lvl, err)
			}
			if err := w.Close(); err != nil {
				t.Fatalf("lvl %d close: %v", lvl, err)
			}
			compressed[i] = comp.Bytes()
		}
		var dictComp bytes.Buffer
		w, err := NewWriterDict(&dictComp, DefaultCompression, dict)
		if err != nil {
			t.Fatal(err)
		}
		for off := 0; off < len(raw); off += 16384 {
			if _, err := w.Write(raw[off:min(off+16384, len(raw))]); err != nil {
				t.Fatal(err)
			}
			if err := w.Flush(); err != nil {
				t.Fatal(err)
			}
		}
		if err := w.Close(); err != nil {
			t.Fatal(err)
		}
		runDecodeFastVariants(t, func(t *testing.T) {
			for i, lvl := range levels {
				for _, rt := range inflateTestReaders {
					got, err := io.ReadAll(NewReader(rt.mk(compressed[i])))
					if err != nil || !bytes.Equal(got, raw) {
						t.Fatalf("lvl %d %s: err=%v len=%d/%d", lvl, rt.name, err, len(got), len(raw))
					}
				}
			}
			for _, rt := range inflateTestReaders {
				got, err := io.ReadAll(NewReaderDict(rt.mk(dictComp.Bytes()), dict))
				if err != nil || !bytes.Equal(got, raw) {
					t.Fatalf("dict %s: err=%v len=%d/%d", rt.name, err, len(got), len(raw))
				}
			}
		})
	})

	t.Run("non_final_eob_at_limit", func(t *testing.T) {
		// Non-final Huffman block ending with EOB at wrPos in [limit, limit+2]
		// (1..3 unrolled literals past limit-1), followed by a Huffman or Stored block.
		const win = 32768
		dict := make([]byte, win)
		for i := range dict {
			dict[i] = byte(i*53 + i/11 + 3)
		}
		preMatchBytes := (2*win - dictPad) - 1 - win // lands wrPos at limit-1
		tailBytes := make([]byte, 48)
		for i := range tailBytes {
			tailBytes[i] = byte(0x80 + i)
		}

		runDecodeFastVariants(t, func(t *testing.T) {
			for _, extraLits := range []int{1, 2, 3} {
				for _, followStored := range []bool{false, true} {
					var b testBitBuf
					var want []byte
					b.write(0, 1) // BFINAL=0
					b.write(1, 2) // BTYPE=01 (fixed Huffman)
					for rem := preMatchBytes; rem > 0; {
						n := min(rem, 258)
						encodeMatch(&b, func(s int) { encodeFixedSym(&b, s) }, func(s int) { encodeFixedDist(&b, s) }, n, win)
						for range n {
							if idx := len(want) - win; idx < 0 {
								want = append(want, dict[win+idx])
							} else {
								want = append(want, want[idx])
							}
						}
						rem -= n
					}
					for i := range extraLits {
						c := byte('X' + i)
						encodeFixedSym(&b, int(c))
						want = append(want, c)
					}
					encodeFixedSym(&b, 256) // EOB with wrPos == limit + extraLits - 1

					if followStored {
						b.write(1, 1) // BFINAL=1
						b.write(0, 2) // BTYPE=00 (stored)
						if b.nb > 0 {
							b.write(0, 8-b.nb)
						}
						b.write(uint64(len(tailBytes)), 16)
						b.write(uint64(^uint16(len(tailBytes))), 16)
						for _, c := range tailBytes {
							b.write(uint64(c), 8)
						}
						want = append(want, tailBytes...)
					} else {
						b.write(1, 1) // BFINAL=1
						b.write(1, 2) // BTYPE=01 (fixed Huffman)
						encodeMatch(&b, func(s int) { encodeFixedSym(&b, s) }, func(s int) { encodeFixedDist(&b, s) }, 64, 64)
						want = append(want, want[len(want)-64:]...)
						for _, c := range tailBytes {
							encodeFixedSym(&b, int(c))
						}
						want = append(want, tailBytes...)
						encodeFixedSym(&b, 256)
					}
					comp := b.finish(0)

					for _, rt := range inflateTestReaders {
						got, err := io.ReadAll(NewReaderDict(rt.mk(comp), dict))
						if err != nil || !bytes.Equal(got, want) {
							t.Fatalf("extraLits=%d stored=%v %s: err=%v len=%d/%d", extraLits, followStored, rt.name, err, len(got), len(want))
						}
					}
				}
			}
		})
	})

	t.Run("small_chunks", func(t *testing.T) {
		chunks := []int{16, 24, 32, 39, 40, 64}
		raw := make([]byte, 64<<10)
		for i := range raw {
			switch {
			case i%256 < 8:
				raw[i] = byte('a' + (i/8)%26)
			case i%256 < 128 && i >= 64:
				raw[i] = raw[i-(1+i%63)]
			default:
				raw[i] = byte((i*41 + i/17) ^ (i >> 4))
			}
		}
		compress := func(lvl, step int) []byte {
			var buf bytes.Buffer
			w, _ := NewWriter(&buf, lvl)
			for off := 0; off < len(raw); off += step {
				w.Write(raw[off:min(off+step, len(raw))])
				if step < len(raw) {
					w.Flush()
				}
			}
			if err := w.Close(); err != nil {
				t.Fatal(err)
			}
			return buf.Bytes()
		}
		streams := [][]byte{
			compress(BestSpeed, len(raw)),
			compress(DefaultCompression, len(raw)),
			compress(HuffmanOnly, len(raw)),
			compress(DefaultCompression, 256),
		}
		fixedPrefix := func(n int) (b testBitBuf, want []byte) {
			b.write(3, 3) // BFINAL=1, BTYPE=01 (fixed)
			want = make([]byte, n)
			for i := range want {
				want[i] = byte('a' + i%26)
				encodeFixedSym(&b, int(want[i]))
			}
			return b, want
		}
		// Corrupt streams landing lit286, dist30, and oobdist in direct/remainder decodeFastGo.
		var corrupt [][]byte
		var corruptWant []error
		for _, emit := range []func(*testBitBuf){
			func(b *testBitBuf) { encodeFixedSym(b, 286) },
			func(b *testBitBuf) { encodeFixedSym(b, 257); encodeFixedDist(b, 30) },
			func(b *testBitBuf) { encodeFixedSym(b, 257); encodeFixedDist(b, 29); b.write(0, 13) },
		} {
			b, _ := fixedPrefix(36)
			emit(&b)
			data := b.finish(12)
			_, err := io.ReadAll(NewReader(struct{ Reader }{bytes.NewReader(data)}))
			if _, ok := err.(CorruptInputError); !ok {
				t.Fatalf("corrupt generic err=%v, want CorruptInputError", err)
			}
			corrupt, corruptWant = append(corrupt, data), append(corruptWant, err)
		}

		runDecodeFastVariants(t, func(t *testing.T) {
			for i, comp := range streams {
				for _, ch := range chunks {
					got, err := io.ReadAll(NewReader(&smallChunkReader{data: comp, chunk: ch}))
					if err != nil || !bytes.Equal(got, raw) {
						t.Fatalf("stream[%d] chunk=%d: err=%v len=%d/%d", i, ch, err, len(got), len(raw))
					}
				}
			}
			// 39/40 lits leave 39B/40B after 2B header+peek (fastAsmMinInput-1 / fastAsmMinInput at EOF).
			for _, nLit := range []int{39, 40} {
				b, want := fixedPrefix(nLit)
				encodeFixedSym(&b, 256)
				comp := b.finish(0)
				for _, r := range []io.Reader{bytes.NewReader(comp), strings.NewReader(string(comp))} {
					if got, err := io.ReadAll(NewReader(r)); err != nil || !bytes.Equal(got, want) {
						t.Fatalf("fixed %dB %T: err=%v len=%d/%d", len(comp), r, err, len(got), len(want))
					}
				}
			}
			for i, data := range corrupt {
				readers := []io.Reader{bytes.NewReader(data), strings.NewReader(string(data))}
				for _, ch := range append(chunks, len(data)) {
					readers = append(readers, &smallChunkReader{data: data, chunk: ch})
				}
				for _, r := range readers {
					if _, err := io.ReadAll(NewReader(r)); err != corruptWant[i] {
						t.Fatalf("corrupt[%d] %T: err=%v, want %v", i, r, err, corruptWant[i])
					}
				}
			}
		})
	})
}

// smallChunkReader caps Read to chunk bytes and omits io.ByteReader, forcing bufio.Reader.
type smallChunkReader struct {
	data  []byte
	chunk int
}

func (r *smallChunkReader) Read(p []byte) (int, error) {
	if len(r.data) == 0 {
		return 0, io.EOF
	}
	n := copy(p[:min(len(p), r.chunk)], r.data)
	r.data = r.data[n:]
	return n, nil
}
