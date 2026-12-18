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
	"os"
	"strconv"
	"strings"
	"testing"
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
	// Construct fixed and degenerate 1-symbol dynamic Huffman streams with >= 16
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
			bw = append(bw, make([]byte, 16)...)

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
