package flate

import (
	"bufio"
	"bytes"
	stdflate "compress/flate"
	"errors"
	"io"
	"sync"
	"testing"
	"testing/iotest"

	"github.com/klauspost/compress/internal/cpuinfo"
)

// roundtripBufio round-trips data through all inflate reader paths
// (*bufio.Reader, *bytes.Reader, *bytes.Buffer, *strings.Reader, generic
// flate.Reader, plus OneByte/Half wrappers that stress bufio refill
// boundaries), verifying byte-for-byte equality and that ByteReader inputs
// leave trailing data unread.
func roundtripBufio(t *testing.T, data []byte) {
	t.Helper()
	trailer := []byte("TRAILER!")
	for _, lvl := range []int{0, 1, 6, 9} {
		var comp bytes.Buffer
		w, err := NewWriter(&comp, lvl)
		if err != nil {
			t.Fatal(err)
		}
		if _, err := w.Write(data); err != nil {
			t.Fatal(err)
		}
		if err := w.Close(); err != nil {
			t.Fatal(err)
		}
		c := comp.Bytes()
		for _, tc := range []struct {
			name string
			mk   func() io.Reader
		}{
			{"onebyte", func() io.Reader { return iotest.OneByteReader(bytes.NewReader(c)) }},
			{"half", func() io.Reader { return iotest.HalfReader(bytes.NewReader(c)) }},
		} {
			got, err := io.ReadAll(NewReader(tc.mk()))
			if err != nil {
				t.Fatalf("level %d, %s reader: %v", lvl, tc.name, err)
			}
			if !bytes.Equal(got, data) {
				t.Fatalf("level %d, %s reader: round-trip mismatch (%d vs %d bytes)", lvl, tc.name, len(got), len(data))
			}
		}

		withTrailer := append(bytes.Clone(c), trailer...)
		for _, tc := range inflateTestReaders {
			in := tc.mk(withTrailer)
			got, err := io.ReadAll(NewReader(in))
			if err != nil {
				t.Fatalf("level %d, %s reader: %v", lvl, tc.name, err)
			}
			if !bytes.Equal(got, data) {
				t.Fatalf("level %d, %s reader: round-trip mismatch (%d vs %d bytes)", lvl, tc.name, len(got), len(data))
			}
			rem, err := io.ReadAll(in)
			if err != nil || !bytes.Equal(rem, trailer) {
				t.Fatalf("level %d, %s reader: trailing=%q, want %q (err=%v)", lvl, tc.name, rem, trailer, err)
			}
		}
	}
}

var errFuzzLimit = errors.New("fuzz output limit")

type cappedBuffer struct {
	buf   bytes.Buffer
	limit int
}

func (c *cappedBuffer) Write(p []byte) (int, error) {
	rem := c.limit - c.buf.Len()
	if len(p) > rem {
		c.buf.Write(p[:rem])
		return rem, errFuzzLimit
	}
	return c.buf.Write(p)
}

var (
	inflatePrimersOnce sync.Once
	wrappedPrimer      []byte
	linearPrimer       []byte
)

func initInflatePrimers() {
	inflatePrimersOnce.Do(func() {
		// wrappedPrimer: compact dynamic block + 2x16 KiB stored blocks (~33 KiB)
		// so decoding populates dyn/inBuf/hist and leaves dict.wrapped == true.
		var buf bytes.Buffer
		w, err := NewWriter(&buf, DefaultCompression)
		if err != nil {
			panic(err)
		}
		dynPayload := make([]byte, 512)
		for i := range dynPayload {
			dynPayload[i] = byte('a' + (i*7+i/17)%26)
			if i%11 == 0 {
				dynPayload[i] = byte(i / 11)
			}
		}
		copy(dynPayload[256:280], dynPayload[64:88])
		copy(dynPayload[320:344], dynPayload[16:40])
		copy(dynPayload[400:424], dynPayload[256:280])
		if _, err := w.Write(dynPayload); err != nil {
			panic(err)
		}
		if err := w.Flush(); err != nil {
			panic(err)
		}
		stored := make([]byte, 16384)
		for i := range stored {
			stored[i] = byte(i*13 + 5)
		}
		for b := range 2 {
			hdr := byte(0)
			if b == 1 {
				hdr = 1 // BFINAL=1, BTYPE=00 (stored)
			}
			buf.Write([]byte{hdr, 0x00, 0x40, 0xff, 0xbf})
			buf.Write(stored)
		}
		wrappedPrimer = buf.Bytes()

		// linearPrimer: compact dynamic block (~2 KiB compressed, 70 KiB
		// uncompressed) so reading past the first flush (~33 KiB) promotes
		// dict.hist to 64 KiB and stops mid-block with step == huffmanFastStep,
		// non-empty toRead/nb, dyn/inBuf populated, and dict.wrapped == false.
		var lbuf bytes.Buffer
		lw, err := NewWriter(&lbuf, DefaultCompression)
		if err != nil {
			panic(err)
		}
		const linSeed = 2 << 10
		linPayload := make([]byte, 70<<10)
		x := uint32(1)
		for i := range linSeed {
			x = x*1664525 + 1013904223
			linPayload[i] = byte('a' + (x>>24)%26)
		}
		// Seed a few short back-references inside the initial block so h2 is non-trivial.
		for off := 256; off+16 < linSeed; off += 192 {
			copy(linPayload[off:off+12], linPayload[off-(off%176)-16:])
		}
		for off := linSeed; off < len(linPayload); off += linSeed {
			copy(linPayload[off:], linPayload[:linSeed])
		}
		if _, err := lw.Write(linPayload); err != nil {
			panic(err)
		}
		if err := lw.Close(); err != nil {
			panic(err)
		}
		linearPrimer = lbuf.Bytes()
	})
}

func primeInflateReader(t *testing.T, primer []byte, n int64) io.ReadCloser {
	t.Helper()
	r := NewReader(bytes.NewReader(primer))
	var err error
	if n > 0 {
		_, err = io.CopyN(io.Discard, r, n)
	} else {
		_, err = io.Copy(io.Discard, r)
	}
	if err != nil {
		t.Fatalf("prime Copy: %v", err)
	}
	return r
}

func diffInflateRaw(t *testing.T, data []byte) {
	t.Helper()
	initInflatePrimers()
	const maxOut = 1 << 20
	stdOut, stdErr := io.ReadAll(io.LimitReader(stdflate.NewReader(bytes.NewReader(data)), maxOut+1))
	hitCap := len(stdOut) > maxOut

	checkDiff := func(label string, got []byte, err error, isWriteTo bool) {
		t.Helper()
		if hitCap {
			if len(got) <= maxOut || !bytes.Equal(got[:maxOut], stdOut[:maxOut]) {
				t.Fatalf("%s (capped): len=%d err=%v, stdErr=%v", label, len(got), err, stdErr)
			}
			return
		}
		if stdErr == nil {
			if err != nil || !bytes.Equal(got, stdOut) {
				t.Fatalf("%s: err=%v len=%d, want nil/%d", label, err, len(got), len(stdOut))
			}
			return
		}
		if err == nil || (isWriteTo && errors.Is(err, errFuzzLimit)) {
			t.Fatalf("%s: got err=%v (%d bytes), stdlib got %v", label, err, len(got), stdErr)
		}
	}

	checkRead := func(label string, r io.ReadCloser) {
		t.Helper()
		got, err := io.ReadAll(io.LimitReader(r, maxOut+1))
		checkDiff(label+" Read", got, err, false)
	}
	checkWriteTo := func(label string, r io.ReadCloser) {
		t.Helper()
		var cb cappedBuffer
		cb.limit = maxOut + 1
		n, werr := r.(io.WriterTo).WriteTo(&cb)
		if n != int64(cb.buf.Len()) {
			t.Fatalf("%s WriteTo: returned n=%d, wrote %d bytes (err=%v)", label, n, cb.buf.Len(), werr)
		}
		checkDiff(label+" WriteTo", cb.buf.Bytes(), werr, true)
	}

	for _, tc := range inflateTestReaders {
		checkRead(tc.name, NewReader(tc.mk(data)))
		checkWriteTo(tc.name, NewReader(tc.mk(data)))
	}
	if decodeFastAsmEnabled && cpuinfo.HasBMI2() {
		func() {
			defer cpuinfo.DisableBMI2()()
			checkRead("bytes.Buffer/noBMI2", NewReader(bytes.NewBuffer(data)))
			checkWriteTo("bufio.Reader/noBMI2", NewReader(bufio.NewReader(bytes.NewReader(data))))
		}()
	}

	sel := len(data)
	if len(data) > 0 {
		sel ^= int(data[len(data)-1])
	}
	tc := inflateTestReaders[sel%len(inflateTestReaders)]
	var reused io.ReadCloser
	primerName := "linear"
	if sel&1 != 0 {
		reused = primeInflateReader(t, wrappedPrimer, 0)
		primerName = "wrapped"
	} else {
		reused = primeInflateReader(t, linearPrimer, 33<<10)
	}
	if err := reused.(Resetter).Reset(tc.mk(data), nil); err != nil {
		t.Fatalf("%s Reset(%s): %v", tc.name, primerName, err)
	}
	label := tc.name + " (reset/" + primerName + ")"
	if (sel>>1)&1 != 0 {
		checkWriteTo(label, reused)
	} else {
		checkRead(label, reused)
	}
}

func FuzzInflateBufio(f *testing.F) {
	f.Add([]byte(""))
	f.Add([]byte("a"))
	f.Add([]byte{0x03, 0x00})
	f.Add([]byte{0x03, 0x02, 0x00}) // fixed block: len=3, dist=1 at offset 0 (OOB back-ref)
	f.Add([]byte{0x01, 0x05, 0x00, 0xfa, 0xff, 'h', 'e', 'l', 'l', 'o'})
	f.Add(bytes.Repeat([]byte("hello world "), 5000))
	f.Add(bytes.Repeat([]byte{0}, 100000))
	seq := make([]byte, 20000)
	for i := range seq {
		seq[i] = byte(i*31 + i/7)
	}
	f.Add(seq)
	var dynSeed bytes.Buffer
	if w, err := NewWriter(&dynSeed, DefaultCompression); err == nil {
		_, _ = w.Write(bytes.Repeat([]byte("the quick brown fox jumps over the lazy dog "), 64))
		_ = w.Close()
		f.Add(dynSeed.Bytes())
	}
	f.Fuzz(func(t *testing.T, data []byte) {
		if len(data) > 1<<18 { // keep fuzz execs fast; larger inputs add no new paths here
			return
		}
		diffInflateRaw(t, data)
		roundtripBufio(t, data)
	})
}
