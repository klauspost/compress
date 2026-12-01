package zstd

import (
	"bytes"
	"errors"
	"io"
	"testing"
)

type shortCallWriter struct {
	buf   bytes.Buffer
	calls int
	short int
}

func (w *shortCallWriter) Write(p []byte) (int, error) {
	call := w.calls
	w.calls++
	if (w.short < 0 || call == w.short) && len(p) > 0 {
		n := len(p) - 1
		w.buf.Write(p[:n])
		return n, nil
	}
	return w.buf.Write(p)
}

func TestEncoderShortWrite(t *testing.T) {
	for _, short := range []int{0, -1} {
		e, err := NewWriter(&shortCallWriter{short: short}, WithEncoderConcurrency(1))
		if err != nil {
			t.Fatal(err)
		}
		_, _ = e.Write([]byte("hello world"))
		err = e.Close()
		if !errors.Is(err, io.ErrShortWrite) {
			t.Errorf("short=%d: got %v, want io.ErrShortWrite", short, err)
		}
	}
}
