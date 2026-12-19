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

// recordingWriter records the size of each Write call.
type recordingWriter struct {
	buf   bytes.Buffer
	sizes []int
}

func (w *recordingWriter) Write(p []byte) (int, error) {
	w.sizes = append(w.sizes, len(p))
	return w.buf.Write(p)
}

func TestEncoderShortWriteStreaming(t *testing.T) {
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

	// The combined-frame write of the concurrent-blocks path.
	t.Run("concurrent-blocks-single-frame", func(t *testing.T) {
		w := &shortCallWriter{short: 0}
		enc, err := NewWriter(w, WithEncoderConcurrency(2), WithConcurrentBlocks(true))
		if err != nil {
			t.Fatal(err)
		}
		_, _ = enc.Write([]byte("hello world"))
		if err := enc.Close(); !errors.Is(err, io.ErrShortWrite) {
			t.Errorf("got %v, want io.ErrShortWrite", err)
		}
	})
}
