// Package gzbrotli tests gzhttp with github.com/andybalholm/brotli.
// It is a separate module, so gzhttp does not depend on brotli.
// The code below the package clause must match the adapter in ../README.md.
package gzbrotli

import (
	"io"
	"sync"

	"github.com/andybalholm/brotli"
	"github.com/klauspost/compress/gzhttp/writer"
)

// brotliWriters pools encoders per level.
var brotliWriters [brotli.BestCompression + 1]sync.Pool

type brotliWriter struct {
	*brotli.Writer
	level int
}

// Close ends the stream and returns the encoder to its pool.
func (w *brotliWriter) Close() error {
	err := w.Writer.Close() // Also drops the destination.
	brotliWriters[w.level].Put(w.Writer)
	return err
}

var brotliImpl = writer.BrotliWriterFactory{
	Levels: func() (int, int) { return brotli.BestSpeed, brotli.BestCompression },
	New: func(dst io.Writer, level int) writer.BrotliWriter {
		bw, ok := brotliWriters[level].Get().(*brotli.Writer)
		if ok {
			bw.Reset(dst)
		} else {
			// The window is 1<<LGWin bytes. Memory a pooled encoder keeps at
			// level 4 after a 128 KiB response:
			//   LGWin 18 (256 KiB):         2.1 MiB
			//   LGWin 20 (1 MiB):           3.6 MiB
			//   LGWin 22 (4 MiB, default):  9.6 MiB
			// Larger responses leave more, depending on the data and write sizes.
			// A larger window compresses big responses better: the first 4 MiB
			// of enwik9 was 3.8% smaller with LGWin 20 than with 18, and another
			// 1% with 22.
			bw = brotli.NewWriterOptions(dst, brotli.WriterOptions{Quality: level, LGWin: 18})
		}
		return &brotliWriter{Writer: bw, level: level}
	},
}

var brotliReaders sync.Pool

type brotliReader struct{ *brotli.Reader }

// Close returns the decoder to its pool.
func (r brotliReader) Close() error {
	r.Reset(nil)
	brotliReaders.Put(r.Reader)
	return nil
}

func newBrotliReader(src io.Reader) (io.ReadCloser, error) {
	if br, ok := brotliReaders.Get().(*brotli.Reader); ok {
		return brotliReader{br}, br.Reset(src)
	}
	return brotliReader{brotli.NewReader(src)}, nil
}
