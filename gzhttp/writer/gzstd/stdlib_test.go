package gzstd

import (
	"bytes"
	"compress/gzip"
	"runtime"
	"strconv"
	"sync/atomic"
	"testing"
	"time"
)

func TestGzipDoubleClose(t *testing.T) {
	// reset the pool for the default compression so we can make sure duplicates
	// aren't added back by double close
	addLevelPool(gzip.DefaultCompression)

	w := bytes.NewBufferString("")
	writer := NewWriter(w, gzip.DefaultCompression)
	writer.Close()

	// the second close shouldn't have added the same writer
	// so we pull out 2 writers from the pool and make sure they're different
	w1 := gzipWriterPools[poolIndex(gzip.DefaultCompression)].Get()
	w2 := gzipWriterPools[poolIndex(gzip.DefaultCompression)].Get()

	if w1 == w2 {
		t.Fatal("got same writer")
	}

}

func TestCloseReleasesDestination(t *testing.T) {
	lo, hi := Levels()
	for level := lo; level <= hi; level++ {
		t.Run(strconv.Itoa(level), func(t *testing.T) {
			var freed atomic.Bool
			dst := new(bytes.Buffer)
			runtime.AddCleanup(dst, func(freed *atomic.Bool) { freed.Store(true) }, &freed)
			pw, ok := NewWriter(dst, level).(*pooledWriter)
			if !ok {
				t.Fatal("not a *pooledWriter")
			}
			// Hold the pooled writer, as the pool may drop it at any GC.
			gzw := pw.Writer
			if _, err := pw.Write([]byte("hello")); err != nil {
				t.Fatal(err)
			}
			if err := pw.Close(); err != nil {
				t.Fatal(err)
			}
			for i := 0; i < 100 && !freed.Load(); i++ {
				runtime.GC()
				time.Sleep(time.Millisecond)
			}
			if !freed.Load() {
				t.Error("destination still reachable from the pooled writer")
			}
			runtime.KeepAlive(gzw)
		})
	}
}
