package zstd

import (
	"bytes"
	"fmt"
	"sync"
	"testing"
)

func buildDictResetTestData(tb testing.TB, id uint32, tag string) ([]byte, [][]byte) {
	tb.Helper()

	var hist bytes.Buffer
	for i := range 24 {
		fmt.Fprintf(&hist, `{"tag":%q,"kind":"record","path":"/v1/items/%s/shared-%02d","status":"active","payload":"%s-common-segment-%02d-template;"}`, tag, tag, i, tag, i)
	}
	for hist.Len() < 16<<10 {
		fmt.Fprintf(&hist, `{"tag":%q,"kind":"record","status":"active","region":"us-west-%02d","env":"prod"}`, tag, hist.Len()%17)
	}

	samples := make([][]byte, 0, 32)
	for i := range 32 {
		var rec bytes.Buffer
		fmt.Fprintf(&rec, `{"tag":%q,"id":%d,"kind":"record","path":"/v1/items/%s/shared-%02d","status":"active","nonce":"u%06x-%c%c%c","payload":"`, tag, 10000+i*137, tag, i%24, i*0x9e3779b1&0xffffff, 'A'+(i%26), 'a'+((i*7)%26), '0'+(i%10))
		for j := range 8 {
			fmt.Fprintf(&rec, "%s-common-segment-%02d-template;v=%d;", tag, (i+j)%24, i*97+j*13)
		}
		rec.WriteString(`"}`)
		samples = append(samples, append([]byte(nil), rec.Bytes()...))
	}

	dictBytes, err := BuildDict(BuildDictOptions{
		ID:       id,
		Contents: samples,
		History:  hist.Bytes(),
		Offsets:  [3]int{1, 4, 8},
		Level:    SpeedFastest,
	})
	if err != nil {
		tb.Fatalf("BuildDict(%d): %v", id, err)
	}
	return dictBytes, samples
}

func TestEncoderDictResetReuse(t *testing.T) {
	dictBytes, samples := buildDictResetTestData(t, 1001, "alpha")
	dictSnapshot := append([]byte(nil), dictBytes...)

	// Include small, medium, empty, and multi-block (>128KiB) payloads to exercise
	// both the cached histDict fast path and history-slide invalidation in addBlock.
	largePayload := bytes.Repeat(samples[0], 600) // > 256 KiB
	payloads := [][]byte{
		samples[0],
		samples[1],
		samples[7],
		{},
		samples[15],
		largePayload,
		samples[3],
		samples[19],
		samples[0],
	}

	dec, err := NewReader(nil, WithDecoderConcurrency(1), WithDecoderDicts(dictBytes))
	if err != nil {
		t.Fatalf("NewReader: %v", err)
	}
	defer dec.Close()

	levels := []EncoderLevel{
		SpeedFastest,
		SpeedDefault,
		SpeedBetterCompression,
		SpeedBestCompression,
	}

	for _, level := range levels {
		t.Run(level.String(), func(t *testing.T) {
			enc, err := NewWriter(nil,
				WithEncoderLevel(level),
				WithEncoderConcurrency(1),
				WithEncoderDict(dictBytes),
			)
			if err != nil {
				t.Fatalf("NewWriter(%v): %v", level, err)
			}
			defer enc.Close()

			var dst []byte
			for round := range 3 {
				for i, in := range payloads {
					dst = enc.EncodeAll(in, dst[:0])
					got, err := dec.DecodeAll(dst, nil)
					if err != nil {
						t.Fatalf("EncodeAll round=%d payload=%d: decode error: %v", round, i, err)
					}
					if !bytes.Equal(got, in) {
						t.Fatalf("EncodeAll round=%d payload=%d: mismatch (got %d bytes, want %d bytes)", round, i, len(got), len(in))
					}
				}
			}

			// Streaming Reset/Write/Close reuse on the same encoder.
			var out bytes.Buffer
			for i, in := range payloads[:5] {
				out.Reset()
				enc.Reset(&out)
				if _, err := enc.Write(in); err != nil {
					t.Fatalf("Reset/Write payload=%d: %v", i, err)
				}
				if err := enc.Close(); err != nil {
					t.Fatalf("Reset/Close payload=%d: %v", i, err)
				}
				got, err := dec.DecodeAll(out.Bytes(), nil)
				if err != nil {
					t.Fatalf("Reset/DecodeAll payload=%d: %v", i, err)
				}
				if !bytes.Equal(got, in) {
					t.Fatalf("Reset payload=%d: mismatch", i)
				}
			}

			// Verify original dictionary bytes were never mutated.
			if !bytes.Equal(dictBytes, dictSnapshot) {
				t.Fatal("input dictBytes slice was mutated")
			}
		})
	}
}

func TestEncoderDictResetHistCacheState(t *testing.T) {
	dictBytes, samples := buildDictResetTestData(t, 1002, "cache")
	d, err := loadDict(dictBytes)
	if err != nil {
		t.Fatalf("loadDict: %v", err)
	}
	origContent := append([]byte(nil), d.content...)

	var fb fastBase
	fb.maxMatchOff = 1 << 16
	fb.bufferReset = 1 << 20

	// First reset copies dictionary content and caches histDict.
	fb.resetBase(d, true)
	if fb.histDict != d {
		t.Fatalf("after first resetBase: histDict=%p, want %p", fb.histDict, d)
	}
	if !bytes.Equal(fb.hist, origContent) {
		t.Fatal("after first resetBase: hist does not match dict content")
	}

	// Appending a small block leaves the dict prefix intact.
	fb.addBlock(samples[0])
	fb.resetBase(d, true)
	if fb.histDict != d {
		t.Fatalf("after second resetBase: histDict=%p, want %p", fb.histDict, d)
	}
	if !bytes.Equal(fb.hist, origContent) {
		t.Fatal("after second resetBase: hist prefix corrupted")
	}

	// Force history slide in addBlock, which must invalidate histDict.
	chunk := bytes.Repeat(samples[1], 100)
	for fb.histDict == d {
		fb.addBlock(chunk)
	}
	if fb.histDict != nil {
		t.Fatal("expected histDict to be cleared after history slide")
	}

	// Next resetBase must recopy the dictionary prefix cleanly.
	fb.resetBase(d, true)
	if fb.histDict != d {
		t.Fatalf("after post-slide resetBase: histDict=%p, want %p", fb.histDict, d)
	}
	if !bytes.Equal(fb.hist, origContent) {
		t.Fatal("after post-slide resetBase: hist does not match dict content")
	}

	// Resetting to nil dict must clear histDict.
	fb.resetBase(nil, true)
	if fb.histDict != nil || len(fb.hist) != 0 {
		t.Fatalf("after nil resetBase: histDict=%p len(hist)=%d, want nil and 0", fb.histDict, len(fb.hist))
	}

	// Resetting with a prefix must clear histDict.
	fb.resetBase(d, true)
	fb.resetBasePrefix(samples[2])
	if fb.histDict != nil {
		t.Fatal("expected histDict to be cleared after resetBasePrefix")
	}

	// Ensure dictionary content itself was never mutated.
	if !bytes.Equal(d.content, origContent) {
		t.Fatal("dict.content was mutated")
	}
}

func TestEncoderDictResetSwitchAndDelete(t *testing.T) {
	dict1, samples1 := buildDictResetTestData(t, 2001, "dict-one")
	dict2, samples2 := buildDictResetTestData(t, 2002, "dict-two")
	rawDict := bytes.Repeat([]byte("raw-dict-shared-prefix-0123456789;"), 128)
	rawPayload := append(append([]byte(nil), rawDict[:512]...), []byte("tail-data-unique-987654")...)

	dec1, err := NewReader(nil, WithDecoderConcurrency(1), WithDecoderDicts(dict1))
	if err != nil {
		t.Fatalf("NewReader(dict1): %v", err)
	}
	defer dec1.Close()

	dec2, err := NewReader(nil, WithDecoderConcurrency(1), WithDecoderDicts(dict2))
	if err != nil {
		t.Fatalf("NewReader(dict2): %v", err)
	}
	defer dec2.Close()

	decNoDict, err := NewReader(nil, WithDecoderConcurrency(1))
	if err != nil {
		t.Fatalf("NewReader(no-dict): %v", err)
	}
	defer decNoDict.Close()

	decRaw, err := NewReader(nil, WithDecoderConcurrency(1), WithDecoderDictRaw(2003, rawDict))
	if err != nil {
		t.Fatalf("NewReader(raw): %v", err)
	}
	defer decRaw.Close()

	levels := []EncoderLevel{
		SpeedFastest,
		SpeedDefault,
		SpeedBetterCompression,
	}

	for _, level := range levels {
		t.Run(level.String(), func(t *testing.T) {
			enc, err := NewWriter(nil,
				WithEncoderLevel(level),
				WithEncoderConcurrency(1),
				WithEncoderDict(dict1),
			)
			if err != nil {
				t.Fatalf("NewWriter: %v", err)
			}
			defer enc.Close()

			check := func(step string, dec *Decoder, in []byte) {
				t.Helper()
				// EncodeAll
				encoded := enc.EncodeAll(in, nil)
				got, err := dec.DecodeAll(encoded, nil)
				if err != nil {
					t.Fatalf("%s EncodeAll decode error: %v", step, err)
				}
				if !bytes.Equal(got, in) {
					t.Fatalf("%s EncodeAll mismatch", step)
				}
				// Streaming Reset
				var buf bytes.Buffer
				enc.Reset(&buf)
				if _, err := enc.Write(in); err != nil {
					t.Fatalf("%s Write error: %v", step, err)
				}
				if err := enc.Close(); err != nil {
					t.Fatalf("%s Close error: %v", step, err)
				}
				got, err = dec.DecodeAll(buf.Bytes(), nil)
				if err != nil {
					t.Fatalf("%s stream decode error: %v", step, err)
				}
				if !bytes.Equal(got, in) {
					t.Fatalf("%s stream mismatch", step)
				}
			}

			check("initial-dict1", dec1, samples1[0])

			if err := enc.ResetWithOptions(nil, WithEncoderDict(dict2)); err != nil {
				t.Fatalf("ResetWithOptions(dict2): %v", err)
			}
			check("switch-dict2", dec2, samples2[1])

			if err := enc.ResetWithOptions(nil, WithEncoderDictDelete()); err != nil {
				t.Fatalf("ResetWithOptions(delete): %v", err)
			}
			check("delete-dict", decNoDict, samples1[2])

			if err := enc.ResetWithOptions(nil, WithEncoderDict(dict1)); err != nil {
				t.Fatalf("ResetWithOptions(dict1): %v", err)
			}
			check("restore-dict1", dec1, samples1[3])

			if err := enc.ResetWithOptions(nil, WithEncoderDictRaw(2003, rawDict)); err != nil {
				t.Fatalf("ResetWithOptions(rawDict): %v", err)
			}
			check("switch-raw-dict", decRaw, rawPayload)

			if err := enc.ResetWithOptions(nil, WithEncoderDict(dict2)); err != nil {
				t.Fatalf("ResetWithOptions(dict2-again): %v", err)
			}
			check("switch-dict2-again", dec2, samples2[4])
		})
	}
}

func TestEncoderDictResetConcurrent(t *testing.T) {
	dictBytes, samples := buildDictResetTestData(t, 3001, "concurrent")

	enc, err := NewWriter(nil,
		WithEncoderLevel(SpeedFastest),
		WithEncoderConcurrency(4),
		WithEncoderDict(dictBytes),
	)
	if err != nil {
		t.Fatalf("NewWriter: %v", err)
	}
	defer enc.Close()

	dec, err := NewReader(nil, WithDecoderDicts(dictBytes))
	if err != nil {
		t.Fatalf("NewReader: %v", err)
	}
	defer dec.Close()

	const workers = 8
	const iters = 64

	var wg sync.WaitGroup
	errCh := make(chan error, workers)
	for w := range workers {
		wg.Add(1)
		go func(worker int) {
			defer wg.Done()
			var dst []byte
			var decDst []byte
			for i := range iters {
				in := samples[(worker*7+i)%len(samples)]
				dst = enc.EncodeAll(in, dst[:0])
				var err error
				decDst, err = dec.DecodeAll(dst, decDst[:0])
				if err != nil {
					errCh <- fmt.Errorf("worker=%d iter=%d decode: %w", worker, i, err)
					return
				}
				if !bytes.Equal(decDst, in) {
					errCh <- fmt.Errorf("worker=%d iter=%d mismatch", worker, i)
					return
				}
			}
		}(w)
	}
	wg.Wait()
	close(errCh)
	for err := range errCh {
		t.Fatal(err)
	}
}

func BenchmarkEncoderDictReset(b *testing.B) {
	dictBytes, samples := buildDictResetTestData(b, 4001, "bench")
	sizes := []int{256, 1024, 4096}

	for _, sz := range sizes {
		var payload []byte
		for len(payload) < sz {
			payload = append(payload, samples[len(payload)%len(samples)]...)
		}
		payload = payload[:sz]

		b.Run(fmt.Sprintf("EncodeAll/%dB", sz), func(b *testing.B) {
			enc, err := NewWriter(nil,
				WithEncoderLevel(SpeedFastest),
				WithEncoderConcurrency(1),
				WithEncoderDict(dictBytes),
			)
			if err != nil {
				b.Fatalf("NewWriter: %v", err)
			}
			defer enc.Close()

			dst := make([]byte, 0, sz+128)
			dst = enc.EncodeAll(payload, dst[:0])

			b.SetBytes(int64(len(payload)))
			b.ReportAllocs()
			b.ResetTimer()
			for range b.N {
				dst = enc.EncodeAll(payload, dst[:0])
			}
		})
	}
}
