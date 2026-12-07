package fse

import (
	"bytes"
	"fmt"
	"testing"

	"github.com/klauspost/compress/internal/fuzz"
)

func FuzzCompress(f *testing.F) {
	fuzz.AddFromZip(f, "testdata/fse_compress.zip", fuzz.TypeGoFuzz, false)
	f.Fuzz(func(t *testing.T, buf0 []byte) {
		var s, s2 Scratch
		b, err := Compress(buf0, &s)
		if err != nil || b == nil {
			return
		}
		err = s.validateNorm()
		if err != nil {
			return
		}
		//Decompress
		got, err := Decompress(b, &s2)
		if err != nil || len(got) == 0 {
			return
		}
		if !bytes.Equal(buf0, got) {
			t.Fatal(fmt.Sprintln("FuzzCompress output mismatch\n", len(got), "org: \n", len(buf0)))
		}
	})
}

func FuzzDecompress(f *testing.F) {
	// Input is mixed, but TypeGoFuzz will fall back to raw input.
	fuzz.AddFromZip(f, "testdata/fse_decompress.zip", fuzz.TypeGoFuzz, false)
	// The last state update reads past the start of the stream.
	f.Add([]byte{0xe0, 0x0f, 0x20, 0x50, 0x4a, 0x4a, 0x29})
	f.Add([]byte{0xe0, 0x0f, 0xe5, 0x27, 0xac})
	f.Fuzz(func(t *testing.T, buf0 []byte) {
		var s2 Scratch
		s2.DecompressLimit = 128 << 10
		// buildDtable relies on accepted counts filling the table exactly.
		if _, err := s2.prepare(buf0); err == nil && s2.readNCount() == nil {
			if err := s2.validateNorm(); err != nil {
				t.Fatal(err)
			}
		}
		//Decompress
		got, err := Decompress(buf0, &s2)
		if err != nil || len(got) == 0 {
			return
		}
	})
}
