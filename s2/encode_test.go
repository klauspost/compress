// Copyright (c) 2019 Klaus Post. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package s2

import (
	"bytes"
	"fmt"
	"math"
	"math/rand"
	"sync"
	"testing"
)

func TestEncodeHuge(t *testing.T) {
	if true {
		t.Skip("Takes too much memory")
	}
	test := func(t *testing.T, data []byte) {
		comp := Encode(make([]byte, MaxEncodedLen(len(data))), data)
		decoded, err := Decode(nil, comp)
		if err != nil {
			t.Error(err)
			return
		}
		if !bytes.Equal(data, decoded) {
			t.Error("block decoder mismatch")
			return
		}
		if mel := MaxEncodedLen(len(data)); len(comp) > mel {
			t.Error(fmt.Errorf("MaxEncodedLen Exceed: input: %d, mel: %d, got %d", len(data), mel, len(comp)))
			return
		}
		comp = EncodeBetter(make([]byte, MaxEncodedLen(len(data))), data)
		decoded, err = Decode(nil, comp)
		if err != nil {
			t.Error(err)
			return
		}
		if !bytes.Equal(data, decoded) {
			t.Error("block decoder mismatch")
			return
		}
		if mel := MaxEncodedLen(len(data)); len(comp) > mel {
			t.Error(fmt.Errorf("MaxEncodedLen Exceed: input: %d, mel: %d, got %d", len(data), mel, len(comp)))
			return
		}

		comp = EncodeBest(make([]byte, MaxEncodedLen(len(data))), data)
		decoded, err = Decode(nil, comp)
		if err != nil {
			t.Error(err)
			return
		}
		if !bytes.Equal(data, decoded) {
			t.Error("block decoder mismatch")
			return
		}
		if mel := MaxEncodedLen(len(data)); len(comp) > mel {
			t.Error(fmt.Errorf("MaxEncodedLen Exceed: input: %d, mel: %d, got %d", len(data), mel, len(comp)))
			return
		}
	}
	test(t, make([]byte, math.MaxInt32))
	if math.MaxInt > math.MaxInt32 {
		x := int64(math.MaxInt32 + math.MaxUint16)
		test(t, make([]byte, x))
	}
	test(t, make([]byte, MaxBlockSize))
}

func TestEncodeSnappyBetterSmall(t *testing.T) {
	if hasAsm {
		t.Skip("portable matcher")
	}
	text := readFile(t, "../testdata/Mark.Twain-Tom.Sawyer.txt")
	noise := make([]byte, 1025)
	rand.New(rand.NewSource(1)).Read(noise)
	for _, tc := range []struct {
		name string
		src  []byte
	}{
		{"text", text[:1025]},
		{"noise", noise},
		{"repeat", bytes.Repeat([]byte("abcd"), 257)[:1025]},
		{"mixed", append(append([]byte(nil), noise[:8]...), bytes.Repeat([]byte("abcd"), 255)[:1017]...)},
		{"multi match", []byte("\xb9\xbb\xf8\xe0\x84\x65\x88\x52\x3a\xeb\x19\xa2\xf8\x69\x5a\xda\xea\xbe\x87\x98\x67\x38\xb7\x5e\x16\x89\xe7\x52\xa2\xf8\x69\x5a\xda\xea\xbe\x87\x98\x67\x38\xb7\x5e\x16\x89\xe7\xb8\x76\xad\x85\x70\x00\x63\xbe\x87\x98\x67\x38\xb7\x5e\x16\x89\xe7\xb8\x76\xad\x85\x65\x20\xcf\xfa\x45\x62\x55\xa5\x24\x4c\x84\x87\x2f\x1f\x06\xb9\x6c\x4d\x3b\x71\xed\x99\xeb\x19\x87\x2f\x1f\x06\xb9\x6c\x4d\x3b\x71\xed\x99\xeb\x19\x5d\x5e\x62\x26\x04\xd5\x95\x0c\xd4\x79\x69\x92\x30\xfa\x45\x62\x55\xa5\x24\x4c\x88\x0a\x4b\x98")},
		{"lookahead", []byte("\x00\x00\x01\x01\x01\x00\x00\x01\x01\x01\x00\x01\x00\x00\x00\x01\x01\x01\x00\x00\x00\x01\x00\x00\x01\x01\x01\x00\x00\x00\x01\x01\x00\x00\x01\x00\x01\x00\x00\x01\x00\x01\x00\x01\x00\x01\x01\x00\x01\x00\x01\x01\x00\x00\x01\x01\x01\x01\x01\x01\x01\x01\x00\x00\x00\x01\x00\x00\x01\x00\x01\x01\x01\x01\x01\x00\x01\x01\x01\x01\x01\x01\x00\x00\x00\x01")},
		{"backward", []byte("\x07\x05\x01\x02\x03\x07\x04\x04\x00\x06\x03\x07\x07\x07\x01\x06\x04\x06\x07\x06\x01\x04\x03\x06\x00\x05\x05\x07\x06\x07\x04\x04\x00\x02\x02\x05\x05\x06\x00\x01\x07\x00\x02\x04\x00\x00\x02\x06\x01\x07\x03\x04\x06\x02\x07\x00\x00\x07\x03\x05\x03\x07\x00\x04\x05\x00\x00\x02\x02\x05\x05\x06\x00\x01\x07")},
		{"output limit", []byte("\x4b\xff\xdc\x69\xb3\x85\x70\xd8\xbf\xba\x6b\x95\x68\xf2\x56\x9f\x4b\x35\x0a\x30\x7c\x1a\xf1\xb9\x7e\xb8\x19\x42\x6c\x3c\xc7\x42\x7c\xdc\x80\xb2\xcb\xa8\xf5\xc8\x22\xff\xdc\x69\xb3\x85\xd5\xad\xf9\x65\x60\xf7\xe3\x92\x0e\xf0\xfe\x59\xf7\xe3\x92\x0e\xf0\xfe\xd6\x6e\xdd\x87\xc9\xad\x20\x93\x8c\xce\xdd\x87\xc9\xad\x20\x20\x93\x8c\xce")},
		{"late repeat", []byte("\xbc\x7b\xf6\x2e\x86\x0d\xd5\xde\x6a\xa1\xe6\xfd\x56\x2d\xf0\x68\xf7\x44\xf4\xdd\xf9\x2f\x26\xf0\x94\x18\x0b\xcd\xad\x33\xff\x43\xf7\x44\xf4\xdd\xf9\x2f\x26\xf0\x94")},
	} {
		t.Run(tc.name, func(t *testing.T) {
			a, b := make([]byte, MaxEncodedLen(1025)), make([]byte, MaxEncodedLen(1025))
			// Reuse destinations after both matches and literal fallbacks.
			for n := len(tc.src); n >= 32; n-- {
				src := tc.src[:n]
				got, want := encodeBlockBetterSnappy(a, src), encodeBlockBetterSnappyGo64K(b, src)
				if !bytes.Equal(a[:got], b[:want]) {
					t.Fatalf("size %d: encodings differ", n)
				}
			}
		})
	}
}

func TestEncodeSnappyBetterSmallConcurrent(t *testing.T) {
	src := readFile(t, "../testdata/Mark.Twain-Tom.Sawyer.txt")[:128]
	var wg sync.WaitGroup
	for range 8 {
		wg.Go(func() {
			decoded, err := Decode(nil, EncodeSnappyBetter(nil, src))
			if err != nil || !bytes.Equal(decoded, src) {
				t.Errorf("round trip mismatch: %v", err)
			}
		})
	}
	wg.Wait()
}
