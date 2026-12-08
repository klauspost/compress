// Copyright 2016 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package flate

import (
	"bytes"
	"strings"
	"testing"
)

func TestDictDecoder(t *testing.T) {
	const (
		abc  = "ABC\n"
		fox  = "The quick brown fox jumped over the lazy dog!\n"
		poem = "The Road Not Taken\nRobert Frost\n" +
			"\n" +
			"Two roads diverged in a yellow wood,\n" +
			"And sorry I could not travel both\n" +
			"And be one traveler, long I stood\n" +
			"And looked down one as far as I could\n" +
			"To where it bent in the undergrowth;\n" +
			"\n" +
			"Then took the other, as just as fair,\n" +
			"And having perhaps the better claim,\n" +
			"Because it was grassy and wanted wear;\n" +
			"Though as for that the passing there\n" +
			"Had worn them really about the same,\n" +
			"\n" +
			"And both that morning equally lay\n" +
			"In leaves no step had trodden black.\n" +
			"Oh, I kept the first for another day!\n" +
			"Yet knowing how way leads on to way,\n" +
			"I doubted if I should ever come back.\n" +
			"\n" +
			"I shall be telling this with a sigh\n" +
			"Somewhere ages and ages hence:\n" +
			"Two roads diverged in a wood, and I-\n" +
			"I took the one less traveled by,\n" +
			"And that has made all the difference.\n"
	)

	var poemRefs = []struct {
		dist   int // Backward distance (0 if this is an insertion)
		length int // Length of copy or insertion
	}{
		{0, 38}, {33, 3}, {0, 48}, {79, 3}, {0, 11}, {34, 5}, {0, 6}, {23, 7},
		{0, 8}, {50, 3}, {0, 2}, {69, 3}, {34, 5}, {0, 4}, {97, 3}, {0, 4},
		{43, 5}, {0, 6}, {7, 4}, {88, 7}, {0, 12}, {80, 3}, {0, 2}, {141, 4},
		{0, 1}, {196, 3}, {0, 3}, {157, 3}, {0, 6}, {181, 3}, {0, 2}, {23, 3},
		{77, 3}, {28, 5}, {128, 3}, {110, 4}, {70, 3}, {0, 4}, {85, 6}, {0, 2},
		{182, 6}, {0, 4}, {133, 3}, {0, 7}, {47, 5}, {0, 20}, {112, 5}, {0, 1},
		{58, 3}, {0, 8}, {59, 3}, {0, 4}, {173, 3}, {0, 5}, {114, 3}, {0, 4},
		{92, 5}, {0, 2}, {71, 3}, {0, 2}, {76, 5}, {0, 1}, {46, 3}, {96, 4},
		{130, 4}, {0, 3}, {360, 3}, {0, 3}, {178, 5}, {0, 7}, {75, 3}, {0, 3},
		{45, 6}, {0, 6}, {299, 6}, {180, 3}, {70, 6}, {0, 1}, {48, 3}, {66, 4},
		{0, 3}, {47, 5}, {0, 9}, {325, 3}, {0, 1}, {359, 3}, {318, 3}, {0, 2},
		{199, 3}, {0, 1}, {344, 3}, {0, 3}, {248, 3}, {0, 10}, {310, 3}, {0, 3},
		{93, 6}, {0, 3}, {252, 3}, {157, 4}, {0, 2}, {273, 5}, {0, 14}, {99, 4},
		{0, 1}, {464, 4}, {0, 2}, {92, 4}, {495, 3}, {0, 1}, {322, 4}, {16, 4},
		{0, 3}, {402, 3}, {0, 2}, {237, 4}, {0, 2}, {432, 4}, {0, 1}, {483, 5},
		{0, 2}, {294, 4}, {0, 2}, {306, 3}, {113, 5}, {0, 1}, {26, 4}, {164, 3},
		{488, 4}, {0, 1}, {542, 3}, {248, 6}, {0, 5}, {205, 3}, {0, 8}, {48, 3},
		{449, 6}, {0, 2}, {192, 3}, {328, 4}, {9, 5}, {433, 3}, {0, 3}, {622, 25},
		{615, 5}, {46, 5}, {0, 2}, {104, 3}, {475, 10}, {549, 3}, {0, 4}, {597, 8},
		{314, 3}, {0, 1}, {473, 6}, {317, 5}, {0, 1}, {400, 3}, {0, 3}, {109, 3},
		{151, 3}, {48, 4}, {0, 4}, {125, 3}, {108, 3}, {0, 2},
	}

	var got, want bytes.Buffer
	var dd dictDecoder
	dd.init(1<<11, nil)

	var writeCopy = func(dist, length int) {
		for length > 0 {
			cnt := dd.tryWriteCopy(dist, length)
			if cnt == 0 {
				cnt = dd.writeCopy(dist, length)
			}

			length -= cnt
			if dd.availWrite() == 0 {
				got.Write(dd.readFlush())
			}
		}
	}
	var writeString = func(str string) {
		for len(str) > 0 {
			cnt := copy(dd.writeSlice(), str)
			str = str[cnt:]
			dd.writeMark(cnt)
			if dd.availWrite() == 0 {
				got.Write(dd.readFlush())
			}
		}
	}

	writeString(".")
	want.WriteByte('.')

	str := poem
	for _, ref := range poemRefs {
		if ref.dist == 0 {
			writeString(str[:ref.length])
		} else {
			writeCopy(ref.dist, ref.length)
		}
		str = str[ref.length:]
	}
	want.WriteString(poem)

	writeCopy(dd.histSize(), 33)
	want.Write(want.Bytes()[:33])

	writeString(abc)
	writeCopy(len(abc), 59*len(abc))
	want.WriteString(strings.Repeat(abc, 60))

	writeString(fox)
	writeCopy(len(fox), 9*len(fox))
	want.WriteString(strings.Repeat(fox, 10))

	writeString(".")
	writeCopy(1, 9)
	want.WriteString(strings.Repeat(".", 10))

	writeString(strings.ToUpper(poem))
	writeCopy(len(poem), 7*len(poem))
	want.WriteString(strings.Repeat(strings.ToUpper(poem), 8))

	writeCopy(dd.histSize(), 10)
	want.Write(want.Bytes()[want.Len()-dd.histSize():][:10])

	got.Write(dd.readFlush())
	if got.String() != want.String() {
		t.Errorf("final string mismatch:\ngot  %q\nwant %q", got.String(), want.String())
	}
}

func TestDictDecoderWildCopyBounds(t *testing.T) {
	const canary = 0xA5
	for _, winSize := range []int{16, 2048, 32768} {
		for _, full := range []bool{false, true} {
			var dd dictDecoder
			dd.init(winSize, nil)
			if full && len(dd.hist) < dd.fullSize() {
				dd.doSlide()
			}
			ref := make([]byte, dd.limit-1)
			for i := range ref {
				ref[i] = byte(i*37 + 13)
			}
			for _, dist := range []int{1, 2, 3, 4, 5, 6, 7, 8, 9, 15, 16, winSize} {
				if dist > len(ref) {
					continue
				}
				for _, length := range []int{1, 2, 3, 7, 8, 9, 15, 16, 17, 255, 256, 257, 258} {
					dd = dictDecoder{}
					dd.init(winSize, nil)
					if full && len(dd.hist) < dd.fullSize() {
						dd.doSlide()
					}
					copy(dd.hist, ref)
					dd.wrPos = len(ref)
					dd.rdPos = 0
					for i := dd.limit + 263; i < len(dd.hist); i++ {
						dd.hist[i] = canary
					}
					copyMatch(dd.hist, dd.wrPos, dist, length)
					dd.wrPos += length
					for i := dd.limit + 263; i < len(dd.hist); i++ {
						if dd.hist[i] != canary {
							t.Fatalf("win=%d full=%v dist=%d len=%d: canary clobbered at %d", winSize, full, dist, length, i)
						}
					}
					want := append([]byte(nil), ref...)
					for range length {
						want = append(want, want[len(want)-dist])
					}
					if got := dd.readFlush(); !bytes.Equal(got, want) {
						t.Fatalf("win=%d full=%v dist=%d len=%d: output mismatch", winSize, full, dist, length)
					}
					dd.slide()
					wantWin := want
					if len(wantWin) > winSize {
						wantWin = wantWin[len(wantWin)-winSize:]
					}
					if gotWin := dd.appendWindow(nil); !bytes.Equal(gotWin, wantWin) {
						t.Fatalf("win=%d full=%v dist=%d len=%d: post-slide mismatch", winSize, full, dist, length)
					}
				}
			}
		}
	}
}

func TestDictDecoderWrappedLinearize(t *testing.T) {
	const win = 32768
	for _, preFull := range []bool{false, true} {
		for _, tc := range []struct {
			wrPos, rdPos int
		}{
			{0, 0},
			{1, 0},
			{16384, 0},
			{16384, 4096},
			{32767, 1000},
			{32768, 32768},
		} {
			var dd dictDecoder
			dd.initDeferred(win)
			if preFull {
				dd.prepareHuffman(true) // 64 KiB
			} else {
				dd.ensureStored() // 32 KiB
			}
			for i := range win {
				dd.hist[i] = byte(i*31 + 7)
			}
			dd.wrPos = tc.wrPos
			dd.rdPos = tc.rdPos
			dd.wrapped = true

			wantWin := append(bytes.Clone(dd.hist[tc.wrPos:win]), dd.hist[:tc.wrPos]...)
			wantUnflushed := bytes.Clone(dd.hist[tc.rdPos:tc.wrPos])

			if dd.histSize() != win {
				t.Fatalf("preFull=%v wr=%d rd=%d: histSize=%d, want %d", preFull, tc.wrPos, tc.rdPos, dd.histSize(), win)
			}
			if !bytes.Equal(dd.appendWindow(nil), wantWin) {
				t.Fatalf("preFull=%v wr=%d rd=%d: wrapped appendWindow mismatch", preFull, tc.wrPos, tc.rdPos)
			}
			if n := dd.tryWriteCopy(1, 3); n != 0 {
				t.Fatalf("preFull=%v wr=%d rd=%d: tryWriteCopy succeeded while wrapped", preFull, tc.wrPos, tc.rdPos)
			}

			dd.linearize()
			if dd.wrapped || dd.wrPos != win || dd.limit < win {
				t.Fatalf("preFull=%v wr=%d rd=%d: post-linearize state wrapped=%v limit=%d wr=%d",
					preFull, tc.wrPos, tc.rdPos, dd.wrapped, dd.limit, dd.wrPos)
			}
			if !bytes.Equal(dd.appendWindow(nil), wantWin) {
				t.Fatalf("preFull=%v wr=%d rd=%d: post-linearize window mismatch", preFull, tc.wrPos, tc.rdPos)
			}
			if got := dd.readFlush(); !bytes.Equal(got, wantUnflushed) {
				t.Fatalf("preFull=%v wr=%d rd=%d: post-linearize unflushed mismatch (got %d, want %d)",
					preFull, tc.wrPos, tc.rdPos, len(got), len(wantUnflushed))
			}
		}
	}
}

func TestDictDecoderDeferredInit(t *testing.T) {
	var dd dictDecoder
	dd.initDeferred(maxMatchOffset)
	if dd.availRead() != 0 || dd.availWrite() != 0 || dd.histSize() != 0 || dd.decoded() != 0 {
		t.Fatalf("unexpected deferred state: availR=%d availW=%d histSize=%d decoded=%d",
			dd.availRead(), dd.availWrite(), dd.histSize(), dd.decoded())
	}
	if len(dd.readFlush()) != 0 || len(dd.appendWindow(nil)) != 0 {
		t.Fatal("deferred readFlush/appendWindow should be empty")
	}
	dd.prepareHuffman(false)
	dd.initDeferred(maxMatchOffset)
	if dd.availRead() != 0 || dd.histSize() != 0 || dd.decoded() != 0 {
		t.Fatal("unexpected state after re-initDeferred")
	}
}
