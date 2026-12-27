// Package fencgo is fse's Compress, which writes the weights of a Huffman table.
package fencgo

import "slices"

// What follows stands in for code of the package: a cut in annotate.py puts it there. It must do what that code does.

// room is new memory: its contract says nothing of what is in it.
//
//lean:requires 0 <= n && n < 1<<40
//lean:ensures len(result) == n
func room(n int) []byte { return make([]byte, n) }

// head is norm[:n].
//
//lean:requires len(norm) == 256 && n <= 256
//lean:ensures len(result) == int(n) && begins(norm, result)
func head(norm [256]int16, n uint16) []int16 { return slices.Clone(norm[:n]) }

// headCount is count[:n].
//
//lean:requires len(count) == 256 && n <= 256
//lean:ensures len(result) == int(n) && tells(count, n, result)
func headCount(count [256]uint32, n uint16) []uint32 { return slices.Clone(count[:n]) }

// SetHistogram puts back what Histogram gives. In Go they are the same memory.
//
//lean:requires s != nil && len(s.count) == 256 && len(h) == 256
//lean:ensures s != nil && holds(*old(s), *s, h)
func (s *Scratch) SetHistogram(h []uint32) {
	//lean:invariant s != nil && holding(*old(s), *s, h, i)
	for i, v := range h {
		s.count[i] = v
	}
}

// front is w[:n].
//
//lean:requires len(w) == 256
//lean:ensures len(result) == int(n) && starts(w, result)
func front(w [256]byte, n uint8) []byte { return slices.Clone(w[:n]) }

// setWeights puts back the memory of front. In Go they are the same.
//
//lean:requires s != nil && len(s.huffWeight) == 256 && len(in) <= 256
//lean:ensures s != nil && restored(*old(s), *s, in)
func (s *huffScratch) setWeights(in []byte) {
	//lean:invariant s != nil && restoring(*old(s), *s, in, i)
	for i, v := range in {
		s.huffWeight[i] = v
	}
}
