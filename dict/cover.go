// Copyright 2026+ Klaus Post. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package dict

import (
	"encoding/binary"
	"math/bits"

	"github.com/klauspost/compress/zstd"
)

const (
	prime8bytes = 0xcf1bbcdcb7a56463

	coverMinHashLog = 16
	coverMaxHashLog = 20

	// coverPasses is the number of segments wanted from each section of the input.
	coverPasses = 4

	// Limits for the samples used to compare segment lengths.
	coverTrainMax   = 4 << 20
	coverEvalTotal  = 2 << 20
	coverEvalSample = 64 << 10
)

var coverSegmentLengths = [...]int{64, 128, 256, 512, 1024, 2048}

// cover picks dictionary content from samples, using the algorithm from
// "Effective Construction of Relative Lempel-Ziv Dictionaries" (Liao et al.):
// Repeatedly take the segment whose substrings occur in most samples,
// ignoring substrings that are already in the dictionary.
type cover struct {
	hashBytes int
	hashShift int
	data      []byte
	samples   uint32

	// Indexed by the hash of hashBytes bytes.
	tags      []uint16 // More hash bits of the counted substring.
	counts    []uint32 // Samples containing the substring.
	remain    []uint32 // counts, with 0 for substrings in the dictionary.
	inSegment []uint16 // Occurrences in the current segment.
}

// coverHistory returns up to size bytes of content shared between the inputs,
// with the most valuable content last. It returns nil if there is none.
func coverHistory(input [][]byte, size, hashBytes int, printf func(string, ...any)) []byte {
	// Hold back every 4th sample, and all after coverTrainMax bytes, to compare segment lengths.
	var train, held [][]byte
	total, trained := 0, 0
	for i, b := range input {
		total += len(b)
		if i%4 == 3 || trained >= coverTrainMax {
			held = append(held, b)
		} else {
			train = append(train, b)
			trained += len(b)
		}
	}
	size = min(size, total)
	hashLog := min(max(bits.Len(uint(total)), coverMinHashLog), coverMaxHashLog)
	c := cover{
		hashBytes: hashBytes,
		hashShift: 64 - hashLog,
		data:      make([]byte, 0, total+8),
		tags:      make([]uint16, 1<<hashLog),
		counts:    make([]uint32, 1<<hashLog),
		remain:    make([]uint32, 1<<hashLog),
		inSegment: make([]uint16, 1<<hashLog),
	}
	c.add(train)
	k := c.segmentLength(size, held, printf)
	c.add(held)
	if k == 0 {
		// The held back samples share nothing with the rest, or there are none.
		k = c.segmentLength(size, input, printf)
	}
	if k == 0 {
		return nil
	}
	return c.build(size, k)
}

// segmentLength returns the segment length that compresses samples best,
// or 0 if no dictionary can be built or there are no samples.
func (c *cover) segmentLength(size int, samples [][]byte, printf func(string, ...any)) int {
	if len(samples) == 0 {
		return 0
	}
	length, best := 0, 0
	for _, k := range coverSegmentLengths {
		n := compressedSize(samples, c.build(size, k))
		printf("Segment length %d: %d bytes\n", k, n)
		if n > 0 && (length == 0 || n < best) {
			length, best = k, n
		}
	}
	return length
}

// add appends samples to the data and counts their substrings.
func (c *cover) add(samples [][]byte) {
	lastSample := c.remain // Not in use before build.
	clear(lastSample)
	for _, b := range samples {
		c.samples++
		start := len(c.data)
		c.data = append(c.data, b...)
		for i := start; i <= len(c.data)-c.hashBytes; i++ {
			h, tag := c.hash(i)
			if c.tags[h] != tag {
				if c.counts[h] > 1 {
					continue
				}
				c.tags[h], c.counts[h], lastSample[h] = tag, 0, 0
			}
			if lastSample[h] != c.samples {
				lastSample[h] = c.samples
				c.counts[h]++
			}
		}
	}
}

func (c *cover) hash(i int) (h uint32, tag uint16) {
	// data has capacity for 8 bytes after the last sample.
	u := binary.LittleEndian.Uint64(c.data[i : i+8])
	u = u << (64 - 8*c.hashBytes) * prime8bytes >> (c.hashShift - 16)
	return uint32(u >> 16), uint16(u)
}

// slot returns the table index of the substring at i, and whether it is the counted one.
func (c *cover) slot(i int) (h uint32, ok bool) {
	h, tag := c.hash(i)
	return h, c.tags[h] == tag
}

// build fills a dictionary from the end with segments of up to k bytes.
func (c *cover) build(size, k int) []byte {
	for i, n := range c.counts {
		if n == 1 {
			n = 0
		}
		c.remain[i] = n
	}
	sections := max(1, min(size/(k*coverPasses), len(c.data)/(k*10)))
	sectionLen := len(c.data) / sections
	dst := make([]byte, size)
	free := size
	done := make([]bool, sections)
	for i, left := 0, sections; free >= c.hashBytes && left > 0; i = (i + 1) % sections {
		if done[i] {
			continue
		}
		from, to := i*sectionLen, len(c.data)
		if i < sections-1 {
			to = from + sectionLen + c.hashBytes - 1
		}
		start, end := c.bestSegment(from, to, min(k, free))
		if start == end {
			done[i] = true
			left--
			continue
		}
		for j := start; j <= end-c.hashBytes; j++ {
			if h, ok := c.slot(j); ok {
				c.remain[h] = 0
			}
		}
		free -= end - start
		copy(dst[free:], c.data[start:end])
	}
	return dst[free:]
}

// bestSegment returns the segment of up to k bytes in data[from:to] with most
// remaining content, or an empty segment if there is none.
func (c *cover) bestSegment(from, to, k int) (start, end int) {
	var score, best uint64
	tail := from
	for i := from; i <= to-c.hashBytes; i++ {
		if h, ok := c.slot(i); ok {
			if c.inSegment[h] == 0 {
				score += uint64(c.remain[h])
			}
			c.inSegment[h]++
		}
		if i+c.hashBytes-tail > k {
			if h, ok := c.slot(tail); ok {
				c.inSegment[h]--
				if c.inSegment[h] == 0 {
					score -= uint64(c.remain[h])
				}
			}
			tail++
		}
		if score > best {
			best, start, end = score, tail, i+c.hashBytes
		}
	}
	for ; tail <= to-c.hashBytes; tail++ {
		h, _ := c.hash(tail)
		c.inSegment[h] = 0
	}
	if best == 0 {
		return 0, 0
	}
	used := func(i int) bool {
		h, ok := c.slot(i)
		return ok && c.remain[h] > 0
	}
	for !used(start) {
		start++
	}
	for !used(end - c.hashBytes) {
		end--
	}
	// Repeated content adds no score, but gives longer matches.
	for end < to && end-start < k && used(end-c.hashBytes+1) {
		end++
	}
	return start, end
}

// compressedSize returns the size of the samples when compressed with history
// as dictionary, or 0 if history cannot be used.
func compressedSize(samples [][]byte, history []byte) int {
	if len(history) < 8 {
		return 0
	}
	enc, err := zstd.NewWriter(nil, zstd.WithEncoderLevel(zstd.SpeedFastest), zstd.WithEncoderConcurrency(1),
		zstd.WithEncoderCRC(false), zstd.WithEncoderDictRaw(1, history))
	if err != nil {
		return 0
	}
	defer enc.Close()
	var buf []byte
	in, out := 0, 0
	for _, b := range samples {
		b = b[:min(len(b), coverEvalSample)]
		buf = enc.EncodeAll(b, buf[:0])
		out += len(buf)
		in += len(b)
		if in >= coverEvalTotal {
			break
		}
	}
	return out
}
