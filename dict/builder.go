// Copyright 2023+ Klaus Post. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package dict

import (
	"bytes"
	"errors"
	"fmt"
	"io"
	"slices"

	"github.com/klauspost/compress/s2"
	"github.com/klauspost/compress/zstd"
)

type Options struct {
	// MaxDictSize is the max size of the backreference dictionary.
	MaxDictSize int

	// HashBytes is the minimum length to index.
	// Must be >=4 and <=8
	HashBytes int

	// Debug output
	Output io.Writer

	// ZstdDictID is the Zstd dictionary ID to use.
	// Leave at zero to derive one from the dictionary.
	ZstdDictID uint32

	// ZstdDictCompat will make the dictionary compatible with Zstd v1.5.5 and earlier.
	// See https://github.com/facebook/zstd/issues/3724
	ZstdDictCompat bool

	// Use the specified encoder level for Zstandard dictionaries.
	// The dictionary will be built using the specified encoder level,
	// which will reflect speed and make the dictionary tailored for that level.
	// If not set zstd.SpeedBestCompression will be used.
	ZstdLevel zstd.EncoderLevel

	outFormat int
}

const (
	formatRaw = iota
	formatZstd
	formatS2
)

// BuildZstdDict will build a Zstandard dictionary from the provided input.
func BuildZstdDict(input [][]byte, o Options) ([]byte, error) {
	o.outFormat = formatZstd
	return buildDict(input, o)
}

// BuildS2Dict will build a S2 dictionary from the provided input.
func BuildS2Dict(input [][]byte, o Options) ([]byte, error) {
	o.outFormat = formatS2
	if o.MaxDictSize > s2.MaxDictSize {
		return nil, errors.New("max dict size too large")
	}
	return buildDict(input, o)
}

// BuildRawDict will build a raw dictionary from the provided input.
// This can be used for deflate, lz4 and others.
func BuildRawDict(input [][]byte, o Options) ([]byte, error) {
	o.outFormat = formatRaw
	return buildDict(input, o)
}

func buildDict(input [][]byte, o Options) ([]byte, error) {
	if len(input) == 0 {
		return nil, fmt.Errorf("no input provided")
	}
	if o.HashBytes < 4 || o.HashBytes > 8 {
		return nil, fmt.Errorf("HashBytes must be >= 4 and <= 8")
	}
	if o.MaxDictSize < 8 {
		return nil, fmt.Errorf("MaxDictSize must be >= 8")
	}
	printf := func(s string, args ...any) {
		if o.Output != nil {
			fmt.Fprintf(o.Output, s, args...)
		}
	}
	samples := make([][]byte, 0, len(input))
	for _, b := range input {
		if len(b) >= 8 {
			samples = append(samples, b)
		}
	}
	if len(samples) == 0 {
		return nil, fmt.Errorf("no input is 8 bytes or longer")
	}
	if !slices.ContainsFunc(samples, func(b []byte) bool { return !bytes.Equal(b, samples[0]) }) {
		return nil, fmt.Errorf("need at least 2 different inputs")
	}
	history := coverHistory(samples, o.MaxDictSize, o.HashBytes, printf)
	if len(history) < 8 {
		return nil, fmt.Errorf("inputs share too little content")
	}
	if o.outFormat == formatRaw {
		return history, nil
	}

	if o.outFormat == formatS2 {
		dict := s2.MakeDict(history, commonStart(samples))
		if dict == nil {
			return nil, fmt.Errorf("unable to create s2 dictionary")
		}
		return dict.Bytes(), nil
	}

	printf("\nCompressing.\n")
	return zstd.BuildDict(zstd.BuildDictOptions{
		ID:         o.ZstdDictID,
		Contents:   input,
		History:    history,
		Offsets:    [3]int{1, 4, 8},
		CompatV155: o.ZstdDictCompat,
		Level:      o.ZstdLevel,
		DebugOut:   o.Output,
	})
}

// commonStart returns the longest start of 5 to 8 bytes that most samples share, or nil if there is none.
func commonStart(samples [][]byte) []byte {
	for n := 8; n >= 5; n-- {
		starts := make(map[string]int)
		for _, b := range samples {
			start := string(b[:n])
			if starts[start]++; starts[start] > len(samples)/2 {
				return b[:n]
			}
		}
	}
	return nil
}
