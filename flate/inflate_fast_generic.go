// Copyright 2026+ Klaus Post. All rights reserved.
// License information can be found in the LICENSE file.

//go:build (!amd64 && !arm64) || !gc || noasm

package flate

const (
	decodeFastAsmEnabled = false
	fastInputSlack       = 8
)

func decodeFast(
	pbuf []byte, pos int, fb uint64, fnb uint,
	hist []byte, wrPos, limit int,
	litTab *[litTableSize]uint32, distTab *[distTableSize]uint32,
) (int, uint64, uint, int, fastStatus) {
	return decodeFastGo(pbuf, pos, fb, fnb, hist, wrPos, limit, litTab, distTab)
}
