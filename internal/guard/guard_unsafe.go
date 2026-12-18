//go:build !nounsafe

package guard

import "unsafe"

// pastEnd returns an empty slice at the address after b.
// Slicing to zero capacity keeps b's address instead.
func pastEnd(b []byte) []byte {
	return unsafe.Slice((*byte)(unsafe.Add(unsafe.Pointer(unsafe.SliceData(b)), len(b))), 0)
}
