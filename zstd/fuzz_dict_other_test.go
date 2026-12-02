//go:build !linux || appengine

package zstd

import "testing"

func guardDict(_ testing.TB, data []byte) []byte {
	out := make([]byte, len(data))
	copy(out, data)
	return out
}
