//go:build linux && !appengine

package zstd

import (
	"os"
	"syscall"
	"testing"
)

// guardDict places data at the end of a read-only page immediately before a
// PROT_NONE guard page so any read past the end (including from assembly, which
// -asan does not instrument) faults immediately.
func guardDict(tb testing.TB, data []byte) []byte {
	tb.Helper()
	pageSize := os.Getpagesize()
	dataPages := max((len(data)+pageSize-1)/pageSize, 1)
	dataBytes := dataPages * pageSize
	buf, err := syscall.Mmap(-1, 0, dataBytes+pageSize, syscall.PROT_READ|syscall.PROT_WRITE, syscall.MAP_PRIVATE|syscall.MAP_ANONYMOUS)
	if err != nil {
		tb.Fatalf("mmap guard dict: %v", err)
	}
	tb.Cleanup(func() {
		_ = syscall.Munmap(buf)
	})
	off := dataBytes - len(data)
	copy(buf[off:dataBytes], data)
	if err := syscall.Mprotect(buf[dataBytes:], syscall.PROT_NONE); err != nil {
		tb.Fatalf("mprotect guard page: %v", err)
	}
	if err := syscall.Mprotect(buf[:dataBytes], syscall.PROT_READ); err != nil {
		tb.Fatalf("mprotect dict read-only: %v", err)
	}
	return buf[off:dataBytes:dataBytes]
}
