// Package guard provides test memory between inaccessible pages, so accesses outside a buffer fault.
package guard

import (
	"os"
	"testing"
	"unsafe"
)

// Buffer is memory between two inaccessible pages.
type Buffer struct {
	b    []byte
	free func()
	ro   []byte // the read-only part of b
}

// New returns a Buffer with room for size bytes.
// Where page protection is unsupported, the memory is not guarded.
func New(size int) (*Buffer, error) {
	b, free, err := mapPages(size)
	if err != nil {
		return nil, err
	}
	return &Buffer{b: b, free: free}, nil
}

// ForTest returns a Buffer with room for size bytes that is freed when tb's test ends.
func ForTest(tb testing.TB, size int) *Buffer {
	tb.Helper()
	g, err := New(size)
	if err != nil {
		tb.Fatal(err)
	}
	tb.Cleanup(g.Free)
	return g
}

// Output returns n zero bytes flush against an inaccessible page after them, freed when tb's test ends.
func Output(tb testing.TB, n int) []byte {
	tb.Helper()
	return ForTest(tb, n).Slice(n, true)
}

// Input returns a read-only copy of b flush against an inaccessible page after it, freed when tb's test ends.
func Input(tb testing.TB, b []byte) []byte {
	tb.Helper()
	return ForTest(tb, len(b)).ReadOnlyCopy(b, true)
}

// Slice returns n bytes flush against the inaccessible page after them if atEnd,
// else against the one before them.
func (g *Buffer) Slice(n int, atEnd bool) []byte {
	if atEnd {
		if n == 0 && supported {
			// Slicing to zero capacity keeps the body's address; point at the guard page.
			return unsafe.Slice((*byte)(unsafe.Add(unsafe.Pointer(unsafe.SliceData(g.b)), len(g.b))), 0)
		}
		return g.b[len(g.b)-n : len(g.b) : len(g.b)]
	}
	return g.b[:n:n]
}

// Filled returns n bytes flush against the inaccessible page after them, all set to b,
// so bytes a caller leaves unwritten keep a known value when the Buffer is reused.
func (g *Buffer) Filled(n int, b byte) []byte {
	s := g.Slice(n, true)
	if n > 0 {
		s[0] = b
		for i := 1; i < n; i *= 2 {
			copy(s[i:], s[:i])
		}
	}
	return s
}

// SetReadOnly makes the Buffer read-only, so writes to it fault, or writable again.
// It panics if the protection cannot be changed.
func (g *Buffer) SetReadOnly(ro bool) {
	g.ro = nil
	if ro {
		g.ro = g.b
	}
	mustProtect(g.b, ro)
}

// ReadOnlyCopy copies b flush against the inaccessible page after it if atEnd, else before it,
// and makes the copy read-only, so writes to it and reads past that end of it fault.
// The Buffer can be reused for another copy. It panics if the protection cannot be changed.
func (g *Buffer) ReadOnlyCopy(b []byte, atEnd bool) []byte {
	if len(g.ro) > 0 {
		mustProtect(g.ro, false)
		g.ro = nil
	}
	s := g.Slice(len(b), atEnd)
	copy(s, b)
	if len(s) == 0 {
		return s
	}
	// Only the pages holding s: changing protection costs time per page.
	pg := os.Getpagesize()
	lo, hi := 0, min((len(s)+pg-1)&^(pg-1), len(g.b))
	if atEnd {
		lo, hi = (len(g.b)-len(s))&^(pg-1), len(g.b)
	}
	g.ro = g.b[lo:hi]
	mustProtect(g.ro, true)
	return s
}

func mustProtect(b []byte, ro bool) {
	if err := protect(b, ro); err != nil {
		panic(err)
	}
}

// Free unmaps the Buffer.
func (g *Buffer) Free() {
	g.free()
}
