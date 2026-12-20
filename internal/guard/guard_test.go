//go:build !nounsafe

package guard

import (
	"os"
	"runtime/debug"
	"testing"
	"unsafe"
)

func TestFault(t *testing.T) {
	if !supported {
		t.Skip("page guards unsupported")
	}
	defer debug.SetPanicOnFault(debug.SetPanicOnFault(true))
	g, err := New(10000)
	if err != nil {
		t.Fatal(err)
	}
	defer g.Free()
	for _, n := range []int{0, 1, 100, 10000} {
		for _, atEnd := range []bool{false, true} {
			b := g.Slice(n, atEnd)
			if len(b) != n || cap(b) != n {
				t.Fatalf("n %d atEnd %v: len %d cap %d", n, atEnd, len(b), cap(b))
			}
			for i := range b {
				b[i] = byte(i)
			}
			off := -1
			if atEnd {
				off = n
			}
			p := unsafe.Add(unsafe.Pointer(unsafe.SliceData(b)), off)
			if !faults(func() { *(*byte)(p) = 1 }) {
				t.Errorf("n %d atEnd %v: no fault at offset %d", n, atEnd, off)
			}
		}
	}
}

func TestReadOnly(t *testing.T) {
	if !supported {
		t.Skip("page guards unsupported")
	}
	defer debug.SetPanicOnFault(debug.SetPanicOnFault(true))
	// Whole pages: a copy at one end must leave a writable page at the other.
	g, err := New(3 * os.Getpagesize())
	if err != nil {
		t.Fatal(err)
	}
	defer g.Free()
	b := g.Slice(100, true)
	b[0] = 1
	for i, ro := range []bool{true, false, true, false} {
		g.SetReadOnly(ro)
		if b[0] != 1 {
			t.Fatalf("round %d: lost contents", i)
		}
		if got := faults(func() { b[len(b)-1] = 2 }); got != ro {
			t.Errorf("round %d: read-only %v, write faulted %v", i, ro, got)
		}
	}
	// A reused Buffer must release the previous copy's protection.
	whole := g.Slice(len(g.b), true)
	for _, tc := range []struct {
		in    string
		atEnd bool
	}{{string(make([]byte, len(g.b))), true}, {"first", true}, {"second", false}, {"third", true}} {
		c := g.ReadOnlyCopy([]byte(tc.in), tc.atEnd)
		if string(c) != tc.in || cap(c) != len(tc.in) {
			t.Fatalf("copy %q, cap %d", c, cap(c))
		}
		if !faults(func() { c[0] = 0 }) {
			t.Errorf("%q: write to copy did not fault", tc.in)
		}
		far := 0
		if !tc.atEnd {
			far = len(whole) - 1
		}
		if len(c) < len(whole) && faults(func() { whole[far] = 0 }) {
			t.Errorf("%q: write to another page faulted", tc.in)
		}
		off := -1
		if tc.atEnd {
			off = len(c)
		}
		p := unsafe.Add(unsafe.Pointer(unsafe.SliceData(c)), off)
		if !faults(func() { sink = *(*byte)(p) }) {
			t.Errorf("%q: read at offset %d did not fault", tc.in, off)
		}
	}
}

func TestFilled(t *testing.T) {
	g := ForTest(t, 5000)
	for _, n := range []int{0, 1, 3, 4096, 5000} {
		s := g.Filled(n, byte(n))
		if len(s) != n || cap(s) != n {
			t.Fatalf("n %d: len %d cap %d", n, len(s), cap(s))
		}
		for i, v := range s {
			if v != byte(n) {
				t.Fatalf("n %d: s[%d] = %d", n, i, v)
			}
		}
	}
}

// sink keeps a read from being optimized away.
var sink byte

// faults reports whether f faults. Windows dispatches a fault on the stack it happens on, which can need more room than
// a small goroutine stack has left, and Go then aborts. So a large frame grows the stack first, which keeps its size.
func faults(f func()) (ok bool) {
	defer func() { ok = recover() != nil }()
	growStack(0)
	f()
	return false
}

//go:noinline
func growStack(i int) byte {
	var b [32 << 10]byte
	b[i] = 1
	return b[len(b)-1-i]
}
