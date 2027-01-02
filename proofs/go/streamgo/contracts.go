// Package streamgo is the part of huff0 that writes the streams.
//
//lean:import TCB.Written
package streamgo

import "slices"

// store64 stands for internal/le's Store64, which needs unsafe.
//
//lean:trusted
//lean:requires 0 <= i && i <= len(b)-8
//lean:ensures stored(old(b), b, i, v)
func store64(b []byte, i int, v uint64) { b[i] = byte(v) }

// stored says that b is a with the 8 bytes of v at i.
//
//lean:def (b.data.toList.map (·.toNat)) = (a.data.toList.map (·.toNat)).take i.toInt.toNat ++ Zstd.Written.bytes v.toNat 8 ++ (a.data.toList.map (·.toNat)).drop (i.toInt.toNat + 8)
func stored(a, b []byte, i int, v uint64) bool { return true }

// What follows stands in for code of the package: a cut in annotate.py puts it there. It must do what that code does.

// full is c[:256]. In huff0 the rest can hold anything, so the contract says nothing of it.
//
//lean:requires len(c) <= 256
//lean:ensures begins(c, result)
func full(c cTable) cTable {
	r := slices.Clone(c)
	r = append(r, make([]cTableEntry, 256-len(c))...)
	return r
}

// grow is out[:pos] with room for at least n more bytes. How many there are is not known, because Go chooses the capacity.
//
//lean:requires 0 <= pos && pos <= len(out) && pos < 1<<45 && 0 <= n && n < 1<<45
//lean:ensures pos+n <= len(result) && len(result) < 1<<50 && keeps(out, result, pos)
func grow(out []byte, pos, n int) []byte {
	r := slices.Clone(out[:pos])
	r = append(r, make([]byte, n)...)
	return r
}
