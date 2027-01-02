// Package fsego is fse's Decompress, which decodes the weights of a Huffman table for huff0.
//
//lean:import TCB.Huff
package fsego

import "slices"

// inside says that the n bytes at i are in b.
//
//lean:def i.toNat + n.toNat ≤ b.data.size
func inside(i, n uint, b []byte) bool { return true }

// loaded64 says that v is the 8 bytes at i.
//
//lean:def v.toNat = Zstd.Huff.stream (b.data.toList.map (·.toNat)) / 2 ^ (8 * i.toNat) % 2 ^ 64
func loaded64(b []byte, i uint, v uint64) bool { return true }

// eq says that a and b have the same bytes.
//
//lean:def a = b
func eq(a, b []byte) bool { return true }

// load64 stands for encoding/binary's LittleEndian.Uint64 of the bytes at i.
//
//lean:trusted
//lean:requires inside(i, 8, b)
//lean:ensures eq(b, old(b)) && loaded64(b, i, result)
func load64(b []byte, i uint) uint64 { return uint64(b[i]) }

// What follows stands in for code of the package: a cut in annotate.py puts it there. It must do what that code does.

// head is norm[:n].
//
//lean:requires len(norm) == 256 && n <= 256
//lean:ensures len(result) == int(n) && begins(norm, result)
func head(norm [maxSymbolValue + 1]int16, n uint16) []int16 { return slices.Clone(norm[:n]) }

// unread is b.unread(), where in_ is the memory that b reads.
//
//lean:requires eq(in_, b.b) && 0 <= b.off && b.off <= len(b.b)
//lean:ensures behind(b, result)
func unread(b byteReader, in_ []byte) []byte { return in_[b.off:] }
