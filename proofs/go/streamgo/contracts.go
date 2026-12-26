// Package streamgo is the part of huff0 that writes the streams.
//
//lean:import Bridge.StreamLoops
package streamgo

import "slices"

// full is c[:256].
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

// store64 stands for internal/le's Store64, which needs unsafe.
//
//lean:trusted
//lean:requires 0 <= i && i <= len(b)-8
//lean:ensures stored(old(b), b, i, v)
func store64(b []byte, i int, v uint64) { b[i] = byte(v) }

// coded says that the table in s has the codes that a decoder has for their lengths, and that the longest has actualTableLog bits.
//
//lean:def Zstd.Written.Code (s.cTable.data.toList.map (·.nBits.toNat)) (s.cTable.data.toList.map (·.val.toNat)) s.actualTableLog.toNat
func coded(s Scratch) bool { return true }

// known says that every byte of src has a code.
//
//lean:def Zstd.Written.Known (s.cTable.data.toList.map (·.nBits.toNat)) (src.data.toList.map (·.toNat))
func known(s Scratch, src []byte) bool { return true }

// unwritten says that e is d.
//
//lean:def e = d
func unwritten(d, e Scratch) bool { return true }

// sameTable says that d and e have the same table.
//
//lean:def e.cTable = d.cTable ∧ e.actualTableLog = d.actualTableLog
func sameTable(d, e Scratch) bool { return true }

// eq says that a and b have the same bytes.
//
//lean:def a = b
func eq(a, b []byte) bool { return true }

// begins says that r begins with c.
//
//lean:def r.data.size = 256 ∧ ∀ j : Nat, j < c.data.size → r.data[j]! = c.data[j]!
func begins(c, r cTable) bool { return true }

// keeps says that b has the first n bytes of a.
//
//lean:def (b.data.toList.map (·.toNat)).take n.toInt.toNat = (a.data.toList.map (·.toNat)).take n.toInt.toNat
func keeps(a, b []byte, n int) bool { return true }

// stored says that b is a with the 8 bytes of v at i.
//
//lean:def (b.data.toList.map (·.toNat)) = (a.data.toList.map (·.toNat)).take i.toInt.toNat ++ Zstd.Written.bytes v.toNat 8 ++ (a.data.toList.map (·.toNat)).drop (i.toInt.toNat + 8)
func stored(a, b []byte, i int, v uint64) bool { return true }

// waits says that no bits wait in s but those that nb counts.
//
//lean:def s.c.toNat < 2 ^ s.nb.toNat
func waits(s bitState) bool { return true }

// flushed says that r is s without the full bytes, which b has at s.pos, behind what a has before it.
//
//lean:def r.pos.toInt = s.pos.toInt + s.nb.toNat / 8 ∧ r.nb.toNat = s.nb.toNat % 8 ∧ r.c.toNat = s.c.toNat / 2 ^ (8 * (s.nb.toNat / 8)) ∧ (b.data.toList.map (·.toNat)).take r.pos.toInt.toNat = (a.data.toList.map (·.toNat)).take s.pos.toInt.toNat ++ Zstd.Written.bytes s.c.toNat (s.nb.toNat / 8)
func flushed(a, b []byte, s, r bitState) bool { return true }

// joined says that r is s with n more bits, those of v.
//
//lean:def r.pos = s.pos ∧ r.nb.toNat = s.nb.toNat + n.toNat ∧ r.c.toNat = Zstd.Written.put s.c.toNat s.nb.toNat v.toNat n.toNat
func joined(s, r bitState, v uint64, n uint) bool { return true }

// small says that the code of e has at most 11 bits, and no others are set.
//
//lean:def e.nBits.toNat ≤ 11 ∧ e.val.toNat < 2 ^ e.nBits.toNat
func small(e cTableEntry) bool { return true }

// four says that v has the codes a, b, c and d one after another, n bits together.
//
//lean:def n.toNat = a.nBits.toNat + b.nBits.toNat + c.nBits.toNat + d.nBits.toNat ∧ v.toNat = Zstd.Written.put (Zstd.Written.put (Zstd.Written.put a.val.toNat a.nBits.toNat b.val.toNat b.nBits.toNat) (a.nBits.toNat + b.nBits.toNat) c.val.toNat c.nBits.toNat) (a.nBits.toNat + b.nBits.toNat + c.nBits.toNat) d.val.toNat d.nBits.toNat
func four(a, b, c, d cTableEntry, v uint64, n uint) bool { return true }

// below says that v has at most n bits.
//
//lean:def v.toNat < 2 ^ n.toNat
func below(v uint64, n uint) bool { return true }

// writing says that out[len(dst):w.pos] and the bits in w are what a decoder needs for src[n+4:], and that out begins with dst.
//
//lean:def 0 ≤ w.pos.toInt ∧ Zstd.Written.Writing (dst.data.toList.map (·.toNat)) (out.data.toList.map (·.toNat)) w.c.toNat w.nb.toNat w.pos.toInt.toNat ((src.data.toList.map (·.toNat)).drop (n.toInt + 4).toNat) (s.cTable.data.toList.map (·.nBits.toNat)) s.actualTableLog.toNat
func writing(s Scratch, dst, out []byte, w bitState, src []byte, n int) bool { return true }

// ending says that the bits in b are what a decoder needs for src[n+i:].
//
//lean:def Zstd.Written.Writing (dst.data.toList.map (·.toNat)) (dst.data.toList.map (·.toNat)) b.bitContainer.toNat b.nBits.toNat dst.data.size ((src.data.toList.map (·.toNat)).drop (n.toInt + i.toInt).toNat) (s.cTable.data.toList.map (·.nBits.toNat)) s.actualTableLog.toNat
func ending(s Scratch, dst []byte, b bitWriter, src []byte, n, i int) bool { return true }

// clean says that no bits wait in b but those that nBits counts.
//
//lean:def b.nBits.toNat ≤ 64 ∧ b.bitContainer.toNat < 2 ^ b.nBits.toNat
func clean(b bitWriter) bool { return true }

// added says that c is b with n more bits, those of v.
//
//lean:def (⟨b.bitContainer.toNat, b.nBits.toNat, (b.out.data.toList.map (·.toNat))⟩ : Zstd.Written.Bits).Added ⟨c.bitContainer.toNat, c.nBits.toNat, (c.out.data.toList.map (·.toNat))⟩ v.toNat n.toNat
func added(b, c bitWriter, v uint16, n uint8) bool { return true }

// all says that out has all bits of b, and those that waited are in as few bytes as they need.
//
//lean:def (out.data.toList.map (·.toNat)) = (b.out.data.toList.map (·.toNat)) ++ Zstd.Written.bytes b.bitContainer.toNat ((b.nBits.toNat + 7) / 8)
func all(b bitWriter, out []byte) bool { return true }

// closed says that out has all bits of b, and a one bit behind them.
//
//lean:def (out.data.toList.map (·.toNat)) = (b.out.data.toList.map (·.toNat)) ++ Zstd.Written.bytes (Zstd.Written.put b.bitContainer.toNat b.nBits.toNat 1 1) ((b.nBits.toNat + 8) / 8)
func closed(b bitWriter, out []byte) bool { return true }

// aligning says that out has the first i of these bytes.
//
//lean:def (out.data.toList.map (·.toNat)) = (b.out.data.toList.map (·.toNat)) ++ Zstd.Written.bytes b.bitContainer.toNat i.toNat
func aligning(b bitWriter, out []byte, i uint8) bool { return true }

// streamed says that out is dst and a stream for src.
//
//lean:def Zstd.Written.Streamed (dst.data.toList.map (·.toNat)) (out.data.toList.map (·.toNat)) (src.data.toList.map (·.toNat)) (s.cTable.data.toList.map (·.nBits.toNat)) s.actualTableLog.toNat
func streamed(s Scratch, dst, src, out []byte) bool { return true }

// streamed4 says that out is dst and four streams for src, with their sizes.
//
//lean:def Zstd.Written.Streamed4 (dst.data.toList.map (·.toNat)) (out.data.toList.map (·.toNat)) (src.data.toList.map (·.toNat)) (s.cTable.data.toList.map (·.nBits.toNat)) s.actualTableLog.toNat
func streamed4(s Scratch, dst, src, out []byte) bool { return true }

// quarters says that out is dst, six bytes with the sizes of the first i streams, and these streams, for n bytes of src each, and that rest is what is left of src.
//
//lean:def Zstd.Written.Quarters (dst.data.toList.map (·.toNat)) (src.data.toList.map (·.toNat)) (rest.data.toList.map (·.toNat)) (out.data.toList.map (·.toNat)) (s.cTable.data.toList.map (·.nBits.toNat)) s.actualTableLog.toNat n.toInt.toNat i.toInt.toNat
func quarters(s Scratch, dst, src, rest, out []byte, n, i int) bool { return true }
