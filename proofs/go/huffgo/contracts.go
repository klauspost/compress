// Package huffgo is huff0's Decompress1X and Decompress4X, with the contracts of the assembly that they call, and ReadTable, which makes their tables.
//
//lean:import TCB.Weight
//lean:import TCB.Input
//lean:import TCB.Coded
package huffgo

import "slices"

// valid says that the table is one that a Huffman code can have.
//
//lean:def (⟨d.actualTableLog.toNat, fun x => (d.dt.single.data.toList.map (·.entry.toNat)).getD x 0⟩ : Zstd.Huff.Table).Valid ∧ d.dt.single.data.size = 2048
func valid(d Decoder) bool { return true }

// bad says that in is not a stream: it is empty, or it has no start.
//
//lean:def (in_.data.toList.map (·.toNat)).getLastD 0 = 0
func bad(in_ []byte) bool { return true }

// inside says that the n bytes at i are in b.
//
//lean:def i.toNat + n.toNat ≤ b.data.size
func inside(i, n uint, b []byte) bool { return true }

// loaded32 says that v is the 4 bytes at i.
//
//lean:def v.toNat = Zstd.Huff.stream (b.data.toList.map (·.toNat)) / 2 ^ (8 * i.toNat) % 2 ^ 32
func loaded32(b []byte, i uint, v uint32) bool { return true }

// loaded64 says that v is the 8 bytes at i.
//
//lean:def v.toNat = Zstd.Huff.stream (b.data.toList.map (·.toNat)) / 2 ^ (8 * i.toNat) % 2 ^ 64
func loaded64(b []byte, i uint, v uint64) bool { return true }

// decodes says that out is what the stream src decodes to.
//
//lean:def Zstd.Huff.Decodes ⟨d.actualTableLog.toNat, fun x => (d.dt.single.data.toList.map (·.entry.toNat)).getD x 0⟩ (Zstd.Huff.stream (src.data.toList.map (·.toNat))) (Zstd.Huff.start (src.data.toList.map (·.toNat))) (out.data.toList.map (·.toNat))
func decodes(d Decoder, src, out []byte) bool { return true }

// nothing says that the stream src decodes to nothing that fits in room bytes.
//
//lean:def ∀ out, Zstd.Huff.Decodes ⟨d.actualTableLog.toNat, fun x => (d.dt.single.data.toList.map (·.entry.toNat)).getD x 0⟩ (Zstd.Huff.stream (src.data.toList.map (·.toNat))) (Zstd.Huff.start (src.data.toList.map (·.toNat))) out → room.toInt < out.length
func nothing(d Decoder, src []byte, room int) bool { return true }

// eq says that a and b have the same bytes.
//
//lean:def a = b
func eq(a, b []byte) bool { return true }

// equal says that d and e are the same.
//
//lean:def d = e
func equal(d, e Decoder) bool { return true }

// load32 stands for internal/le's Load32, which needs unsafe.
//
//lean:trusted
//lean:requires inside(i, 4, b)
//lean:ensures eq(b, old(b)) && loaded32(b, i, result)
func load32(b []byte, i uint) uint32 { return uint32(b[i]) }

// load64 stands for internal/le's Load64, which needs unsafe.
//
//lean:trusted
//lean:requires inside(i, 8, b)
//lean:ensures eq(b, old(b)) && loaded64(b, i, result)
func load64(b []byte, i uint) uint64 { return uint64(b[i]) }

// codes says that a code in the table has all the entries that begin with it.
//
//lean:def (⟨d.actualTableLog.toNat, fun x => (d.dt.single.data.toList.map (·.entry.toNat)).getD x 0⟩ : Zstd.Huff.Table).Prefix
func codes(d Decoder) bool { return true }

// decodes4 says that out is what the four streams in src decode to.
//
//lean:def Zstd.Huff.Decodes4 ⟨d.actualTableLog.toNat, fun x => (d.dt.single.data.toList.map (·.entry.toNat)).getD x 0⟩ (src.data.toList.map (·.toNat)) (out.data.toList.map (·.toNat))
func decodes4(d Decoder, src, out []byte) bool { return true }

// nothing4 says that nothing is that has the length of dst.
//
//lean:def Zstd.Huff.Nothing4 ⟨d.actualTableLog.toNat, fun x => (d.dt.single.data.toList.map (·.entry.toNat)).getD x 0⟩ (src.data.toList.map (·.toNat)) dst.data.size
func nothing4(d Decoder, src, dst []byte) bool { return true }

// decompress4X8bit stands for huff0's, which has no assembly. Nothing is said of what it does.
//
//lean:trusted
func (d *Decoder) decompress4X8bit(dst, src []byte) ([]byte, error) {
	dst[0] = src[0]
	return nil, nil
}

// coded says that s has the code of the same weights for the next block: for each symbol the one that a decoder has.
//
//lean:def s.prevTableLog = s.actualTableLog ∧ s.canRestore = false ∧ s.prevTable.data.toList.map (·.nBits.toNat) = ((s.huffWeight.data.toList.map (·.toNat)).take s.symbolLen.toNat).map (Zstd.Written.length s.actualTableLog.toNat) ∧ Zstd.Written.Code (s.prevTable.data.toList.map (·.nBits.toNat)) (s.prevTable.data.toList.map (·.val.toNat)) s.prevTableLog.toNat
func coded(s Scratch) bool { return true }

// made says that the table is one that a Decoder can use, for Decompress4X too, and the one that the format makes from the weights in s.
//
//lean:def valid ⟨s.dt, s.actualTableLog⟩ ∧ codes ⟨s.dt, s.actualTableLog⟩ ∧ Zstd.Huff.Whole s.actualTableLog.toNat ((s.huffWeight.data.toList.map (·.toNat)).take s.symbolLen.toNat) ∧ Zstd.Huff.Entries s.actualTableLog.toNat ((s.huffWeight.data.toList.map (·.toNat)).take s.symbolLen.toNat) (fun x => (s.dt.single.data.toList.map (·.entry.toNat)).getD x 0)
func made(s Scratch) bool { return true }

// taken says that the weights in s are those that src begins with, with the last one, and that remain is what comes behind them.
//
//lean:def Zstd.Huff.Taken (src.data.toList.map (·.toNat)) ((s.huffWeight.data.toList.map (·.toNat)).take s.symbolLen.toNat) (remain.data.toList.map (·.toNat))
func taken(src []byte, s Scratch, remain []byte) bool { return true }

// unfit says that src doesn't begin with the weights of a table.
//
//lean:def Zstd.Huff.Bad (src.data.toList.map (·.toNat))
func unfit(src []byte) bool { return true }

// full says that b is as the assembly needs it.
//
//lean:def b.«in» = in_ ∧ (⟨b.off.toNat, b.bitsRead.toNat, b.value.toNat⟩ : Zstd.Huff.Rd).Full (in_.data.toList.map (·.toNat))
func full(b bitReaderShifted, in_ []byte) bool { return true }

// asked4 is what the assembly for four streams asks for.
//
//lean:def br.data.size = 4 ∧ 0 ≤ ev.toInt ∧ 0 ≤ limit.toInt ∧ Zstd.Huff.Asked4 (src.data.toList.map (·.toNat)) (fun i => (br.data[i]!).«in».data.toList.map (·.toNat)) (fun i => ⟨(br.data[i]!).off.toNat, (br.data[i]!).bitsRead.toNat, (br.data[i]!).value.toNat⟩) dst.data.size ev.toInt.toNat limit.toInt.toNat (Zstd.Huff.from4 (src.data.toList.map (·.toNat)))
func asked4(br []bitReaderShifted, dst []byte, ev, limit int, src []byte) bool { return true }

// What follows stands in for code of the package: a cut in annotate.py puts it there. It must do what that code does.

// after is b[n:].
//
//lean:requires 0 <= n && n <= len(b)
//lean:ensures len(result) == len(b)-n && behind(b, n, result)
func after(b []byte, n int) []byte { return b[n:] }

// before is b[:n].
//
//lean:requires 0 <= n && n <= len(b)
//lean:ensures len(result) == n && front(b, n, result)
func before(b []byte, n int) []byte { return b[:n] }

// weights is w[:n].
//
//lean:requires len(w) == 256 && n <= 256
//lean:ensures len(result) == int(n) && firsts(w, n, result)
func weights(w [256]byte, n uint16) []byte { return slices.Clone(w[:n]) }

// room is where ReadTable makes the code: 256 entries of the memory that t has, or new ones. It says nothing of what they hold.
//
//lean:ensures len(result) == 256
func room(t []cTableEntry) []cTableEntry { return make([]cTableEntry, 256) }

// keys is t[:n].
//
//lean:requires len(t) == 256 && n <= 256
//lean:ensures len(result) == int(n) && firstKeys(t, n, result)
func keys(t []cTableEntry, n uint16) []cTableEntry { return slices.Clone(t[:n]) }
