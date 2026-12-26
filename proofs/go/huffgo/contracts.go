// Package huffgo is huff0's Decompress1X and Decompress4X, with the contracts of the assembly that they call, and ReadTable, which makes their tables.
//
//lean:import Bridge.HuffSpec
//lean:import Bridge.HuffLoop
//lean:import Bridge.HuffLoop4
//lean:import Bridge.WeightFacts
//lean:import Bridge.WeightInput
package huffgo

import "slices"

// valid says that the table is one that a Huffman code can have.
//
//lean:def (⟨d.actualTableLog.toNat, fun x => (d.dt.single.data.toList.map (·.entry.toNat)).getD x 0⟩ : Zstd.Huff.Table).Valid ∧ d.dt.single.data.size = 2048
func valid(d Decoder) bool { return true }

// within says that b is in the stream in.
//
//lean:def b.«in» = in_ ∧ (⟨b.off.toNat, b.bitsRead.toNat, b.value.toNat⟩ : Zstd.Huff.Rd).Ok (in_.data.toList.map (·.toNat))
func within(b bitReaderShifted, in_ []byte) bool { return true }

// full says that b is as the assembly needs it.
//
//lean:def b.«in» = in_ ∧ (⟨b.off.toNat, b.bitsRead.toNat, b.value.toNat⟩ : Zstd.Huff.Rd).Full (in_.data.toList.map (·.toNat))
func full(b bitReaderShifted, in_ []byte) bool { return true }

// same says that b and c are at the same bit.
//
//lean:def (⟨b.off.toNat, b.bitsRead.toNat, b.value.toNat⟩ : Zstd.Huff.Rd).at = (⟨c.off.toNat, c.bitsRead.toNat, c.value.toNat⟩ : Zstd.Huff.Rd).at
func same(b, c bitReaderShifted) bool { return true }

// started says that b is at the start of the stream in, with a full window if there is one.
//
//lean:def (⟨b.off.toNat, b.bitsRead.toNat, b.value.toNat⟩ : Zstd.Huff.Rd).at = Zstd.Huff.start (in_.data.toList.map (·.toNat)) ∧ (8 ≤ b.off.toNat → b.off.toNat + 8 ≤ in_.data.size ∧ b.bitsRead.toNat ≤ 8)
func started(b bitReaderShifted, in_ []byte) bool { return true }

// bad says that in is not a stream: it is empty, or it has no start.
//
//lean:def (in_.data.toList.map (·.toNat)).getLastD 0 = 0
func bad(in_ []byte) bool { return true }

// log2 is n == log2(v).
//
//lean:def n.toNat = Nat.log2 v.toNat
func log2(v, n uint32) bool { return true }

// peeked says that r is the n highest bits of v.
//
//lean:def 1 ≤ n.toNat → n.toNat ≤ 16 → r.toNat = v.toNat / 2 ^ (64 - n.toNat)
func peeked(v uint64, n uint8, r uint16) bool { return true }

// advanced says that c is b with n more bits consumed.
//
//lean:def c.«in» = b.«in» ∧ c.off = b.off ∧ c.bitsRead = b.bitsRead + n ∧ (n.toNat < 64 → c.value.toNat = b.value.toNat * 2 ^ n.toNat % 2 ^ 64)
func advanced(b, c bitReaderShifted, n uint8) bool { return true }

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

// looped is what the assembly promises.
//
//lean:def 0 ≤ k.toInt ∧ Zstd.Huff.Looped ⟨d.actualTableLog.toNat, fun x => (d.dt.single.data.toList.map (·.entry.toNat)).getD x 0⟩ (b.«in».data.toList.map (·.toNat)) ⟨b.off.toNat, b.bitsRead.toNat, b.value.toNat⟩ ⟨c.off.toNat, c.bitsRead.toNat, c.value.toNat⟩ (dst.data.toList.map (·.toNat)) (dst2.data.toList.map (·.toNat)) k.toInt.toNat
func looped(d Decoder, b, c bitReaderShifted, dst, dst2 []byte, k int) bool { return true }

// decodes says that out is what the stream src decodes to.
//
//lean:def Zstd.Huff.Decodes ⟨d.actualTableLog.toNat, fun x => (d.dt.single.data.toList.map (·.entry.toNat)).getD x 0⟩ (Zstd.Huff.stream (src.data.toList.map (·.toNat))) (Zstd.Huff.start (src.data.toList.map (·.toNat))) (out.data.toList.map (·.toNat))
func decodes(d Decoder, src, out []byte) bool { return true }

// nothing says that the stream src decodes to nothing that fits in room bytes.
//
//lean:def ∀ out, Zstd.Huff.Decodes ⟨d.actualTableLog.toNat, fun x => (d.dt.single.data.toList.map (·.entry.toNat)).getD x 0⟩ (Zstd.Huff.stream (src.data.toList.map (·.toNat))) (Zstd.Huff.start (src.data.toList.map (·.toNat))) out → room.toInt < out.length
func nothing(d Decoder, src []byte, room int) bool { return true }

// going is what the loop in Go keeps: all is well after the symbols in dst, or the stream ended inside one of them.
//
//lean:def (dst.data.size : Int) ≤ room.toInt ∧ Zstd.Huff.Going ⟨d.actualTableLog.toNat, fun x => (d.dt.single.data.toList.map (·.entry.toNat)).getD x 0⟩ (src.data.toList.map (·.toNat)) (b.«in».data.toList.map (·.toNat)) ⟨b.off.toNat, b.bitsRead.toNat, b.value.toNat⟩ (dst.data.toList.map (·.toNat)) left.toNat
func going(d Decoder, src []byte, b bitReaderShifted, dst []byte, left uint, room int) bool {
	return true
}

// eq says that a and b have the same bytes.
//
//lean:def a = b
func eq(a, b []byte) bool { return true }

// eqr is b == c, which Go has not for a struct with a slice.
//
//lean:def b = c
func eqr(b, c bitReaderShifted) bool { return true }

// filling says that c is b with some bytes more in value, of the last 4 of the stream.
//
//lean:def c.«in» = b.«in» ∧ b.off.toNat ≤ 4 ∧ 32 ≤ b.bitsRead.toNat ∧ c.off.toNat ≤ b.off.toNat ∧ c.bitsRead.toNat + 8 * b.off.toNat = b.bitsRead.toNat + 8 * c.off.toNat ∧ (b.off = c.off → c = b) ∧ (within b b.«in» → within c c.«in»)
func filling(b, c bitReaderShifted) bool { return true }

// left says that n is remaining(b), as Go computes it: bitsRead can be above 64.
//
//lean:def n.toNat = (8 * b.off.toNat + (320 - b.bitsRead.toNat) % 256) % 2 ^ 64
func left(b bitReaderShifted, n uint) bool { return true }

// done says that b is at the end of the stream, and not behind it.
//
//lean:def (8 * b.off.toNat + (320 - b.bitsRead.toNat) % 256) % 2 ^ 64 = 0 ∧ b.bitsRead.toNat ≤ 64
func done(b bitReaderShifted) bool { return true }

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

// decompress1x_4b_main_loop_asm stands for the call of the assembly. Bridge/Trusted.lean proves the contract.
//
//lean:trusted
//lean:requires d != nil && br != nil && valid(*d) && d.actualTableLog <= 4 && full(*br, br.in) && len(br.in) < 1<<45 && 1 <= len(dst) && len(dst) < 1<<45
//lean:ensures br != nil && eq(br.in, old(br).in) && looped(*d, *old(br), *br, old(dst), dst, result)
func (d *Decoder) decompress1x_4b_main_loop_asm(br *bitReaderShifted, dst []byte) int {
	br.off = 0
	dst[0] = br.in[0]
	return 0
}

// decompress1x_8b_main_loop_asm stands for the call of the assembly. Bridge/Trusted.lean proves the contract.
//
//lean:trusted
//lean:requires d != nil && br != nil && valid(*d) && d.actualTableLog <= 8 && full(*br, br.in) && len(br.in) < 1<<45 && 1 <= len(dst) && len(dst) < 1<<45
//lean:ensures br != nil && eq(br.in, old(br).in) && looped(*d, *old(br), *br, old(dst), dst, result)
func (d *Decoder) decompress1x_8b_main_loop_asm(br *bitReaderShifted, dst []byte) int {
	br.off = 0
	dst[0] = br.in[0]
	return 0
}

// decompress1x_main_loop_asm stands for the call of the assembly. Bridge/Trusted.lean proves the contract.
//
//lean:trusted
//lean:requires d != nil && br != nil && valid(*d) && d.actualTableLog <= 11 && full(*br, br.in) && len(br.in) < 1<<45 && 1 <= len(dst) && len(dst) < 1<<45
//lean:ensures br != nil && eq(br.in, old(br).in) && looped(*d, *old(br), *br, old(dst), dst, result)
func (d *Decoder) decompress1x_main_loop_asm(br *bitReaderShifted, dst []byte) int {
	br.off = 0
	dst[0] = br.in[0]
	return 0
}

// codes says that a code in the table has all the entries that begin with it.
//
//lean:def (⟨d.actualTableLog.toNat, fun x => (d.dt.single.data.toList.map (·.entry.toNat)).getD x 0⟩ : Zstd.Huff.Table).Prefix
func codes(d Decoder) bool { return true }

// back says that c is what restoreFromAsm should make of b.
//
//lean:def Zstd.Huff.Back (b.«in».data.toList.map (·.toNat)) (⟨b.off.toNat, b.bitsRead.toNat, b.value.toNat⟩ : Zstd.Huff.Rd) (⟨c.off.toNat, c.bitsRead.toNat, c.value.toNat⟩ : Zstd.Huff.Rd)
func back(b, c bitReaderShifted) bool { return true }

// gone says that b is where its stream has no more bits.
//
//lean:def Zstd.Huff.Gone (b.«in».data.toList.map (·.toNat)) (⟨b.off.toNat, b.bitsRead.toNat, b.value.toNat⟩ : Zstd.Huff.Rd)
func gone(b bitReaderShifted) bool { return true }

// split4 says that the first i of the four readers are at the start of their streams, and that stream i is at start.
//
//lean:def br.data.size = 4 ∧ 0 ≤ i.toInt ∧ i.toInt ≤ 3 ∧ start.toInt = Zstd.Huff.from4 (src.data.toList.map (·.toNat)) i.toInt.toNat ∧ start.toInt < src.data.size ∧ ∀ j : Nat, j < i.toInt.toNat → ((br.data[j]!).«in».data.toList.map (·.toNat)) = Zstd.Huff.part (src.data.toList.map (·.toNat)) j ∧ (Zstd.Huff.part (src.data.toList.map (·.toNat)) j).getLastD 0 ≠ 0 ∧ within (br.data[j]!) (br.data[j]!).«in» ∧ started (br.data[j]!) (br.data[j]!).«in»
func split4(src []byte, br []bitReaderShifted, i, start int) bool { return true }

// prepared4 says that prepareForAsm is done for the first i of the readers.
//
//lean:def br.data.size = 4 ∧ 0 ≤ i.toInt ∧ i.toInt ≤ 4 ∧ Zstd.Huff.Split (src.data.toList.map (·.toNat)) ∧ ∀ j : Nat, j < 4 → ((br.data[j]!).«in».data.toList.map (·.toNat)) = Zstd.Huff.part (src.data.toList.map (·.toNat)) j ∧ within (br.data[j]!) (br.data[j]!).«in» ∧ (⟨(br.data[j]!).off.toNat, (br.data[j]!).bitsRead.toNat, (br.data[j]!).value.toNat⟩ : Zstd.Huff.Rd).at = Zstd.Huff.start (Zstd.Huff.part (src.data.toList.map (·.toNat)) j) ∧ (i.toInt.toNat ≤ j → 8 ≤ (br.data[j]!).off.toNat ∧ started (br.data[j]!) (br.data[j]!).«in») ∧ (j < i.toInt.toNat → full (br.data[j]!) (br.data[j]!).«in»)
func prepared4(src []byte, br []bitReaderShifted, i int) bool { return true }

// asked4 is what the assembly for four streams asks for.
//
//lean:def br.data.size = 4 ∧ 0 ≤ ev.toInt ∧ 0 ≤ limit.toInt ∧ Zstd.Huff.Asked4 (src.data.toList.map (·.toNat)) (fun i => (br.data[i]!).«in».data.toList.map (·.toNat)) (fun i => ⟨(br.data[i]!).off.toNat, (br.data[i]!).bitsRead.toNat, (br.data[i]!).value.toNat⟩) dst.data.size ev.toInt.toNat limit.toInt.toNat (Zstd.Huff.from4 (src.data.toList.map (·.toNat)))
func asked4(br []bitReaderShifted, dst []byte, ev, limit int, src []byte) bool { return true }

// looped4 is what it promises.
//
//lean:def c.data.size = 4 ∧ (∀ j : Nat, j < 4 → (c.data[j]!).«in» = (b.data[j]!).«in») ∧ ∃ n : Nat, k.toInt = 4 * n ∧ Zstd.Huff.Looped4 ⟨d.actualTableLog.toNat, fun x => (d.dt.single.data.toList.map (·.entry.toNat)).getD x 0⟩ (src.data.toList.map (·.toNat)) (fun i => ⟨(b.data[i]!).off.toNat, (b.data[i]!).bitsRead.toNat, (b.data[i]!).value.toNat⟩) (fun i => ⟨(c.data[i]!).off.toNat, (c.data[i]!).bitsRead.toNat, (c.data[i]!).value.toNat⟩) (dst.data.toList.map (·.toNat)) (dst2.data.toList.map (·.toNat)) ev.toInt.toNat limit.toInt.toNat (Zstd.Huff.from4 (src.data.toList.map (·.toNat))) n
func looped4(d Decoder, b, c []bitReaderShifted, dst, dst2 []byte, ev, limit int, src []byte, k int) bool {
	return true
}

// mid4 says that restoreFromAsm is done for the first i of the readers.
//
//lean:def br.data.size = 4 ∧ ev.toInt = Zstd.Huff.every dst.data.size ∧ 0 ≤ i.toInt ∧ 0 ≤ base.toInt ∧ decoded.toInt = 4 * base.toInt ∧ Zstd.Huff.Mid ⟨d.actualTableLog.toNat, fun x => (d.dt.single.data.toList.map (·.entry.toNat)).getD x 0⟩ (src.data.toList.map (·.toNat)) (fun i => (br.data[i]!).«in».data.toList.map (·.toNat)) (fun i => ⟨(br.data[i]!).off.toNat, (br.data[i]!).bitsRead.toNat, (br.data[i]!).value.toNat⟩) (dst.data.toList.map (·.toNat)) base.toInt.toNat i.toInt.toNat
func mid4(d Decoder, src []byte, br []bitReaderShifted, dst []byte, ev, base, decoded, i int) bool {
	return true
}

// outer4 says that the first i of the streams are decoded, and that the others are where the assembly stopped.
//
//lean:def br.data.size = 4 ∧ ev.toInt = Zstd.Huff.every dst.data.size ∧ 0 ≤ i.toInt ∧ i.toInt ≤ 4 ∧ 0 ≤ base.toInt ∧ remain.toInt = ev.toInt - base.toInt ∧ decoded.toInt = (min (Zstd.Huff.every dst.data.size * i.toInt.toNat) dst.data.size + base.toInt.toNat * (4 - i.toInt.toNat) : Nat) ∧ Zstd.Huff.Outer ⟨d.actualTableLog.toNat, fun x => (d.dt.single.data.toList.map (·.entry.toNat)).getD x 0⟩ (src.data.toList.map (·.toNat)) (fun i => (br.data[i]!).«in».data.toList.map (·.toNat)) (fun i => ⟨(br.data[i]!).off.toNat, (br.data[i]!).bitsRead.toNat, (br.data[i]!).value.toNat⟩) (dst.data.toList.map (·.toNat)) base.toInt.toNat i.toInt.toNat
func outer4(d Decoder, src []byte, br []bitReaderShifted, dst []byte, ev, base, remain, decoded, i int) bool {
	return true
}

// inner4 says that stream i is decoded up to offset.
//
//lean:def br.data.size = 4 ∧ ev.toInt = Zstd.Huff.every dst.data.size ∧ 0 ≤ i.toInt ∧ i.toInt < 4 ∧ 0 ≤ base.toInt ∧ ∃ m : Nat, offset.toInt + base.toInt = (Zstd.Huff.every dst.data.size * i.toInt.toNat + m : Nat) ∧ Zstd.Huff.Inner ⟨d.actualTableLog.toNat, fun x => (d.dt.single.data.toList.map (·.entry.toNat)).getD x 0⟩ (src.data.toList.map (·.toNat)) (fun i => (br.data[i]!).«in».data.toList.map (·.toNat)) (fun i => ⟨(br.data[i]!).off.toNat, (br.data[i]!).bitsRead.toNat, (br.data[i]!).value.toNat⟩) (dst.data.toList.map (·.toNat)) base.toInt.toNat i.toInt.toNat m left.toNat
func inner4(d Decoder, src []byte, br []bitReaderShifted, dst []byte, ev, base, i, offset int, left uint) bool {
	return true
}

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

// decompress4x_4b_main_loop_asm stands for the call of the assembly. Bridge/Trusted.lean proves the contract.
//
//lean:trusted
//lean:requires d != nil && valid(*d) && d.actualTableLog <= 4 && asked4(br, dst, every, limit, src) && 1 <= limit && len(dst) < 1<<45 && len(src) < 1<<45
//lean:ensures looped4(*d, old(br), br, old(dst), dst, every, limit, src, result)
func (d *Decoder) decompress4x_4b_main_loop_asm(br []bitReaderShifted, dst []byte, every, limit int, src []byte) int {
	br[0].off = 0
	dst[0] = src[0]
	return 0
}

// decompress4x_8b_main_loop_asm stands for the call of the assembly. Bridge/Trusted.lean proves the contract.
//
//lean:trusted
//lean:requires d != nil && valid(*d) && d.actualTableLog <= 8 && asked4(br, dst, every, limit, src) && 1 <= limit && len(dst) < 1<<45 && len(src) < 1<<45
//lean:ensures looped4(*d, old(br), br, old(dst), dst, every, limit, src, result)
func (d *Decoder) decompress4x_8b_main_loop_asm(br []bitReaderShifted, dst []byte, every, limit int, src []byte) int {
	br[0].off = 0
	dst[0] = src[0]
	return 0
}

// decompress4x_main_loop_asm stands for the call of the assembly. Bridge/Trusted.lean proves the contract.
//
//lean:trusted
//lean:requires d != nil && valid(*d) && d.actualTableLog <= 11 && asked4(br, dst, every, limit, src) && 1 <= limit && len(dst) < 1<<45 && len(src) < 1<<45
//lean:ensures looped4(*d, old(br), br, old(dst), dst, every, limit, src, result)
func (d *Decoder) decompress4x_main_loop_asm(br []bitReaderShifted, dst []byte, every, limit int, src []byte) int {
	br[0].off = 0
	dst[0] = src[0]
	return 0
}

// fseWeights stands for the call of fse.Decompress, which puts the weights into s.huffWeight, or returns more of them than it holds. huffgo/weights.lean proves the contract.
//
//lean:trusted
//lean:requires s != nil && len(s.huffWeight) == 256 && len(in) <= 127 && low6(in)
//lean:ensures s != nil && len(s.huffWeight) == 256 && result0 >= 0
//lean:ensures result1 == nil && result0 <= 255 ==> weighs(in, s.huffWeight, result0)
//lean:ensures result1 != nil || result0 > 255 ==> weightless(in)
func (s *Scratch) fseWeights(in []byte) (int, error) { s.huffWeight[0] = 0; return 0, nil }

// low6 says that the 4 bits that in begins with, which are the log minus 5, are at most 1.
//
//lean:def Zstd.Huff.stream (in_.data.toList.map (·.toNat)) % 16 ≤ 1
func low6(in_ []byte) bool { return true }

// weighs says that in is a table and a stream for the first n weights of w, and for no others: RFC 8878, 4.2.1.2.
//
//lean:def Zstd.Input.Sole in_.data.size (in_.data.toList.map (·.toNat)) ((w.data.toList.map (·.toNat)).take n.toInt.toNat)
func weighs(in_ []byte, w [256]byte, n int) bool { return true }

// weightless says that it is not, for any weights.
//
//lean:def ∀ ws used, ¬ Zstd.Input.Weights in_.data.size (in_.data.toList.map (·.toNat)) ws used
func weightless(in_ []byte) bool { return true }

// tallied says that hist and seen have the weights w but the last ones, r.
//
//lean:def ∃ p, w.data.toList.map (·.toNat) = p ++ r.data.toList.map (·.toNat) ∧ Zstd.Huff.Tallied p (fun j x => ((hist.data[j]!).data[x]!).toNat) seen.toNat ∧ hist.data.size = 4 ∧ ∀ j, j < 4 → (hist.data[j]!).data.size = 16
func tallied(w []byte, hist [4][16]uint32, seen uint8, r []byte) bool { return true }

// tallies says that they have the first n of r too.
//
//lean:def ∃ p, w.data.toList.map (·.toNat) = p ++ r.data.toList.map (·.toNat) ∧ Zstd.Huff.Tallied (p ++ (r.data.toList.map (·.toNat)).take n.toInt.toNat) (fun j x => ((hist.data[j]!).data[x]!).toNat) seen.toNat ∧ hist.data.size = 4 ∧ ∀ j, j < 4 → (hist.data[j]!).data.size = 16
func tallies(w []byte, hist [4][16]uint32, seen uint8, r []byte, n int) bool { return true }

// added says that the first n numbers of r are the sums of hist.
//
//lean:def r.data.size = 16 ∧ ∀ x, x < n.toInt.toNat → (r.data[x]!).toNat = ((hist.data[0]!).data[x]!).toNat + ((hist.data[1]!).data[x]!).toNat + ((hist.data[2]!).data[x]!).toNat + ((hist.data[3]!).data[x]!).toNat
func added(hist [4][16]uint32, r [16]uint32, n int) bool { return true }

// totalled says that t is how many entries the weights below n fill.
//
//lean:def t.toNat = Zstd.Huff.acc (fun x => (r.data[x]!).toNat) (n.toInt.toNat - 1)
func totalled(r [16]uint32, n int, t uint32) bool { return true }

// counted says that r has how often each weight comes, that t is how many entries they fill, that no weight is above seen, and that no bit of seen is above those of the weights.
//
//lean:def r.data.size = 16 ∧ (∀ x, x < 16 → (r.data[x]!).toNat = Zstd.Huff.cnt ((w.data.toList.map (·.toNat)).map (· % 16)) x) ∧ t.toNat = Zstd.Huff.acc (fun x => (r.data[x]!).toNat) 15 ∧ (∀ v ∈ w.data.toList.map (·.toNat), v ≤ seen.toNat) ∧ ((∀ v ∈ w.data.toList.map (·.toNat), v < 16) → seen.toNat < 16)
func counted(w []byte, r [16]uint32, t uint32, seen uint8) bool { return true }

// repeats says that the first n entries are d.
//
//lean:def ∀ k : Nat, k < n.toInt.toNat → single.data[k]! = d
func repeats(single []dEntrySingle, d dEntrySingle, n int) bool { return true }

// all says that all entries are d.
//
//lean:def ∀ k : Nat, k < single.data.size → single.data[k]! = d
func all(single []dEntrySingle, d dEntrySingle) bool { return true }

// fours says that the number of entries is a multiple of 4, or less than 4.
//
//lean:def single.data.size % 4 = 0 ∨ single.data.size < 4
func fours(single []dEntrySingle) bool { return true }

// ranked says that r has the first entry of each weight below n, and how often each other one comes. The entries before next are for the weights below n.
//
//lean:def Zstd.Huff.Ranked s.actualTableLog.toNat ((s.huffWeight.data.toList.map (·.toNat)).take s.symbolLen.toNat) (r.data.toList.map (·.toNat)) n.toNat next.toNat
func ranked(s Scratch, r [16]uint32, n uint8, next uint32) bool { return true }

// laid says that the entries of the first n symbols are in the table, and that r has the next one of each weight.
//
//lean:def Zstd.Huff.Laid s.actualTableLog.toNat ((s.huffWeight.data.toList.map (·.toNat)).take s.symbolLen.toNat) (r.data.toList.map (·.toNat)) (s.dt.single.data.toList.map (·.entry.toNat)) n.toInt.toNat
func laid(s Scratch, r [16]uint32, n int) bool { return true }

// made says that the table is one that a Decoder can use, for Decompress4X too, and the one that the format makes from the weights in s.
//
//lean:def valid ⟨s.dt, s.actualTableLog⟩ ∧ codes ⟨s.dt, s.actualTableLog⟩ ∧ Zstd.Huff.Whole s.actualTableLog.toNat ((s.huffWeight.data.toList.map (·.toNat)).take s.symbolLen.toNat) ∧ Zstd.Huff.Entries s.actualTableLog.toNat ((s.huffWeight.data.toList.map (·.toNat)).take s.symbolLen.toNat) (fun x => (s.dt.single.data.toList.map (·.entry.toNat)).getD x 0)
func made(s Scratch) bool { return true }

// halves says that the first n weights are those that src has, two in a byte.
//
//lean:def ∀ k : Nat, k < n.toNat → (w.data[k]!).toNat = (Zstd.Huff.halves (src.data.toList.map (·.toNat))).getD k 0
func halves(w [256]byte, src []byte, n uint8) bool { return true }

// taken says that the weights in s are those that src begins with, with the last one, and that remain is what comes behind them.
//
//lean:def Zstd.Huff.Taken (src.data.toList.map (·.toNat)) ((s.huffWeight.data.toList.map (·.toNat)).take s.symbolLen.toNat) (remain.data.toList.map (·.toNat))
func taken(src []byte, s Scratch, remain []byte) bool { return true }

// unfit says that src doesn't begin with the weights of a table.
//
//lean:def Zstd.Huff.Bad (src.data.toList.map (·.toNat))
func unfit(src []byte) bool { return true }

// after is b[n:].
//
//lean:requires 0 <= n && n <= len(b)
//lean:ensures len(result) == len(b)-n && behind(b, n, result)
func after(b []byte, n int) []byte { return slices.Clone(b[n:]) }

// behind says that r is b[n:].
//
//lean:def r.data.toList = b.data.toList.drop n.toInt.toNat
func behind(b []byte, n int, r []byte) bool { return true }

// before is b[:n].
//
//lean:requires 0 <= n && n <= len(b)
//lean:ensures len(result) == n && front(b, n, result)
func before(b []byte, n int) []byte { return slices.Clone(b[:n]) }

// front says that r is b[:n].
//
//lean:def r.data.toList = b.data.toList.take n.toInt.toNat
func front(b []byte, n int, r []byte) bool { return true }

// weights is w[:n].
//
//lean:requires len(w) == 256 && n <= 256
//lean:ensures len(result) == int(n) && firsts(w, n, result)
func weights(w [256]byte, n uint16) []byte { return slices.Clone(w[:n]) }

// firsts says that r is the first n bytes of w.
//
//lean:def r.data.toList = w.data.toList.take n.toNat
func firsts(w [256]byte, n uint16, r []byte) bool { return true }
