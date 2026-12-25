// Package huffgo is huff0's Decompress1X, with the contracts of the assembly that it calls.
//
//lean:import Bridge.HuffSpec
//lean:import Bridge.HuffLoop
package huffgo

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

// decompress1x_4b_main_loop_asm stands for the call of the assembly.
//
//lean:trusted huffgo.loop_amd64 and huffgo.loop_arm64 prove it of the assembly
//lean:requires d != nil && br != nil && valid(*d) && d.actualTableLog <= 4 && full(*br, br.in)
//lean:ensures br != nil && eq(br.in, old(br).in) && looped(*d, *old(br), *br, old(dst), dst, result)
func (d *Decoder) decompress1x_4b_main_loop_asm(br *bitReaderShifted, dst []byte) int {
	br.off = 0
	dst[0] = br.in[0]
	return 0
}

// decompress1x_8b_main_loop_asm stands for the call of the assembly.
//
//lean:trusted huffgo.loop_amd64 and huffgo.loop_arm64 prove it of the assembly
//lean:requires d != nil && br != nil && valid(*d) && d.actualTableLog <= 8 && full(*br, br.in)
//lean:ensures br != nil && eq(br.in, old(br).in) && looped(*d, *old(br), *br, old(dst), dst, result)
func (d *Decoder) decompress1x_8b_main_loop_asm(br *bitReaderShifted, dst []byte) int {
	br.off = 0
	dst[0] = br.in[0]
	return 0
}

// decompress1x_main_loop_asm stands for the call of the assembly.
//
//lean:trusted huffgo.loop_amd64 and huffgo.loop_arm64 prove it of the assembly
//lean:requires d != nil && br != nil && valid(*d) && d.actualTableLog <= 11 && full(*br, br.in)
//lean:ensures br != nil && eq(br.in, old(br).in) && looped(*d, *old(br), *br, old(dst), dst, result)
func (d *Decoder) decompress1x_main_loop_asm(br *bitReaderShifted, dst []byte) int {
	br.off = 0
	dst[0] = br.in[0]
	return 0
}
