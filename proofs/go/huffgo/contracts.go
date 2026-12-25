// Package huffgo is huff0's Decompress1X, with the contracts of the assembly that it calls.
//
//lean:import Bridge.HuffSpec
//lean:import Bridge.HuffLoop
//lean:import Bridge.HuffLoop4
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

// decompress4x_4b_main_loop_asm stands for the call of the assembly.
//
//lean:trusted huffgo.loop4_amd64 and huffgo.loop4_arm64 prove it of the assembly
//lean:requires d != nil && valid(*d) && d.actualTableLog <= 4 && asked4(br, dst, every, limit, src)
//lean:ensures looped4(*d, old(br), br, old(dst), dst, every, limit, src, result)
func (d *Decoder) decompress4x_4b_main_loop_asm(br []bitReaderShifted, dst []byte, every, limit int, src []byte) int {
	br[0].off = 0
	dst[0] = src[0]
	return 0
}

// decompress4x_8b_main_loop_asm stands for the call of the assembly.
//
//lean:trusted huffgo.loop4_amd64 and huffgo.loop4_arm64 prove it of the assembly
//lean:requires d != nil && valid(*d) && d.actualTableLog <= 8 && asked4(br, dst, every, limit, src)
//lean:ensures looped4(*d, old(br), br, old(dst), dst, every, limit, src, result)
func (d *Decoder) decompress4x_8b_main_loop_asm(br []bitReaderShifted, dst []byte, every, limit int, src []byte) int {
	br[0].off = 0
	dst[0] = src[0]
	return 0
}

// decompress4x_main_loop_asm stands for the call of the assembly.
//
//lean:trusted huffgo.loop4_amd64 and huffgo.loop4_arm64 prove it of the assembly
//lean:requires d != nil && valid(*d) && d.actualTableLog <= 11 && asked4(br, dst, every, limit, src)
//lean:ensures looped4(*d, old(br), br, old(dst), dst, every, limit, src, result)
func (d *Decoder) decompress4x_main_loop_asm(br []bitReaderShifted, dst []byte, every, limit int, src []byte) int {
	br[0].off = 0
	dst[0] = src[0]
	return 0
}
