// Package fsego is fse's Decompress, which decodes the weights of a Huffman table for huff0.
//
//lean:import zstdgo.lemmasn
//lean:import Bridge.SpreadFacts
//lean:import Bridge.HuffLoop
//lean:import Bridge.WeightRead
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

// head is norm[:n].
//
//lean:requires len(norm) == 256 && n <= 256
//lean:ensures len(result) == int(n) && begins(norm, result)
func head(norm [maxSymbolValue + 1]int16, n uint16) []int16 { return slices.Clone(norm[:n]) }

// begins says that h is the first probabilities of norm.
//
//lean:def h.data.toList = norm.data.toList.take h.data.size
func begins(norm [maxSymbolValue + 1]int16, h []int16) bool { return true }

// log2 is n == log2(v).
//
//lean:def n.toNat = Nat.log2 v.toNat
func log2(v, n uint32) bool { return true }

// steps says that r is the step of the spread.
//
//lean:def r.toNat = Zstd.Fse.step t.toNat
func steps(t, r uint32) bool { return true }

// valid says that readNCount accepts these probabilities: Zstd.Fse.Valid in the assembly proofs.
//
//lean:def d.norm.data.size = 256 ∧ d.symbolLen.toNat ≤ 256 ∧ Zstd.Fse.Valid d.actualTableLog.toNat ((d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat)
func valid(d Scratch) bool { return true }

// kept says that e has the probabilities of d.
//
//lean:def e.symbolLen = d.symbolLen ∧ e.actualTableLog = d.actualTableLog ∧ e.norm = d.norm ∧ e.DecompressLimit = d.DecompressLimit ∧ e.Out = d.Out
func kept(d, e Scratch) bool { return true }

// lows says that the symbols below 1 among the first i have their cells, and that high is the last cell that is free.
//
//lean:def Zstd.Fse.Lows d.actualTableLog.toNat ((d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat) i.toInt.toNat (d.decTable.data.toList.map (·.symbol.toNat)) high.toNat
func lows(d Scratch, i int, high uint32) bool { return true }

// counts says that next has how many cells each of the first i symbols gets.
//
//lean:def next.data.size = 256 ∧ ∀ k, k < i.toInt.toNat → (next.data[k]!).toNat = Zstd.Fse.cells (((d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat).getD k 0)
func counts(d Scratch, next []uint16, i int) bool { return true }

// small says that none of the first i symbols has half of the cells, unless zeroBits is set.
//
//lean:def d.zeroBits = false → ∀ k, k < i.toInt.toNat → 2 * ((d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat).getD k 0 < 2 ^ d.actualTableLog.toNat
func small(d Scratch, i int) bool { return true }

// going says that all symbols before i are in the table, and r times i, and that position is the next place, which is free unless all are there.
//
//lean:def Zstd.Fse.Goes d.actualTableLog.toNat ((d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat) (Zstd.Fse.upto ((d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat) i.toInt.toNat r.toInt.toNat) (d.decTable.data.toList.map (·.symbol.toNat)) high.toNat position.toNat ∧ Zstd.Fse.Free ((d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat) (Zstd.Fse.upto ((d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat) i.toInt.toNat r.toInt.toNat) position.toNat
func going(d Scratch, i, r int, high, position uint32) bool { return true }

// gone says that i is there once more, and that position may be a place that is taken.
//
//lean:def Zstd.Fse.Goes d.actualTableLog.toNat ((d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat) (Zstd.Fse.upto ((d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat) i.toInt.toNat r.toInt.toNat + 1) (d.decTable.data.toList.map (·.symbol.toNat)) high.toNat position.toNat
func gone(d Scratch, i, r int, high, position uint32) bool { return true }

// rest is how many places are left until the first one comes again.
//
//lean:def ((Zstd.Fse.rest (2 ^ d.actualTableLog.toNat) position.toNat : Nat) : Int)
func rest(d Scratch, position uint32) int { return 0 }

// built says that the first u cells are those of RFC 8878, 4.1.1, that the others have their symbols, and that next has the number of the next cell of each symbol.
//
//lean:def d.decTable.data.size = 2 ^ d.actualTableLog.toNat ∧ next.data.size = 256 ∧ (∀ k, k < d.symbolLen.toNat → (next.data[k]!).toNat = Zstd.Fse.num d.actualTableLog.toNat ((d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat) u.toInt.toNat k) ∧ (∀ k, k < 2 ^ d.actualTableLog.toNat → ((d.decTable.data[k]!).symbol).toNat = Zstd.Fse.symbol (2 ^ d.actualTableLog.toNat) ((d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat) k) ∧ ∀ k, k < u.toInt.toNat → (⟨(d.decTable.data[k]!).symbol.toNat, (d.decTable.data[k]!).nbBits.toNat, (d.decTable.data[k]!).newState.toNat⟩ : Zstd.Fse.Cell) = Zstd.Fse.cell d.actualTableLog.toNat ((d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat) k
func built(d Scratch, next []uint16, u int) bool { return true }

// table says that the table is the one of RFC 8878, 4.1.1, for the probabilities in d, and that each state needs a bit unless zeroBits is set.
//
//lean:def d.decTable.data.size = 2 ^ d.actualTableLog.toNat ∧ (∀ k, k < 2 ^ d.actualTableLog.toNat → (⟨(d.decTable.data[k]!).symbol.toNat, (d.decTable.data[k]!).nbBits.toNat, (d.decTable.data[k]!).newState.toNat⟩ : Zstd.Fse.Cell) = Zstd.Fse.cell d.actualTableLog.toNat ((d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat) k) ∧ (d.zeroBits = false → ∀ k, k < 2 ^ d.actualTableLog.toNat → 0 < (Zstd.Fse.cell d.actualTableLog.toNat ((d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat) k).bits)
func table(d Scratch) bool { return true }

// sole says that one symbol has all cells.
//
//lean:def ∃ i, i < ((d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat).length ∧ Zstd.Fse.cells (((d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat).getD i 0) = 2 ^ d.actualTableLog.toNat
func sole(d Scratch) bool { return true }

// smalls says that no symbol has half of the cells, unless zeroBits is set.
//
//lean:def d.zeroBits = false → ∀ k, 2 * ((d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat).getD k 0 < 2 ^ d.actualTableLog.toNat
func smalls(d Scratch) bool { return true }

// reads says that b is somewhere in its stream.
//
//lean:def (⟨b.value.toNat, b.off.toNat, b.bitsRead.toNat⟩ : Zstd.Dec.Bits).Ok (b.«in».data.toList.map (·.toNat))
func reads(b bitReader) bool { return true }

// begins says that b is at the start of the stream in.
//
//lean:def b.«in» = in_ ∧ (⟨b.value.toNat, b.off.toNat, b.bitsRead.toNat⟩ : Zstd.Dec.Bits).Ok (in_.data.toList.map (·.toNat)) ∧ b.bitsRead.toNat ≤ 64 ∧ (b.off.toNat = 0 ∨ b.bitsRead.toNat ≤ 8) ∧ (⟨b.value.toNat, b.off.toNat, b.bitsRead.toNat⟩ : Zstd.Dec.Bits).at = Zstd.Huff.start (in_.data.toList.map (·.toNat)) ∧ (in_.data.toList.map (·.toNat)).getLastD 0 ≠ 0
func starts(b bitReader, in_ []byte) bool { return true }

// empty says that in has no start: it is empty, or its last byte is 0.
//
//lean:def (in_.data.toList.map (·.toNat)).getLastD 0 = 0
func empty(in_ []byte) bool { return true }

// first64 says that c is b with the first 8 bytes in value.
//
//lean:def c.«in» = b.«in» ∧ (⟨c.value.toNat, c.off.toNat, c.bitsRead.toNat⟩ : Zstd.Dec.Bits).Ok (b.«in».data.toList.map (·.toNat)) ∧ c.off.toNat + 8 = b.off.toNat ∧ c.bitsRead = 0
func first64(b, c bitReader) bool { return true }

// filled says that c is b at the same bit, with at least 32 bits in value or the rest of the stream.
//
//lean:def c.«in» = b.«in» ∧ (⟨c.value.toNat, c.off.toNat, c.bitsRead.toNat⟩ : Zstd.Dec.Bits).Ok (b.«in».data.toList.map (·.toNat)) ∧ 8 * c.off.toNat + b.bitsRead.toNat = 8 * b.off.toNat + c.bitsRead.toNat ∧ (c.off.toNat = 0 ∨ c.bitsRead.toNat ≤ 32) ∧ b.off.toNat ≤ c.off.toNat + 4 ∧ (c.off.toNat = b.off.toNat ∧ b.bitsRead.toNat < 32 ∨ c.off.toNat = 0 ∨ c.off.toNat + 4 = b.off.toNat)
func filled(b, c bitReader) bool { return true }

// filling says that c is b with some of the last bytes of the stream in value.
//
//lean:def c.«in» = b.«in» ∧ c.value.toNat = Zstd.Huff.stream (b.«in».data.toList.map (·.toNat)) / 2 ^ (8 * c.off.toNat) % 2 ^ 64 ∧ c.off.toNat ≤ b.off.toNat ∧ b.off.toNat ≤ 4 ∧ b.off.toNat ≤ b.«in».data.size ∧ 32 ≤ b.bitsRead.toNat ∧ (b.bitsRead.toNat ≤ 64 ∨ b.off.toNat = 0) ∧ c.bitsRead.toNat + 8 * b.off.toNat = b.bitsRead.toNat + 8 * c.off.toNat
func filling(b, c bitReader) bool { return true }

// can says that b has n bits in value, or all that are left.
//
//lean:def b.bitsRead.toNat + n.toNat ≤ 64 ∨ b.off.toNat = 0
func can(b bitReader, n uint8) bool { return true }

// got says that r is the next n bits, with 0 for those behind the end of the stream, and that c is b behind them. At the end of the stream, it stays there.
//
//lean:def c = { b with bitsRead := c.bitsRead } ∧ r.toNat = Zstd.Input.value n.toNat (Zstd.Input.below (Zstd.Huff.stream (b.«in».data.toList.map (·.toNat))) (⟨b.value.toNat, b.off.toNat, b.bitsRead.toNat⟩ : Zstd.Dec.Bits).at) ∧ (b.bitsRead.toNat < 64 → c.bitsRead.toNat = b.bitsRead.toNat + n.toNat) ∧ (64 ≤ b.bitsRead.toNat → c.bitsRead = b.bitsRead)
func got(b, c bitReader, n uint8, r uint16) bool { return true }

// stepped says that r is the symbol of the state d, and that e is the next one, which takes its bits from b.
//
//lean:def r = (dt.data[d.state.toNat]!).symbol ∧ ∃ x, got b c (dt.data[d.state.toNat]!).nbBits x ∧ e.state = (dt.data[d.state.toNat]!).newState + x
func stepped(d, e decoder, b, c bitReader, dt []decSymbol, r uint8) bool { return true }

// same says that e is d but for its output.
//
//lean:def e = { d with Out := e.Out }
func same(d, e Scratch) bool { return true }

// turned says that out are the first weights that the stream in has, and that s1, s2 and b are where the next ones come from.
//
//lean:def b.«in» = in_ ∧ Zstd.Input.At d.actualTableLog.toNat ((d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat) (in_.data.toList.map (·.toNat)) (out.data.toList.map (·.toNat)) s1.state.toNat s2.state.toNat (⟨b.value.toNat, b.off.toNat, b.bitsRead.toNat⟩ : Zstd.Dec.Bits)
func turned(d Scratch, in_, out []byte, s1, s2 decoder, b bitReader) bool { return true }

// turning says the same of the first off bytes of tmp.
//
//lean:def b.«in» = in_ ∧ Zstd.Input.At d.actualTableLog.toNat ((d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat) (in_.data.toList.map (·.toNat)) ((tmp.data.toList.map (·.toNat)).take off.toNat) s1.state.toNat s2.state.toNat (⟨b.value.toNat, b.off.toNat, b.bitsRead.toNat⟩ : Zstd.Dec.Bits) ∧ off.toNat % 4 = 0
func turning(d Scratch, in_, tmp []byte, off uint8, s1, s2 decoder, b bitReader) bool { return true }

// decoded says that the stream in has the weights out: RFC 8878, 4.2.1.2.
//
//lean:def Zstd.Input.Decoded d.actualTableLog.toNat ((d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat) (in_.data.toList.map (·.toNat)) (out.data.toList.map (·.toNat))
func decoded(d Scratch, in_, out []byte) bool { return true }

// nothing says that the stream in has no weights, or more than 255.
//
//lean:def ∀ ws, ws.length ≤ 255 → ¬ Zstd.Input.Decoded d.actualTableLog.toNat ((d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat) (in_.data.toList.map (·.toNat)) ws
func nothing(d Scratch, in_ []byte) bool { return true }

// within says that off is a place in the stream.
//
//lean:def b.off.toNat ≤ b.«in».data.size
func within(b bitReader) bool { return true }

// unchanged says that e is d.
//
//lean:def e = d
func unchanged(d, e Scratch) bool { return true }

// low6 says that the 4 bits at off, which are the log minus 5, are at most 1, as ReadTable makes sure.
//
//lean:def Zstd.Huff.stream (buf.data.toList.map (·.toNat)) / 2 ^ (8 * off.toInt.toNat) % 16 ≤ 1
func low6(buf []byte, off int) bool { return true }

// moved, width, word, window and run are those of zstd's readNCount.
//
//lean:def zstdgo.moved from_ to_ n
func moved(from_, to_ int, n uint) bool { return true }

//lean:def zstdgo.width threshold nbBits
func width(threshold int32, nbBits uint) bool { return true }

//lean:def zstdgo.word buf off x
func word(buf []byte, off int, x uint32) bool { return true }

//lean:def zstdgo.window buf off count bits
func window(buf []byte, off int, count uint, bits uint32) bool { return true }

//lean:def zstdgo.run charnum n count bits buf off
func run(charnum, n uint16, count uint, bits uint32, buf []byte, off int) bool { return true }

// few says that no table with 2 to 256 codes and at most 64 states is there, with a byte behind it.
//
//lean:def Zstd.Input.Few ((buf.data.toList.map (·.toNat)).drop off0.toInt.toNat) 6 256
func few(buf []byte, off0 int) bool { return true }

// held says that s has what the input says up to here, as in zstd's readNCount, or that there are more than 256 codes already.
//
//lean:def (charnum.toNat ≤ 256 → zstdgo.filled s.norm charnum total ∧ zstdgo.follows buf off0 (zstdgo.numbers s.norm s.symbolLen s.actualTableLog) charnum n total remaining previous0 off count) ∧ (256 < charnum.toNat → few buf off0)
func held(buf []byte, off0 int, s Scratch, charnum, n uint16, total, remaining int32, previous0 bool, off int, count uint) bool {
	return true
}

// read says that the bytes from off0 to off are the table with the probabilities of s, and that there is no other. That is sure if a byte follows it.
//
//lean:def zstdgo.read buf off0 (zstdgo.numbers s.norm s.symbolLen s.actualTableLog) off
func read(buf []byte, off0 int, s Scratch, off int) bool { return true }

// spins says how far n can be in the loop over 16 ones: 24 for each 2 bytes, and for the last bytes, which are in bits already.
//
//lean:def n.toNat ≤ charnum.toNat + 12 * off.toInt.toNat + (if off.toInt + 5 < buf.data.size then 0 else if bits.toNat = 0 then 48 else if bits.toNat < 65536 then 24 else 0)
func spins(charnum, n uint16, buf []byte, off int, bits uint32) bool { return true }

// apart says that the fields of d that readNCount does not use are those of e.
//
//lean:def e.Out = d.Out ∧ e.DecompressLimit = d.DecompressLimit
func apart(d, e Scratch) bool { return true }

// unread is b.unread().
//
//lean:requires 0 <= b.off && b.off <= len(b.b)
//lean:ensures behind(b, result)
func unread(b byteReader) []byte { return slices.Clone(b.b[b.off:]) }

// behind says that r is what comes from b.off on.
//
//lean:def r.data.toList = b.b.data.toList.drop b.off.toInt.toNat
func behind(b byteReader, r []byte) bool { return true }

// weighs says that in is a table and a stream for the weights out, and for no others: RFC 8878, 4.2.1.2.
//
//lean:def Zstd.Input.Sole in_.data.size (in_.data.toList.map (·.toNat)) (out.data.toList.map (·.toNat))
func weighs(in_, out []byte) bool { return true }

// weightless says that it is not, for any weights.
//
//lean:def ∀ ws used, ¬ Zstd.Input.Weights in_.data.size (in_.data.toList.map (·.toNat)) ws used
func weightless(in_ []byte) bool { return true }
