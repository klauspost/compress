// Package fencgo is fse's Compress, which writes the weights of a Huffman table.
//
//lean:import Bridge.WrittenSpec
//lean:import Bridge.WrittenState
//lean:import Bridge.WrittenCount
//lean:import Bridge.WrittenShare
package fencgo

import "slices"

// room is new memory: its contract says nothing of what is in it.
//
//lean:requires 0 <= n && n < 1<<40
//lean:ensures len(result) == n
func room(n int) []byte { return make([]byte, n) }

// head is norm[:n].
//
//lean:requires len(norm) == 256 && n <= 256
//lean:ensures len(result) == int(n) && begins(norm, result)
func head(norm [256]int16, n uint16) []int16 { return slices.Clone(norm[:n]) }

// headCount is count[:n].
//
//lean:requires len(count) == 256 && n <= 256
//lean:ensures len(result) == int(n) && tells(count, result)
func headCount(count [256]uint32, n uint16) []uint32 { return slices.Clone(count[:n]) }

// clean says that no bits wait in b but those that nBits counts.
//
//lean:def b.nBits.toNat ≤ 64 ∧ b.bitContainer.toNat < 2 ^ b.nBits.toNat
func clean(b bitWriter) bool { return true }

// added says that c is b with n more bits, those of v.
//
//lean:def (⟨b.bitContainer.toNat, b.nBits.toNat, b.out.data.toList.map (·.toNat)⟩ : Zstd.Written.Bits).Added ⟨c.bitContainer.toNat, c.nBits.toNat, c.out.data.toList.map (·.toNat)⟩ v.toNat n.toNat
func added(b, c bitWriter, v uint16, n uint8) bool { return true }

// moved says that c is b with some of the bits that waited written.
//
//lean:def (⟨b.bitContainer.toNat, b.nBits.toNat, b.out.data.toList.map (·.toNat)⟩ : Zstd.Written.Bits).Moved ⟨c.bitContainer.toNat, c.nBits.toNat, c.out.data.toList.map (·.toNat)⟩
func moved(b, c bitWriter) bool { return true }

// all says that out has all bits of b, and those that waited are in as few bytes as they need.
//
//lean:def out.data.toList.map (·.toNat) = b.out.data.toList.map (·.toNat) ++ Zstd.Written.bytes b.bitContainer.toNat ((b.nBits.toNat + 7) / 8)
func all(b bitWriter, out []byte) bool { return true }

// closed says that out has all bits of b, and a one bit behind them.
//
//lean:def out.data.toList.map (·.toNat) = b.out.data.toList.map (·.toNat) ++ Zstd.Written.bytes (Zstd.Written.put b.bitContainer.toNat b.nBits.toNat 1 1) ((b.nBits.toNat + 8) / 8)
func closed(b bitWriter, out []byte) bool { return true }

// aligning says that out has the first i of these bytes.
//
//lean:def out.data.toList.map (·.toNat) = b.out.data.toList.map (·.toNat) ++ Zstd.Written.bytes b.bitContainer.toNat i.toNat
func aligning(b bitWriter, out []byte, i uint8) bool { return true }

// eq says that a and b have the same bytes.
//
//lean:def a = b
func eq(a, b []byte) bool { return true }

// lands says that a state can start with this symbol.
//
//lean:def let o := (t.deltaNbBits.toNat + 32768) / 65536; let lu := (((65536 * o - t.deltaNbBits.toNat) / 2 ^ o : Nat) : Int) + t.deltaFindState.toInt; t.deltaNbBits.toNat ≤ 65536 * o ∧ o ≤ 9 ∧ 0 ≤ lu ∧ lu.toNat < table.data.size ∧ table.data.size ≤ 512
func lands(table []uint16, t symbolTransform) bool { return true }

// landed says that this is the state then.
//
//lean:def let o := (t.deltaNbBits.toNat + 32768) / 65536; let lu := (((65536 * o - t.deltaNbBits.toNat) / 2 ^ o : Nat) : Int) + t.deltaFindState.toInt; state.toNat = (table.data.toList.map (·.toNat)).getD lu.toNat 0
func landed(table []uint16, t symbolTransform, state uint16) bool { return true }

// goes says that the state can write this symbol.
//
//lean:def let T : Zstd.Enc.Table := ⟨fun _ => t.deltaNbBits.toNat, fun _ => t.deltaFindState.toInt, fun _ => 0, fun i => (table.data.toList.map (·.toNat)).getD i 0⟩; T.out state.toNat 0 ≤ 9 ∧ 0 ≤ T.place state.toNat 0 ∧ (T.place state.toNat 0).toNat < table.data.size ∧ table.data.size ≤ 512
func goes(table []uint16, t symbolTransform, state uint16) bool { return true }

// gone says that it is written, and which state is next.
//
//lean:def let T : Zstd.Enc.Table := ⟨fun _ => t.deltaNbBits.toNat, fun _ => t.deltaFindState.toInt, fun _ => 0, fun i => (table.data.toList.map (·.toNat)).getD i 0⟩; next.toNat = T.step state.toNat 0 ∧ (⟨b.bitContainer.toNat, b.nBits.toNat, b.out.data.toList.map (·.toNat)⟩ : Zstd.Written.Bits).Added ⟨c.bitContainer.toNat, c.nBits.toNat, c.out.data.toList.map (·.toNat)⟩ state.toNat (T.out state.toNat 0)
func gone(table []uint16, t symbolTransform, state, next uint16, b, c bitWriter) bool { return true }

// flushed says that c is b with n more bits, those of v, and some of the bits that waited written.
//
//lean:def ∃ w, (⟨b.bitContainer.toNat, b.nBits.toNat, b.out.data.toList.map (·.toNat)⟩ : Zstd.Written.Bits).Then v.toNat n.toNat w ∧ w = ⟨c.bitContainer.toNat, c.nBits.toNat, c.out.data.toList.map (·.toNat)⟩
func flushed(b, c bitWriter, v uint16, n uint8) bool { return true }

// pre says that p is the beginning of q.
//
//lean:def p.data.toList.map (·.toNat) = (q.data.toList.map (·.toNat)).take p.data.size ∧ p.data.size ≤ q.data.size
func pre(p, q []byte) bool { return true }

// ready says that the tables encode for the decoding table of RFC 8878, 4.1.1, for the probabilities in d.
//
//lean:def Zstd.Fse.Valid d.actualTableLog.toNat ((d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat) ∧ d.ct.stateTable.data.size = 2 ^ d.actualTableLog.toNat ∧ d.ct.symbolTT.data.size = 256 ∧ (⟨fun i => (d.ct.symbolTT.data.toList.map (·.deltaNbBits.toNat)).getD i 0, fun i => (d.ct.symbolTT.data.toList.map (·.deltaFindState.toInt)).getD i 0, fun _ => 0, fun i => (d.ct.stateTable.data.toList.map (·.toNat)).getD i 0⟩ : Zstd.Enc.Table).For d.actualTableLog.toNat ((d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat) ∧ Zstd.Written.Starts ⟨fun i => (d.ct.symbolTT.data.toList.map (·.deltaNbBits.toNat)).getD i 0, fun i => (d.ct.symbolTT.data.toList.map (·.deltaFindState.toInt)).getD i 0, fun _ => 0, fun i => (d.ct.stateTable.data.toList.map (·.toNat)).getD i 0⟩ d.actualTableLog.toNat ((d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat)
func ready(d Scratch) bool { return true }

// known says that all symbols of src have a probability in d.
//
//lean:def Zstd.Written.Has ((d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat) (src.data.toList.map (·.toNat))
func known(d Scratch, src []byte) bool { return true }

// held says that the symbols of src behind those of p are written, behind what d.Out has. State a was the last to write, and b is next.
//
//lean:def ∃ l, w.out.data.toList.map (·.toNat) = d.Out.data.toList.map (·.toNat) ++ l ∧ Zstd.Written.Held d.actualTableLog.toNat ((d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat) (src.data.toList.map (·.toNat)) p.data.size a.toNat b.toNat ⟨w.bitContainer.toNat, w.nBits.toNat, l⟩
func held(d Scratch, src, p []byte, a, b uint16, w bitWriter) bool { return true }

// coded says that what out has behind d.Out is a stream that is decoded to src with the table for d.
//
//lean:def ∃ l, out.data.toList.map (·.toNat) = d.Out.data.toList.map (·.toNat) ++ l ∧ Zstd.Written.Coded d.actualTableLog.toNat ((d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat) l (src.data.toList.map (·.toNat))
func coded(d Scratch, src, out []byte) bool { return true }

// The rest is for buildCTable, which is zstd's but for the types of cumul and deltaFindState. These words mean what they mean in encgo, for the same fields, and the proof uses the lemmas from there.

// valid says that d has probabilities as readNCount checks them.
//
//lean:def d.norm.data.size = 256 ∧ d.symbolLen.toNat ≤ 255 ∧ Zstd.Fse.Valid d.actualTableLog.toNat ((d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat)
func valid(d Scratch) bool { return true }

// same says that d and e have the same probabilities.
//
//lean:def e.symbolLen = d.symbolLen ∧ e.actualTableLog = d.actualTableLog ∧ e.norm = d.norm
func same(d, e Scratch) bool { return true }

// counted says that d and e have the same histogram and input.
//
//lean:def e.count = d.count ∧ e.br = d.br
func counted(d, e Scratch) bool { return true }

// unwritten says that e is d.
//
//lean:def e = d
func unwritten(d, e Scratch) bool { return true }

// sums says that cumul has where the cells of the first i symbols begin.
//
//lean:def 256 ≤ cumul.data.size ∧ ∀ j, j ≤ i.toInt.toNat → (cumul.data[j]!).toInt = Zstd.Fse.first ((d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat) j
func sums(d Scratch, cumul [257]int16, i int) bool { return true }

// lows says that the symbols below 1 among the first i have their cells, behind high.
//
//lean:def Zstd.Fse.Lows d.actualTableLog.toNat ((d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat) i.toInt.toNat (d.ct.tableSymbol.data.toList.map (·.toNat)) high.toNat
func lows(d Scratch, i int, high uint32) bool { return true }

// going says that the first r cells of symbol i, and all of those before it, are in the table.
//
//lean:def ∃ q, Zstd.Fse.Going d.actualTableLog.toNat ((d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat) ((Zstd.Fse.othersTo ((d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat) i.toInt.toNat).length + r.toInt.toNat) q (d.ct.tableSymbol.data.toList.map (·.toNat)) high.toNat position.toNat
func going(d Scratch, i int, r int16, high, position uint32) bool { return true }

// gone is going, for one cell more, while the next free place is looked for.
//
//lean:def ∃ q, Zstd.Fse.Going d.actualTableLog.toNat ((d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat) ((Zstd.Fse.othersTo ((d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat) i.toInt.toNat).length + r.toInt.toNat + 1) q (d.ct.tableSymbol.data.toList.map (·.toNat)) high.toNat position.toNat
func gone1(d Scratch, i int, r int16, high, position uint32) bool { return true }

// free says that position is free, or that the table is full.
//
//lean:def Zstd.Fse.Free ((d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat) ((Zstd.Fse.othersTo ((d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat) i.toInt.toNat).length + r.toInt.toNat) position.toNat
func free(d Scratch, i int, r int16, position uint32) bool { return true }

// rest is how many places are left to look at.
//
//lean:def Zstd.Fse.rest (2 ^ d.actualTableLog.toNat) position.toNat
func rest(d Scratch, position uint32) int { return 0 }

// spread says that each cell has the symbol of RFC 8878, 4.1.1.
//
//lean:def ∀ u, u < 2 ^ d.actualTableLog.toNat → (d.ct.tableSymbol.data.toList.map (·.toNat)).getD u 0 = Zstd.Fse.symbol (2 ^ d.actualTableLog.toNat) ((d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat) u
func spread(d Scratch) bool { return true }

// placed says that the first u cells are in the state table.
//
//lean:def 256 ≤ cumul.data.size ∧ Zstd.Enc.Placed d.actualTableLog.toNat ((d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat) u.toInt.toNat (cumul.data.toList.map (·.toInt)) (d.ct.stateTable.data.toList.map (·.toNat))
func placed(d Scratch, cumul [257]int16, u int) bool { return true }

// filed says that all of them are.
//
//lean:def ∀ w, w < 2 ^ d.actualTableLog.toNat → (d.ct.stateTable.data.toList.map (·.toNat)).getD (Zstd.Fse.first ((d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat) (Zstd.Fse.symbol (2 ^ d.actualTableLog.toNat) ((d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat) w) + Zstd.Fse.before d.actualTableLog.toNat ((d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat) w (Zstd.Fse.symbol (2 ^ d.actualTableLog.toNat) ((d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat) w)) 0 = 2 ^ d.actualTableLog.toNat + w
func filed(d Scratch) bool { return true }

// begins says that r is the beginning of norm.
//
//lean:def ∀ k : Nat, k < r.data.size → r.data[k]! = norm.data[k]!
func begins(norm [256]int16, r []int16) bool { return true }

// logOf says that n is the logarithm of v, rounded down.
//
//lean:def n.toNat = Nat.log2 v.toNat
func logOf(v, n uint32) bool { return true }

// steps says that r is the step from one cell to the next.
//
//lean:def r.toNat = Zstd.Fse.step t.toNat
func steps(t, r uint32) bool { return true }

// sized says that the tables have their sizes.
//
//lean:def d.ct.tableSymbol.data.size = 2 ^ d.actualTableLog.toNat ∧ d.ct.stateTable.data.size = 2 ^ d.actualTableLog.toNat ∧ d.ct.symbolTT.data.size = 256
func sized(d Scratch) bool { return true }

// entries says that the first i symbols have their entries.
//
//lean:def total.toInt = Zstd.Fse.first ((d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat) i.toInt.toNat ∧ Zstd.Enc.Entries d.actualTableLog.toNat ((d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat) i.toInt.toNat (d.ct.symbolTT.data.toList.map (·.deltaNbBits.toNat)) (d.ct.symbolTT.data.toList.map (·.deltaFindState.toInt))
func entries(d Scratch, i int, total int16) bool { return true }

// two says that more than one symbol has a probability.
//
//lean:def ∃ i j, i ≠ j ∧ ((d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat).getD i 0 ≠ 0 ∧ ((d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat).getD j 0 ≠ 0
func two(d Scratch) bool { return true }

// The rest is for writeCount.

// weights says that d has a table as huff0 needs it for weights, which are 0 to 11: at most 12 codes, the last of them used, and at most 64 cells. writeCount is proved for these.
//
//lean:def d.symbolLen.toNat ≤ 12 ∧ d.actualTableLog.toNat ≤ 6 ∧ ((d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat).getLast?.getD 0 ≠ 0
func weights(d Scratch) bool { return true }

// tabled says that out is the table for the probabilities in d, as RFC 8878, 4.1.1, writes it, and nothing more.
//
//lean:def Zstd.Input.Probabilities (out.data.toList.map (·.toNat)) d.actualTableLog.toNat ((d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat) out.data.size ∧ out.data.size < 128
func tabled(d Scratch, out []byte) bool { return true }

// counting says that the first i probabilities are written: the first o bytes of out, and n bits that wait in c. What is left to give out is most, minus 1. With prev, it still has to be said how many zeros follow.
//
//lean:def Zstd.Written.Counting d.actualTableLog.toNat ((d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat) i.toNat most.toInt.toNat prev ⟨c.toNat, n.toNat, (out.data.toList.map (·.toNat)).take o.toNat⟩ ∧ o.toNat ≤ out.data.size ∧ 1 ≤ most.toInt
func counting(d Scratch, i uint16, most int16, prev bool, c uint32, n uint, out []byte, o uint) bool {
	return true
}

// space says that these are not too many bits.
//
//lean:def Zstd.Written.Space d.actualTableLog.toNat i.toNat (8 * o.toNat + n.toNat) most.toInt.toNat prev.toNat 0
func space(d Scratch, i uint16, most int16, prev bool, n, o uint) bool { return true }

// roomy says how large out is.
//
//lean:def out.data.size = (d.symbolLen.toNat * d.actualTableLog.toNat + 4 + 2) / 8 + 3
func roomy(d Scratch, out []byte) bool { return true }

// power says that t is a power of two, and n its logarithm plus 1.
//
//lean:def ∃ k, k ≤ 9 ∧ t.toInt = ((2 ^ k : Nat) : Int) ∧ n.toNat = k + 1
func power(t int16, n uint) bool { return true }

// zeros says that the probabilities from i up to j are 0.
//
//lean:def i.toNat ≤ j.toNat ∧ j.toNat ≤ d.symbolLen.toNat ∧ ∀ k, i.toNat ≤ k → k < j.toNat → ((d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat).getD k 0 = 0
func zeros(d Scratch, i, j uint16) bool { return true }

// The rest is for normalizeCount. Its input is the histogram that huff0 gives for its weights.

// tells says that r is the beginning of count.
//
//lean:def ∀ k : Nat, k < r.data.size → r.data[k]! = count.data[k]!
func tells(count [256]uint32, r []uint32) bool { return true }

// tally says that the counts are those of 2 to 65536 values, of at most 12 symbols, that at least two of the symbols are used, and the last one is. The table gets 32 or 64 cells.
//
//lean:def d.norm.data.size = 256 ∧ d.count.data.size = 256 ∧ d.symbolLen.toNat ≤ 12 ∧ (d.actualTableLog.toNat = 5 ∨ d.actualTableLog.toNat = 6) ∧ 0 ≤ d.br.off.toInt ∧ d.br.off.toInt ≤ d.br.b.data.size ∧ (d.br.b.data.size - d.br.off.toInt.toNat) ≤ 65536 ∧ Zstd.Written.upto (fun j => (d.count.data[j]!).toNat) d.symbolLen.toNat = (d.br.b.data.size - d.br.off.toInt.toNat) ∧ (fun j => (d.count.data[j]!).toNat) (d.symbolLen.toNat - 1) ≠ 0 ∧ ∃ i j, i < j ∧ j < d.symbolLen.toNat ∧ (fun j => (d.count.data[j]!).toNat) i ≠ 0 ∧ (fun j => (d.count.data[j]!).toNat) j ≠ 0
func tally(d Scratch) bool { return true }

// uncounted says that d and e have the same fields, but for the probabilities.
//
//lean:def e.symbolLen = d.symbolLen ∧ e.actualTableLog = d.actualTableLog ∧ e.count = d.count ∧ e.br = d.br ∧ e.norm.data.size = d.norm.data.size
func uncounted(d, e Scratch) bool { return true }

// shared says that each symbol that is used has a probability, no other has one, and that they add up to the size of the table.
//
//lean:def Zstd.Written.Shared d.actualTableLog.toNat d.symbolLen.toNat (fun j => (d.count.data[j]!).toNat) (fun j => (d.norm.data[j]!).toInt)
func shared(d Scratch) bool { return true }

// first1 says that the first i symbols have their probabilities. What is left is still, and symbol largest has the most, p.
//
//lean:def Zstd.Written.First d.actualTableLog.toNat (d.br.b.data.size - d.br.off.toInt.toNat) (fun j => (d.count.data[j]!).toNat) (fun j => (d.norm.data[j]!).toInt) i.toInt.toNat still.toInt largest.toInt.toNat p.toInt ∧ 0 ≤ largest.toInt
func first1(d Scratch, i int, still int16, largest int, p int16) bool { return true }

// rare says that the first i symbols have one cell if they count at most one, and that the others wait. The first have dist cells, and all others count total.
//
//lean:def Zstd.Written.Rare (d.br.b.data.size - d.br.off.toInt.toNat) one.toNat (fun j => (d.count.data[j]!).toNat) (fun j => (d.norm.data[j]!).toInt) i.toInt.toNat dist.toNat total.toNat
func rare(d Scratch, i int, dist, total, one uint32) bool { return true }

// half says that dist cells are given, and that the symbols that wait count total.
//
//lean:def Zstd.Written.Half d.symbolLen.toNat (fun j => (d.count.data[j]!).toNat) (fun j => (d.norm.data[j]!).toInt) dist.toNat total.toNat
func half(d Scratch, dist, total uint32) bool { return true }

// enough says that the first i symbols take too little to leave nothing for those that wait.
//
//lean:def ∃ t, 0 < t ∧ t ≤ 65536 ∧ one.toNat = t * 3 / (left.toNat * 2) ∧ t ≤ total.toNat + i.toInt.toNat * one.toNat ∧ 20 ≤ left.toNat ∧ left.toNat ≤ 64
func enough(total, one, left uint32, i int) bool { return true }

// rest1 says that no symbol of the first i waits. Those that waited have cells for t, less mid.
//
//lean:def Zstd.Written.Rest d.symbolLen.toNat (62 - d.actualTableLog.toNat) dist.toNat total.toNat mid.toNat step.toNat (fun j => (d.count.data[j]!).toNat) (fun j => (d.norm.data[j]!).toInt) i.toInt.toNat t.toNat
func rest1(d Scratch, i int, dist, total uint32, mid, step, t uint64) bool { return true }

// gathered says that d has the histogram of in, as huff0 makes it for weights, which are 0 to 11: the count of each symbol, how many there are up to the last one used, and the highest count.
//
//lean:def d.norm.data.size = 256 ∧ d.count.data.size = 256 ∧ d.symbolLen.toNat ≤ 12 ∧ (∀ v ∈ src.data.toList.map (·.toNat), v < d.symbolLen.toNat) ∧ (∀ j, j < d.symbolLen.toNat → (d.count.data[j]!).toNat = (src.data.toList.map (·.toNat)).count j) ∧ (src.data.toList.map (·.toNat)).count (d.symbolLen.toNat - 1) ≠ 0 ∧ (∃ j, d.maxCount.toInt = (src.data.toList.map (·.toNat)).count j) ∧ ∀ j, ((src.data.toList.map (·.toNat)).count j : Int) ≤ d.maxCount.toInt
func gathered(d Scratch, src []byte) bool { return true }

// written says that out is what the format wants behind the length byte of a header for the weights in src, if it is short enough for that byte. huff0 checks that it is.
//
//lean:def out.data.size < 128 → Zstd.Written.Header (out.data.size :: out.data.toList.map (·.toNat)) (src.data.toList.map (·.toNat))
func written(src, out []byte) bool { return true }

// unlogged says that d and e have the same histogram and input.
//
//lean:def e.symbolLen = d.symbolLen ∧ e.count = d.count ∧ e.norm = d.norm ∧ e.br = d.br
func unlogged(d, e Scratch) bool { return true }

// The rest is for huff0's appendHeader.

// SetHistogram puts back what Histogram gives. In Go they are the same memory.
//
//lean:requires s != nil && len(s.count) == 256 && len(h) == 256
//lean:ensures s != nil && holds(*old(s), *s, h)
func (s *Scratch) SetHistogram(h []uint32) {
	//lean:invariant s != nil && holding(*old(s), *s, h, i)
	for i, v := range h {
		s.count[i] = v
	}
}

// front is w[:n].
//
//lean:requires len(w) == 256
//lean:ensures len(result) == int(n) && starts(w, result)
func front(w [256]byte, n uint8) []byte { return slices.Clone(w[:n]) }

// setWeights puts back the memory of front. In Go they are the same.
//
//lean:requires s != nil && len(s.huffWeight) == 256 && len(in) <= 256
//lean:ensures s != nil && restored(*old(s), *s, in)
func (s *huffScratch) setWeights(in []byte) {
	//lean:invariant s != nil && restoring(*old(s), *s, in, i)
	for i, v := range in {
		s.huffWeight[i] = v
	}
}

// holding says that e is d, but for the first i counts, which are those of h.
//
//lean:def e.count.data.size = 256 ∧ (∀ k : Nat, k < i.toInt.toNat → e.count.data[k]! = h.data[k]!) ∧ e.norm = d.norm
func holding(d, e Scratch, h []uint32, i int) bool { return true }

// holds says that e is d with the histogram h.
//
//lean:def e.count.data.size = 256 ∧ (∀ k : Nat, k < 256 → e.count.data[k]! = h.data[k]!) ∧ e.norm = d.norm
func holds(d, e Scratch, h []uint32) bool { return true }

// finished says that e is d with this last symbol and highest count.
//
//lean:def e.count = d.count ∧ e.norm = d.norm ∧ e.maxCount = c ∧ e.symbolLen.toNat = m.toNat + 1
func finished(d, e Scratch, m uint8, c int) bool { return true }

// starts says that r is the beginning of w.
//
//lean:def ∀ k : Nat, k < r.data.size → r.data[k]! = w.data[k]!
func starts(w [256]byte, r []byte) bool { return true }

// restoring says that e is d, but for the first i weights, which are those of in.
//
//lean:def e.huffWeight.data.size = d.huffWeight.data.size ∧ (∀ k : Nat, e.huffWeight.data[k]! = if k < i.toInt.toNat then src.data[k]! else d.huffWeight.data[k]!) ∧ e.fse = d.fse ∧ e.count = d.count ∧ e.symbolLen = d.symbolLen ∧ e.actualTableLog = d.actualTableLog ∧ e.prevTableLog = d.prevTableLog ∧ e.prevTable = d.prevTable ∧ e.cTable = d.cTable
func restoring(d, e huffScratch, src []byte, i int) bool { return true }

// restored says that e is d, but for the weights that in has.
//
//lean:def e.huffWeight.data.size = d.huffWeight.data.size ∧ (∀ k : Nat, e.huffWeight.data[k]! = if k < src.data.size then src.data[k]! else d.huffWeight.data[k]!) ∧ e.fse = d.fse ∧ e.count = d.count ∧ e.symbolLen = d.symbolLen ∧ e.actualTableLog = d.actualTableLog ∧ e.prevTableLog = d.prevTableLog ∧ e.prevTable = d.prevTable ∧ e.cTable = d.cTable
func restored(d, e huffScratch, src []byte) bool { return true }

// able says that s.fse is there, and that the arrays have their sizes.
//
//lean:def d.huffWeight.data.size = 256 ∧ ∃ f, d.fse = some f ∧ f.count.data.size = 256 ∧ f.norm.data.size = 256
func able(d huffScratch) bool { return true }

// others says that all fields but fse and huffWeight are the same.
//
//lean:def e.count = d.count ∧ e.symbolLen = d.symbolLen ∧ e.actualTableLog = d.actualTableLog ∧ e.prevTableLog = d.prevTableLog ∧ e.prevTable = d.prevTable ∧ e.cTable = d.cTable
func others(d, e huffScratch) bool { return true }

// untouched says that a and b are the same table.
//
//lean:def a = b
func untouched(a, b huffTable) bool { return true }

// fits says that the first n symbols of c have codes of at most l bits.
//
//lean:def 1 ≤ l.toNat ∧ l.toNat ≤ 11 ∧ 2 ≤ n.toNat ∧ n.toNat ≤ 256 ∧ n.toNat ≤ c.data.size ∧ ∀ k : Nat, k < n.toNat → (c.data[k]!).nBits.toNat ≤ l.toNat
func fits(c huffTable, l uint8, n uint16) bool { return true }

// headed says that out is dst and then a header for the weights of the first n symbols of c, as the format wants it.
//
//lean:def Zstd.Written.Appended (dst.data.toList.map (·.toNat)) (out.data.toList.map (·.toNat)) ((c.data.toList.map (·.nBits.toNat)).take n.toNat) l.toNat
func headed(c huffTable, l uint8, n uint16, dst, out []byte) bool { return true }

// converts says that w has the weights for codes of up to n - 1 bits.
//
//lean:def w.data.size = 12 ∧ ∀ k : Nat, k < n.toNat → (w.data[k]!).toNat = Zstd.Written.weight l.toNat k
func converts(w [12]byte, l, n uint8) bool { return true }

// emptied says that the first i counts are 0.
//
//lean:def h.data.size = 256 ∧ ∀ k : Nat, k < i.toInt.toNat → h.data[k]! = 0
func emptied(h []uint32, i int) bool { return true }

// weighed says that w has the weights of the first n symbols.
//
//lean:def ∀ k : Nat, k < n.toNat → (w.data[k]!).toNat = Zstd.Written.weight l.toNat (c.data[k]!).nBits.toNat
func weighed(c huffTable, l uint8, w [256]byte, n uint8) bool { return true }

// tallied says that h has the histogram of the first n weights.
//
//lean:def h.data.size = 256 ∧ ∀ k : Nat, k < 16 → (h.data[k]!).toNat = ((w.data.toList.map (·.toNat)).take n.toNat).count k
func tallied(h []uint32, w [256]byte, n uint8) bool { return true }

// topped says that m is the last of the first i symbols that is used, if any is, and that most is the highest of their counts.
//
//lean:def (∀ k : Nat, k < i.toInt.toNat → h.data[k]! ≤ most) ∧ (∀ k : Nat, m.toNat < k → k < i.toInt.toNat → h.data[k]! = 0) ∧ (most ≠ 0 → m.toNat < i.toInt.toNat ∧ h.data[m.toNat]! ≠ 0 ∧ ∃ k, k < i.toInt.toNat ∧ h.data[k]! = most)
func topped(h []uint32, i int, m uint8, most uint32) bool { return true }

// packed says that op is dst, the first byte, and the first k weights of m, two in a byte. Behind them is a 0.
//
//lean:def op.data.toList.map (·.toNat) = dst.data.toList.map (·.toNat) ++ (127 + m.toNat) :: Zstd.Written.pairs (((w.data.toList.map (·.toNat)).take m.toNat).take k.toNat)
func packed(dst, op []byte, w [256]byte, m uint8, k uint16) bool { return true }
