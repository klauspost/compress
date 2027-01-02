// What only the proofs need: nobody has to trust a word of it.
//
//lean:import Bridge.EncFacts
//lean:import Bridge.CodeFacts
//lean:import Bridge.ShareNums
//lean:import Bridge.CountNums
//lean:import Bridge.WrittenBits
//lean:import TCB.Header
//lean:import Bridge.HeaderFacts
//lean:import Bridge.PartFacts
package encgo

// left is what gets smaller in the loop: a round without room for a sequence makes room for all of them.
//
//lean:def 2 * (seq.toInt + 1) + if buf.data.size < w.pos.toInt + 28 then 1 else 0
func left(seq int, buf []byte, w bitState) int { return 0 }

// start says that b begins with a.
//
//lean:def b.data.toList.take a.data.size = a.data.toList
func start(a, b []byte) bool { return true }

// encodeSeqsChunk stands for zstd's, which calls the assembly. Bridge/Contracts.lean proves the contract.
//
//lean:trusted
//lean:requires 0 <= stop+1 && stop < seqIdx && seqIdx < len(seqs) && len(seqs) < 1<<40
//lean:requires 0 <= w.pos && w.pos+12*(seqIdx-stop)+16 <= len(buf) && len(buf) < 1<<46 && w.nb <= 37 && few(w)
//lean:requires len(ofTT) == 256 && len(mlTT) == 256 && len(llTT) == 256 && len(ofTab) <= 512 && len(mlTab) <= 512 && len(llTab) <= 512
//lean:requires fits(seqs, stop, seqIdx, ofTT, mlTT, llTT, ofTab, mlTab, llTab, ofState, mlState, llState)
//lean:ensures len(buf) == len(old(buf)) && 0 <= w2.pos
//lean:ensures wrote(seqs, stop, seqIdx, ofTT, mlTT, llTT, ofTab, mlTab, llTab, ofState, mlState, llState, old(buf), w, ofState2, mlState2, llState2, buf, w2)
func encodeSeqsChunk(seqs []seq, seqIdx, stop int, buf []byte, w bitState, ofTT, mlTT, llTT []symbolTransform, ofTab, mlTab, llTab []uint16, ofState, mlState, llState uint16) (w2 bitState, ofState2, mlState2, llState2 uint16) {
	buf[0] = 0
	return
}

// sums says that cumul has the first cell of each symbol up to number i.
//
//lean:def 256 ≤ cumul.data.size ∧ ∀ j, j ≤ i.toInt.toNat → (cumul.data[j]!).toInt = Zstd.Fse.first ((d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat) j
func sums(d fseEncoder, cumul [256]int16, i int) bool { return true }

// lows says that those of the first i symbols that have a probability below 1 are in the table.
//
//lean:def Zstd.Fse.Lows d.actualTableLog.toNat ((d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat) i.toInt.toNat (d.ct.tableSymbol.data.toList.map (·.toNat)) high.toNat
func lows(d fseEncoder, i int, high uint32) bool { return true }

// going says that the symbols before number i are in the table, and r of the cells of symbol i. The next place is position.
//
//lean:def ∃ q, Zstd.Fse.Going d.actualTableLog.toNat ((d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat) ((Zstd.Fse.othersTo ((d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat) i.toInt.toNat).length + r.toInt.toNat) q (d.ct.tableSymbol.data.toList.map (·.toNat)) high.toNat position.toNat
func going(d fseEncoder, i int, r int16, high, position uint32) bool { return true }

// gone is going with one more cell of symbol i.
//
//lean:def ∃ q, Zstd.Fse.Going d.actualTableLog.toNat ((d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat) ((Zstd.Fse.othersTo ((d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat) i.toInt.toNat).length + r.toInt.toNat + 1) q (d.ct.tableSymbol.data.toList.map (·.toNat)) high.toNat position.toNat
func gone(d fseEncoder, i int, r int16, high, position uint32) bool { return true }

// free says that the place is free, or that all cells are done and it is 0.
//
//lean:def Zstd.Fse.Free ((d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat) ((Zstd.Fse.othersTo ((d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat) i.toInt.toNat).length + r.toInt.toNat) position.toNat
func free(d fseEncoder, i int, r int16, position uint32) bool { return true }

// rest is how many places are left until the first one comes again.
//
//lean:def Zstd.Fse.rest (2 ^ d.actualTableLog.toNat) position.toNat
func rest(d fseEncoder, position uint32) int { return 0 }

// spread says that the table has the symbol of each cell.
//
//lean:def ∀ u, u < 2 ^ d.actualTableLog.toNat → (d.ct.tableSymbol.data.toList.map (·.toNat)).getD u 0 = Zstd.Fse.symbol (2 ^ d.actualTableLog.toNat) ((d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat) u
func spread(d fseEncoder) bool { return true }

// placed says that the first u cells are in the state table, sorted by symbol.
//
//lean:def 256 ≤ cumul.data.size ∧ Zstd.Enc.Placed d.actualTableLog.toNat ((d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat) u.toInt.toNat (cumul.data.toList.map (·.toInt)) (d.ct.stateTable.data.toList.map (·.toNat))
func placed(d fseEncoder, cumul [256]int16, u int) bool { return true }

// filed says it of all cells.
//
//lean:def ∀ w, w < 2 ^ d.actualTableLog.toNat → (d.ct.stateTable.data.toList.map (·.toNat)).getD (Zstd.Fse.first ((d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat) (Zstd.Fse.symbol (2 ^ d.actualTableLog.toNat) ((d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat) w) + Zstd.Fse.before d.actualTableLog.toNat ((d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat) w (Zstd.Fse.symbol (2 ^ d.actualTableLog.toNat) ((d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat) w)) 0 = 2 ^ d.actualTableLog.toNat + w
func filed(d fseEncoder) bool { return true }

// entries says that the first i symbols have their entries in symbolTT.
//
//lean:def total.toInt = Zstd.Fse.first ((d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat) i.toInt.toNat ∧ Zstd.Enc.Entries d.actualTableLog.toNat ((d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat) i.toInt.toNat (d.ct.symbolTT.data.toList.map (·.deltaNbBits.toNat)) (d.ct.symbolTT.data.toList.map (·.deltaFindState.toInt))
func entries(d fseEncoder, i int, total int16) bool { return true }

// begins says that norm begins with r.
//
//lean:def ∀ k : Nat, k < r.data.size → r.data[k]! = norm.data[k]!
func begins(norm [256]int16, r []int16) bool { return true }

// logOf says that n is the number of the highest bit of v, or -1 if v is 0.
//
//lean:def n.toNat = if v = 0 then 4294967295 else Nat.log2 v.toNat
func logOf(v, n uint32) bool { return true }

// steps says that r is how far the next place is, in a table with t cells.
//
//lean:def r.toNat = Zstd.Fse.step t.toNat
func steps(t, r uint32) bool { return true }

// The rest is for normalizeCountMax. The words that Bridge/ShareNums.lean explains are for fse's normalizeCount too.

// relogged says that d and e have the same fields, but for the log.
//
//lean:def e = { d with actualTableLog := e.actualTableLog }
func relogged(d, e fseEncoder) bool { return true }

// renormed says that d and e have the same fields, but for the probabilities, their log, which is log, and useRLE, which is false.
//
//lean:def ∃ ns : Slice Int16, e = { d with norm := ns, actualTableLog := log, useRLE := false } ∧ ns.data.size = d.norm.data.size
func renormed(d, e fseEncoder, log uint8) bool { return true }

// tells says that r has the first n counts.
//
//lean:def Bridge.Sharing.Heads count n r
func tells(count [256]uint32, n uint16, r []uint32) bool { return true }

// tally says that the log is good for these counts.
//
//lean:def Bridge.Sharing.Tally d.count d.symbolLen d.actualTableLog length.toInt.toNat ∧ d.norm.data.size = 256 ∧ 0 ≤ length.toInt
func tally(d fseEncoder, length int) bool { return true }

// uncounted says that d and e have the same fields, but for the probabilities.
//
//lean:def ∃ ns : Slice Int16, e = { d with norm := ns } ∧ ns.data.size = d.norm.data.size
func uncounted(d, e fseEncoder) bool { return true }

// first1 is FirstAt.
//
//lean:def Bridge.Sharing.FirstAt d.count d.actualTableLog d.norm length.toInt.toNat i still largest p
func first1(d fseEncoder, length, i int, still int16, largest int, p int16) bool { return true }

// rare is RareAt.
//
//lean:def Bridge.Sharing.RareAt d.count d.actualTableLog d.norm length.toInt.toNat i dist total one
func rare(d fseEncoder, length, i int, dist, total, one uint32) bool { return true }

// second is SecondAt.
//
//lean:def Bridge.Sharing.SecondAt d.count d.symbolLen d.actualTableLog d.norm length.toInt.toNat i dist total one
func second(d fseEncoder, length, i int, dist, total, one uint32) bool { return true }

// rest1 is RestAt.
//
//lean:def Bridge.Sharing.RestAt d.count d.symbolLen d.actualTableLog d.norm i dist total mid step t
func rest1(d fseEncoder, i int, dist, total uint32, mid, step, t uint64) bool { return true }

// rounds is RoundAt.
//
//lean:def Bridge.Sharing.RoundAt d.count d.symbolLen d.actualTableLog d.norm i left
func rounds(d fseEncoder, i, left uint32) bool { return true }

// turns is what gets smaller then.
//
//lean:def Bridge.Sharing.turns d.symbolLen d.norm i left
func turns(d fseEncoder, i, left uint32) int { return 0 }

// The rest is for writeCount: the words that Bridge/CountNums.lean explains.

// counting is At.
//
//lean:def Bridge.Writing.At d.norm d.symbolLen d.actualTableLog old i most prev false c n out o
func counting(d fseEncoder, old []byte, i uint16, most int16, prev bool, c uint32, n uint, out []byte, o int) bool {
	return true
}

// power is Power.
//
//lean:def Bridge.Writing.Power t n
func power(t int16, n uint) bool { return true }

// zeros is Zeros.
//
//lean:def Bridge.Writing.Zeros d.norm d.symbolLen i j
func zeros(d fseEncoder, i, j uint16) bool { return true }

// owed is Waits.
//
//lean:def Bridge.Writing.Waits i j n
func owed(i, j uint16, n uint) bool { return true }

// The rest is for chooseComp.

// covers says that d is a table with a probability for each code that hist counts.
//
//lean:def d.useRLE = false ∧ hist.data.size ≤ d.symbolLen.toNat ∧ ∀ k : Nat, k < hist.data.size → hist.data[k]! ≠ 0 → d.norm.data[k]! ≠ 0
func covers(d fseEncoder, hist []uint32) bool { return true }

// covers0 says it of the first n of them.
//
//lean:def ∀ k : Nat, k < n.toInt.toNat → hist.data[k]! ≠ 0 → d.norm.data[k]! ≠ 0
func covers0(d fseEncoder, hist []uint32, n int) bool { return true }

// The rest is for genCodes.

// namesLL says that c is the code of the literal length v. The others say it of a match length less 3, and of an offset.
//
//lean:def Zstd.Written.Names .ll c.toNat v.toNat
func namesLL(c uint8, v uint32) bool { return true }

//lean:def Zstd.Written.Names .ml c.toNat (v.toNat + 3)
func namesML(c uint8, v uint32) bool { return true }

//lean:def Zstd.Written.Names .off c.toNat v.toNat
func namesOF(c uint8, v uint32) bool { return true }

// coded says that the first n sequences have their codes, and that nothing else is changed.
//
//lean:def new.data.size = old.data.size ∧ (∀ k : Nat, k < old.data.size → new.data[k]! = { old.data[k]! with llCode := (new.data[k]!).llCode, mlCode := (new.data[k]!).mlCode, ofCode := (new.data[k]!).ofCode }) ∧ Zstd.Written.Named n.toInt.toNat (fun k => (old.data[k]!).litLen.toNat) (fun k => (old.data[k]!).matchLen.toNat + 3) (fun k => (old.data[k]!).offset.toNat) (fun k => (new.data[k]!).llCode.toNat) (fun k => (new.data[k]!).mlCode.toNat) (fun k => (new.data[k]!).ofCode.toNat)
func coded(old, new []seq, n int) bool { return true }

// talliedLL says that the first 36 counts of e are how often the first n sequences have each code for a literal length, and that the rest of e is as in d.
//
//lean:def e = { d with count := e.count } ∧ Zstd.Written.Tallied (fun k => (seqs.data[k]!).llCode.toNat) 36 n.toInt.toNat e.count
func talliedLL(d, e fseEncoder, seqs []seq, n int) bool { return true }

//lean:def e = { d with count := e.count } ∧ Zstd.Written.Tallied (fun k => (seqs.data[k]!).ofCode.toNat) 31 n.toInt.toNat e.count
func talliedOF(d, e fseEncoder, seqs []seq, n int) bool { return true }

//lean:def e = { d with count := e.count } ∧ Zstd.Written.Tallied (fun k => (seqs.data[k]!).mlCode.toNat) 53 n.toInt.toNat e.count
func talliedML(d, e fseEncoder, seqs []seq, n int) bool { return true }

// cleared says that the first n counts are 0, and that the rest of e is as in d.
//
//lean:def e = { d with count := e.count } ∧ e.count.data.size = 256 ∧ ∀ c : Nat, c < n.toInt.toNat → e.count.data[c]! = 0
func cleared(d, e fseEncoder, n int) bool { return true }

// seen says what histMax knows of the first n counts: the last one that is not 0, and the largest.
//
//lean:def (∀ k : Nat, k < n.toInt.toNat → (h.data[k]!).toNat ≤ mc.toNat ∧ (ms.toInt.toNat < k → h.data[k]! = 0)) ∧ (mc = 0 ∨ h.data[ms.toInt.toNat]! ≠ 0 ∧ ∃ k : Nat, k < n.toInt.toNat ∧ h.data[k]! = mc)
func seen(h []uint32, n, ms int, mc uint32) bool { return true }

// topmost says what it gives back.
//
//lean:def maxCount.toInt.toNat < 2 ^ 32 ∧ 0 ≤ maxCount.toInt ∧ (∀ k : Nat, k < h.data.size → (h.data[k]!).toNat ≤ maxCount.toInt.toNat ∧ (maxSym.toNat < k → h.data[k]! = 0)) ∧ (maxCount = 0 ∨ h.data[maxSym.toNat]! ≠ 0 ∧ ∃ k : Nat, k < h.data.size ∧ (h.data[k]!).toNat = maxCount.toInt.toNat)
func topmost(h []uint32, maxSym uint8, maxCount int) bool { return true }

// finished says that e is d with the length and the largest count filled in.
//
//lean:def e = { d with symbolLen := e.symbolLen, maxCount := maxCount, clearCount := e.clearCount } ∧ e.symbolLen.toNat = maxSym.toNat + 1
func finished(d, e fseEncoder, maxSym uint8, maxCount int) bool { return true }

// The next words are for the bit writer, the states and setBits.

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

// flushed says that c is b with n more bits, those of v, and some of the bits that waited written.
//
//lean:def ∃ w, (⟨b.bitContainer.toNat, b.nBits.toNat, b.out.data.toList.map (·.toNat)⟩ : Zstd.Written.Bits).Then v.toNat n.toNat w ∧ w = ⟨c.bitContainer.toNat, c.nBits.toNat, c.out.data.toList.map (·.toNat)⟩
func flushed(b, c bitWriter, v uint16, n uint8) bool { return true }

// added32 is added for 32 bits.
//
//lean:def (⟨b.bitContainer.toNat, b.nBits.toNat, b.out.data.toList.map (·.toNat)⟩ : Zstd.Written.Bits).Added ⟨c.bitContainer.toNat, c.nBits.toNat, c.out.data.toList.map (·.toNat)⟩ v.toNat n.toNat
func added32(b, c bitWriter, v uint32, n uint8) bool { return true }

// lands says that a state can start with this symbol, if the table has more than one state.
//
//lean:def table.data.size = 1 ∨ (let o := (t.deltaNbBits.toNat + 32768) / 65536; let lu := (((65536 * o - t.deltaNbBits.toNat) / 2 ^ o : Nat) : Int) + t.deltaFindState.toInt; t.deltaNbBits.toNat ≤ 65536 * o ∧ o ≤ 9 ∧ 0 ≤ lu ∧ lu.toNat < table.data.size ∧ table.data.size ≤ 512)
func lands(table []uint16, t symbolTransform) bool { return true }

// besides says that only the state table of ct can have changed.
//
//lean:def new = { old with stateTable := new.stateTable }
func besides(old, new cTable) bool { return true }

// landed says that this is the state then, and what the table is: the only state of a table for one code is 0.
//
//lean:def if old.data.size = 1 then state = 0 ∧ table.data.size = 1 ∧ table.data[0]! = 0 else table = old ∧ (let o := (t.deltaNbBits.toNat + 32768) / 65536; let lu := (((65536 * o - t.deltaNbBits.toNat) / 2 ^ o : Nat) : Int) + t.deltaFindState.toInt; state.toNat = (table.data.toList.map (·.toNat)).getD lu.toNat 0)
func landed(old, table []uint16, t symbolTransform, state uint16) bool { return true }

// extra says that the first n symbols have their outBits from bits, or their own number if it is empty, and that the others are as in d.
//
//lean:def ∀ k : Nat, k < 256 → (e.ct.symbolTT.data[k]!).outBits.toNat = if k < n.toInt.toNat then (if bits.data.size = 0 then k else (bits.data[k]!).toNat) else (d.ct.symbolTT.data[k]!).outBits.toNat
func extra(d, e fseEncoder, bits []byte, n int) bool { return true }

// The rest is for the headers of blocks and of literals.

// lastSet says that the header has a new last bit, and that its type and its size stay. The next two say it of the type and of the size.
//
//lean:def ∀ l t s : Nat, l < 2 → t < 4 → s < 2 ^ 21 → h.toNat = l + 2 * t + 8 * s → new.toNat = b.toNat + 2 * t + 8 * s
func lastSet(h, new blockHeader, b bool) bool { return true }

//lean:def ∀ l t s : Nat, l < 2 → t < 4 → s < 2 ^ 21 → h.toNat = l + 2 * t + 8 * s → new.toNat = l + 2 * v.toNat + 8 * s
func typeSet(h, new blockHeader, v blockType) bool { return true }

//lean:def ∀ l t s : Nat, l < 2 → t < 4 → s < 2 ^ 21 → h.toNat = l + 2 * t + 8 * s → new.toNat = l + 2 * t + 8 * v.toNat
func sizeSet(h, new blockHeader, v uint32) bool { return true }

// behind says that new is old and the lowest bytes of h.
//
//lean:def new.data.toList.map (·.toNat) = old.data.toList.map (·.toNat) ++ Zstd.Written.le 3 h.toNat
func behind(old, new []byte, h blockHeader) bool { return true }

// long says how many bytes the header has.
//
//lean:def n.toInt = ((h.toNat / 2 ^ 60 : Nat) : Int)
func long(h literalsHeader, n int) bool { return true }

// kind says that the type is t, and nothing else is there.
//
//lean:def new.toNat = h.toNat / 4 * 4 + t.toNat
func kind(h, new literalsHeader, t literalsBlockType) bool { return true }

// rawSized says that new is the header for n literals that are not compressed, with the type of h.
//
//lean:def Zstd.Written.Sized (h.toNat % 4) n.toInt.toNat (Zstd.Written.le (new.toNat / 2 ^ 60) new.toNat) ∧ 1 ≤ new.toNat / 2 ^ 60 ∧ new.toNat / 2 ^ 60 ≤ 3 ∧ new.toNat % 4 = h.toNat % 4
func rawSized(h, new literalsHeader, n int) bool { return true }

// short says that a single stream has less than 1024 literals and bytes.
//
//lean:def single = true → size.toInt < 1024 ∧ n.toInt < 1024
func short(size, n int, single bool) bool { return true }

// packSized says it of n literals that are compressed to size bytes.
//
//lean:def Zstd.Written.Sizes (h.toNat % 4) (!single) n.toInt.toNat size.toInt.toNat (Zstd.Written.le (new.toNat / 2 ^ 60) new.toNat) ∧ new.toNat / 2 ^ 60 = Zstd.Written.packLen n.toInt.toNat size.toInt.toNat ∧ new.toNat % 4 = h.toNat % 4
func packSized(h, new literalsHeader, size, n int, single bool) bool { return true }

// counted says that the header has 1 to 5 bytes.
//
//lean:def 1 ≤ h.toNat / 2 ^ 60 ∧ h.toNat / 2 ^ 60 ≤ 5
func counted(h literalsHeader) bool { return true }

// follows says that new is old and the header.
//
//lean:def new.data.toList.map (·.toNat) = old.data.toList.map (·.toNat) ++ Zstd.Written.le (h.toNat / 2 ^ 60) h.toNat
func follows(old, new []byte, h literalsHeader) bool { return true }

// The rest is for setPrev.

// swapped says what compareSwap does to the encoders c and p, which are c1 and p1 then.
//
//lean:def if mode = 1 ∨ mode = 2 then c1 = { p with reUsed := false } ∧ p1 = { c with reUsed := true } else c1 = c ∧ p1 = if mode = 3 then p else { p with symbolLen := 0 }
func swapped(mode seqCompMode, c, p, c1, p1 fseEncoder) bool { return true }

// The rest is for the literals.

// alike says that all that the contracts of huff0 speak of is the same in d and e.
//
//lean:def (pk% e) = (pk% d)
func alike(d, e huff0Scratch) bool { return true }

// dropped says what dropUnwrittenTable leaves of d.
//
//lean:def huffReady e ∧ (pk% e).held = if reUsed then (pk% d).held else if highRatio then (pk% d).held.restored else { (pk% d).held with reuse := .none }
func dropped(d, e huff0Scratch, reUsed, highRatio bool) bool { return true }

// packs, uniform, hard, refuses, logs, restored and transferred are the words of packgo's contracts.go. There uniform is single.
//
//lean:def Zstd.Written.Packs four (pk% d).log (src.data.toList.map (·.toNat)) (pk% d).held (pk% e).held (.packed (out.data.toList.map (·.toNat)) (e.OutTable.data.toList.map (·.toNat)) (e.OutData.data.toList.map (·.toNat)) reused)
func packs(four bool, d, e huff0Scratch, src, out []byte, reused bool) bool { return true }

//lean:def Zstd.Written.Packs four (pk% d).log (src.data.toList.map (·.toNat)) (pk% d).held (pk% e).held .rle
func uniform(four bool, d, e huff0Scratch, src []byte) bool { return true }

//lean:def Zstd.Written.Packs four (pk% d).log (src.data.toList.map (·.toNat)) (pk% d).held (pk% e).held .incompressible
func hard(four bool, d, e huff0Scratch, src []byte) bool { return true }

//lean:def Zstd.Written.Packs four (pk% d).log (src.data.toList.map (·.toNat)) (pk% d).held (pk% e).held .refused
func refuses(four bool, d, e huff0Scratch, src []byte) bool { return true }

//lean:def e.TableLog = d.TableLog ∨ d.TableLog = 0 ∧ e.TableLog = 11
func logs(d, e huff0Scratch) bool { return true }

//lean:def (pk% e).held = (pk% d).held.restored
func restored(d, e huff0Scratch) bool { return true }

//lean:def (pk% e).held = (pk% d).held.transferred (pk% s).held
func transferred(d, s, e huff0Scratch) bool { return true }

// These four are huff0's, which are proved in packgo: see huff0.lean.
//
//lean:trusted
//lean:requires s != nil && able(*s) && len(in) > 0
//lean:ensures s != nil && able(*s) && logs(*old(s), *s) && eq(old(in), in)
//lean:ensures err == nil ==> packs(false, *old(s), *s, old(in), out, reUsed)
//lean:ensures err == huff0ErrUseRLE ==> uniform(false, *old(s), *s, old(in))
//lean:ensures err == huff0ErrIncompressible ==> hard(false, *old(s), *s, old(in))
//lean:ensures err != nil && err != huff0ErrUseRLE && err != huff0ErrIncompressible ==> refuses(false, *old(s), *s, old(in))
func huff0Compress1X(in []byte, s *huff0Scratch) (out []byte, reUsed bool, err error) {
	s.canRestore = false
	return nil, false, nil
}

//lean:trusted
//lean:requires s != nil && able(*s) && len(in) > 0
//lean:ensures s != nil && able(*s) && logs(*old(s), *s) && eq(old(in), in)
//lean:ensures err == nil ==> packs(true, *old(s), *s, old(in), out, reUsed)
//lean:ensures err == huff0ErrUseRLE ==> uniform(true, *old(s), *s, old(in))
//lean:ensures err == huff0ErrIncompressible ==> hard(true, *old(s), *s, old(in))
//lean:ensures err != nil && err != huff0ErrUseRLE && err != huff0ErrIncompressible ==> refuses(true, *old(s), *s, old(in))
func huff0Compress4X(in []byte, s *huff0Scratch) (out []byte, reUsed bool, err error) {
	s.canRestore = false
	return nil, false, nil
}

//lean:trusted
//lean:requires s != nil && able(*s)
//lean:ensures s != nil && able(*s) && restored(*old(s), *s) && logs(*old(s), *s)
func (s *huff0Scratch) RestorePrevTable() bool { s.canRestore = false; return false }

//lean:trusted
//lean:requires s != nil && src != nil && able(*s) && able(*src)
//lean:ensures s != nil && src != nil && able(*s) && transferred(*old(s), *src, *s) && logs(*old(s), *s) && huffEqual(*old(src), *src)
func (s *huff0Scratch) TransferCTable(src *huff0Scratch) { s.canRestore = false }

// The next words are for the parts of a block.

// pushed says that new are the repeated offsets behind a sequence with the offset number v, if they were r. Without literals, ll0 is true.
// It is only so if v means an offset: 0 is one that the encoder doesn't know, and one less than that wraps around.
//
//lean:def new.data.size = 3 ∧ ((Zstd.Seq.offset v.toNat (if ll0 then 0 else 1) ⟨(r.data[0]!).toNat, (r.data[1]!).toNat, (r.data[2]!).toNat⟩).1 ≠ 0 → (⟨(new.data[0]!).toNat, (new.data[1]!).toNat, (new.data[2]!).toNat⟩ : Zstd.Seq.Prev) = (Zstd.Seq.offset v.toNat (if ll0 then 0 else 1) ⟨(r.data[0]!).toNat, (r.data[1]!).toNat, (r.data[2]!).toNat⟩).2)
func pushed(r [3]uint32, v uint32, ll0 bool, new [3]uint32) bool { return true }

// meant says that o is the offset that the number v means with the repeated offsets r.
//
//lean:def o.toNat = (Zstd.Seq.offset v.toNat (if ll0 then 0 else 1) ⟨(r.data[0]!).toNat, (r.data[1]!).toNat, (r.data[2]!).toNat⟩).1 ∨ (Zstd.Seq.offset v.toNat (if ll0 then 0 else 1) ⟨(r.data[0]!).toNat, (r.data[1]!).toNat, (r.data[2]!).toNat⟩).1 = 0 ∧ o.toNat = 2 ^ 32 - 1
func meant(r [3]uint32, v uint32, ll0 bool, o uint32) bool { return true }

// followed says that each sequence has an offset, from r on, and that its number has a code.
//
//lean:def (∃ lits x, Zstd.Written.resolve (seqs.data.toList.map fun s => ⟨s.litLen.toNat, s.matchLen.toNat + 3, s.offset.toNat⟩) ⟨(r.data[0]!).toNat, (r.data[1]!).toNat, (r.data[2]!).toNat⟩ lits = some x) ∧ Zstd.Written.Small (seqs.data.toList.map fun s => ⟨s.litLen.toNat, s.matchLen.toNat + 3, s.offset.toNat⟩)
func followed(seqs []seq, r [3]uint32) bool { return true }

// settled says that the first n sequences of new are those of old for a decoder with the repeated offsets d, where the match finder had c. Behind them these are c2 and d2.
//
//lean:def new.data.size = old.data.size ∧ (new.data.toList.take n.toInt.toNat).map (fun s => (⟨s.litLen.toNat, s.matchLen.toNat + 3, s.offset.toNat⟩ : Zstd.Written.Num)) = Zstd.Written.resolved ⟨(c.data[0]!).toNat, (c.data[1]!).toNat, (c.data[2]!).toNat⟩ ⟨(d.data[0]!).toNat, (d.data[1]!).toNat, (d.data[2]!).toNat⟩ ((old.data.toList.take n.toInt.toNat).map fun s => ⟨s.litLen.toNat, s.matchLen.toNat + 3, s.offset.toNat⟩) ∧ (⟨(c2.data[0]!).toNat, (c2.data[1]!).toNat, (c2.data[2]!).toNat⟩ : Zstd.Seq.Prev) = Zstd.Written.moves ⟨(c.data[0]!).toNat, (c.data[1]!).toNat, (c.data[2]!).toNat⟩ ((old.data.toList.take n.toInt.toNat).map fun s => ⟨s.litLen.toNat, s.matchLen.toNat + 3, s.offset.toNat⟩) ∧ (⟨(d2.data[0]!).toNat, (d2.data[1]!).toNat, (d2.data[2]!).toNat⟩ : Zstd.Seq.Prev) = Zstd.Written.moves ⟨(d.data[0]!).toNat, (d.data[1]!).toNat, (d.data[2]!).toNat⟩ ((new.data.toList.take n.toInt.toNat).map fun s => ⟨s.litLen.toNat, s.matchLen.toNat + 3, s.offset.toNat⟩) ∧ Zstd.Written.Small ((new.data.toList.take n.toInt.toNat).map fun s => ⟨s.litLen.toNat, s.matchLen.toNat + 3, s.offset.toNat⟩) ∧ ∀ k : Nat, n.toInt.toNat ≤ k → new.data[k]! = old.data[k]!
func settled(old, new []seq, n int, c, d, c2, d2 [3]uint32) bool { return true }

// noted says that the offsets of sp2 are those of sp1 and the number and the old offset of each of the first n sequences that new has with another one. The first sequence has the number first.
//
//lean:def ∃ t : List (Slice UInt32), sp2.offsets.data.toList = sp1.offsets.data.toList ++ t ∧ sp2 = { sp1 with offsets := sp2.offsets } ∧ (t.length ≤ n.toInt.toNat ∧ t.length ≤ old.data.size) ∧ (∀ x ∈ t, ∃ k : Nat, (k < n.toInt.toNat ∧ k < old.data.size) ∧ x.data.toList = [(UInt32.ofNat (first.toInt.toNat + k)), (old.data[k]!).offset]) ∧ ∀ k : Nat, k < n.toInt.toNat → new.data[k]! = old.data[k]! ∨ new.data[k]! = { old.data[k]! with offset := (new.data[k]!).offset } ∧ ∃ x ∈ t, x.data.toList = [(UInt32.ofNat (first.toInt.toNat + k)), (old.data[k]!).offset]
func noted(sp1, sp2 blockSplit, old, new []seq, first, n int) bool { return true }

// located says that litAt has the number of the first literal of each sequence, and then that of all literals.
//
//lean:def sp.litAt.data.size = seqs.data.size + 1 ∧ (∀ k : Nat, k < seqs.data.size → (sp.litAt.data[k]!).toInt = (((seqs.data.toList.take k).map (·.litLen.toNat)).sum : Nat)) ∧ (sp.litAt.data[seqs.data.size]!).toInt = lits.data.size ∧ (seqs.data.toList.map (·.litLen.toNat)).sum ≤ lits.data.size
func located(sp blockSplit, lits []byte, seqs []seq) bool { return true }

// locating is located for the first n sequences. All before number n have l literals.
//
//lean:def sp.litAt.data.size = n.toInt.toNat ∧ (∀ k : Nat, k < n.toInt.toNat → (sp.litAt.data[k]!).toInt = (((seqs.data.toList.take k).map (·.litLen.toNat)).sum : Nat)) ∧ l.toInt = (((seqs.data.toList.take n.toInt.toNat).map (·.litLen.toNat)).sum : Nat)
func locating(sp blockSplit, seqs []seq, n, l int) bool { return true }

// rising says that the cuts of sp2 are those of sp1 and numbers between a and e, each larger than the one before.
//
//lean:def ∃ t : List Int64, sp2.cuts.data.toList = sp1.cuts.data.toList ++ t ∧ sp2 = { sp1 with cuts := sp2.cuts } ∧ t.Pairwise (· < ·) ∧ ∀ x ∈ t, a < x ∧ x < e
func rising(sp1, sp2 blockSplit, a, e int) bool { return true }

// measured says that size is what the literals and the matches make, and that the sequences take no more literals than there are.
//
//lean:def size.toInt = lits.data.size + ((seqs.data.toList.map (·.matchLen.toNat + 3)).sum : Nat) ∧ (seqs.data.toList.map (·.litLen.toNat)).sum ≤ lits.data.size ∧ size.toInt ≤ 131072
func measured(seqs []seq, lits []byte, size int) bool { return true }

// parted says that the parts are the sequences, the literals and size bytes.
//
//lean:def Zstd.Written.Parted (sp.parts.data.toList.map fun p => (p.lits.toInt.toNat, p.seqs.toInt.toNat, p.size.toInt.toNat)) (seqs.data.toList.map fun s => ⟨s.litLen.toNat, s.matchLen.toNat + 3, s.offset.toNat⟩) lits.data.size size.toInt.toNat ∧ ∀ p ∈ sp.parts.data.toList, 0 ≤ p.lits.toInt ∧ 0 ≤ p.seqs.toInt ∧ 0 ≤ p.size.toInt
func parted(seqs []seq, lits []byte, size int, sp blockSplit) bool { return true }

// parting says that parts are the first a sequences, with their lits literals, and size bytes: whatever parts the other sequences have, all of them are parts together.
//
//lean:def (∀ rest L S, Zstd.Written.Parted rest ((seqs.data.toList.drop a.toInt.toNat).map fun s => ⟨s.litLen.toNat, s.matchLen.toNat + 3, s.offset.toNat⟩) L S → Zstd.Written.Parted ((sp.parts.data.toList.map fun p => (p.lits.toInt.toNat, p.seqs.toInt.toNat, p.size.toInt.toNat)) ++ rest) (seqs.data.toList.map fun s => ⟨s.litLen.toNat, s.matchLen.toNat + 3, s.offset.toNat⟩) (lits.toInt.toNat + L) (size.toInt.toNat + S)) ∧ lits.toInt = (((seqs.data.toList.take a.toInt.toNat).map (·.litLen.toNat)).sum : Nat) ∧ size.toInt = lits.toInt + (((seqs.data.toList.take a.toInt.toNat).map (·.matchLen.toNat + 3)).sum : Nat) ∧ (sp.parts.data.size : Int) ≤ a.toInt ∧ ∀ p ∈ sp.parts.data.toList, 0 ≤ p.lits.toInt ∧ 0 ≤ p.seqs.toInt ∧ 0 ≤ p.size.toInt
func parting(seqs []seq, a, lits, size int, sp blockSplit) bool { return true }

// behindCut says that the cuts from number i on are behind a and before the end, each larger than the one before.
//
//lean:def ∀ k : Nat, i.toInt.toNat ≤ k → k < cuts.data.size → a < cuts.data[k]! ∧ (cuts.data[k]!).toInt < seqs.data.size ∧ ∀ j : Nat, k < j → j < cuts.data.size → cuts.data[k]! < cuts.data[j]!
func behindCut(cuts []int, i, a int, seqs []seq) bool { return true }

// adding says that q has the literals and the number of the sequences from a to c, and their size with the matches of the first k.
//
//lean:def q.lits = sp.litAt.data[c.toInt.toNat]! - sp.litAt.data[a.toInt.toNat]! ∧ q.seqs = c - a ∧ q.size.toInt = q.lits.toInt + 3 * (c.toInt - a.toInt) + ((((seqs.data.toList.drop a.toInt.toNat).take k.toInt.toNat).map (·.matchLen.toNat)).sum : Nat)
func adding(seqs []seq, a, c, k int, sp blockSplit, q blockPart) bool { return true }

// ongoing says that new is old and the first parts, which have s sequences, m literals and n bytes. The repeated offsets were p, and are c for the match finder and q for the decoder.
//
//lean:def ∃ out, (new.data.toList.map (·.toNat)) = (old.data.toList.map (·.toNat)) ++ out ∧ Zstd.Written.Going ⟨(pk% d).held, dict.map fun s => (pk% s).held, (fun | .ll => if ll0.useRLE = true ∨ ll0.symbolLen = 0 then none else some (.fse ll0.actualTableLog.toNat ((ll0.norm.data.toList.map (·.toInt)).take ll0.symbolLen.toNat)) | .off => if of0.useRLE = true ∨ of0.symbolLen = 0 then none else some (.fse of0.actualTableLog.toNat ((of0.norm.data.toList.map (·.toInt)).take of0.symbolLen.toNat)) | .ml => if ml0.useRLE = true ∨ ml0.symbolLen = 0 then none else some (.fse ml0.actualTableLog.toNat ((ml0.norm.data.toList.map (·.toInt)).take ml0.symbolLen.toNat)))⟩ ⟨(pk% e).held, if used then none else dict.map fun s => (pk% s).held, (fun | .ll => if ll1.useRLE = true ∨ ll1.symbolLen = 0 then none else some (.fse ll1.actualTableLog.toNat ((ll1.norm.data.toList.map (·.toInt)).take ll1.symbolLen.toNat)) | .off => if of1.useRLE = true ∨ of1.symbolLen = 0 then none else some (.fse of1.actualTableLog.toNat ((of1.norm.data.toList.map (·.toInt)).take of1.symbolLen.toNat)) | .ml => if ml1.useRLE = true ∨ ml1.symbolLen = 0 then none else some (.fse ml1.actualTableLog.toNat ((ml1.norm.data.toList.map (·.toInt)).take ml1.symbolLen.toNat)))⟩ ⟨(p.data[0]!).toNat, (p.data[1]!).toNat, (p.data[2]!).toNat⟩ ⟨(c.data[0]!).toNat, (c.data[1]!).toNat, (c.data[2]!).toNat⟩ ⟨(q.data[0]!).toNat, (q.data[1]!).toNat, (q.data[2]!).toNat⟩ (seqs.data.toList.map fun s => ⟨s.litLen.toNat, s.matchLen.toNat + 3, s.offset.toNat⟩) (literals.data.toList.map (·.toNat)) (org.data.toList.map (·.toNat)) s.toInt.toNat m.toInt.toNat n.toInt.toNat out
func ongoing(d huff0Scratch, dict *huff0Scratch, e huff0Scratch, used bool, ll0, of0, ml0, ll1, of1, ml1 fseEncoder, p, c, q [3]uint32, org, literals []byte, seqs []seq, s, m, n int, old, new []byte) bool {
	return true
}

// completed says that new is old and all parts.
//
//lean:def ∃ out, (new.data.toList.map (·.toNat)) = (old.data.toList.map (·.toNat)) ++ out ∧ Zstd.Written.Finished last ⟨(pk% d).held, dict.map fun s => (pk% s).held, (fun | .ll => if ll0.useRLE = true ∨ ll0.symbolLen = 0 then none else some (.fse ll0.actualTableLog.toNat ((ll0.norm.data.toList.map (·.toInt)).take ll0.symbolLen.toNat)) | .off => if of0.useRLE = true ∨ of0.symbolLen = 0 then none else some (.fse of0.actualTableLog.toNat ((of0.norm.data.toList.map (·.toInt)).take of0.symbolLen.toNat)) | .ml => if ml0.useRLE = true ∨ ml0.symbolLen = 0 then none else some (.fse ml0.actualTableLog.toNat ((ml0.norm.data.toList.map (·.toInt)).take ml0.symbolLen.toNat)))⟩ ⟨(pk% e).held, if used then none else dict.map fun s => (pk% s).held, (fun | .ll => if ll1.useRLE = true ∨ ll1.symbolLen = 0 then none else some (.fse ll1.actualTableLog.toNat ((ll1.norm.data.toList.map (·.toInt)).take ll1.symbolLen.toNat)) | .off => if of1.useRLE = true ∨ of1.symbolLen = 0 then none else some (.fse of1.actualTableLog.toNat ((of1.norm.data.toList.map (·.toInt)).take of1.symbolLen.toNat)) | .ml => if ml1.useRLE = true ∨ ml1.symbolLen = 0 then none else some (.fse ml1.actualTableLog.toNat ((ml1.norm.data.toList.map (·.toInt)).take ml1.symbolLen.toNat)))⟩ ⟨(p.data[0]!).toNat, (p.data[1]!).toNat, (p.data[2]!).toNat⟩ (seqs.data.toList.map fun s => ⟨s.litLen.toNat, s.matchLen.toNat + 3, s.offset.toNat⟩) (literals.data.toList.map (·.toNat)) (org.data.toList.map (·.toNat)) out
func completed(last bool, d huff0Scratch, dict *huff0Scratch, e huff0Scratch, used bool, ll0, of0, ml0, ll1, of1, ml1 fseEncoder, p [3]uint32, org, literals []byte, seqs []seq, old, new []byte) bool {
	return true
}

// leftover says that the parts from number i on are what is behind s sequences, m literals and n bytes.
//
//lean:def Zstd.Written.Parted ((sp.parts.data.toList.drop i.toInt.toNat).map fun p => (p.lits.toInt.toNat, p.seqs.toInt.toNat, p.size.toInt.toNat)) ((seqs.data.toList.map fun s => ⟨s.litLen.toNat, s.matchLen.toNat + 3, s.offset.toNat⟩).drop s.toInt.toNat) (literals.data.size - m.toInt.toNat) (org.data.size - n.toInt.toNat) ∧ (∀ p ∈ sp.parts.data.toList, 0 ≤ p.lits.toInt ∧ 0 ≤ p.seqs.toInt ∧ 0 ≤ p.size.toInt) ∧ 0 ≤ s.toInt ∧ s.toInt ≤ seqs.data.size ∧ 0 ≤ m.toInt ∧ m.toInt ≤ literals.data.size ∧ 0 ≤ n.toInt ∧ n.toInt ≤ org.data.size
func leftover(sp blockSplit, i int, org, literals []byte, seqs []seq, s, m, n int) bool { return true }

// rewritten says that the first n sequences of new can have other offsets than those of old, and that sp has the old ones. The codes can be others too.
//
//lean:def sp = { sp0 with offsets := sp.offsets } ∧ new.data.size = old.data.size ∧ (sp.offsets.data.size ≤ n.toInt.toNat ∧ sp.offsets.data.size ≤ old.data.size) ∧ (∀ x ∈ sp.offsets.data.toList, ∃ k : Nat, k < n.toInt.toNat ∧ k < old.data.size ∧ x.data.toList = [(UInt32.ofNat k), (old.data[k]!).offset]) ∧ ∀ k : Nat, k < old.data.size → new.data[k]! = { old.data[k]! with offset := (new.data[k]!).offset, llCode := (new.data[k]!).llCode, mlCode := (new.data[k]!).mlCode, ofCode := (new.data[k]!).ofCode } ∧ ((new.data[k]!).offset = (old.data[k]!).offset ∨ k < n.toInt.toNat ∧ ∃ x ∈ sp.offsets.data.toList, x.data.toList = [(UInt32.ofNat k), (old.data[k]!).offset])
func rewritten(sp0, sp blockSplit, old, new []seq, n int) bool { return true }

// emptied says that sp is sp0 without its offsets.
//
//lean:def sp = { sp0 with offsets := sp.offsets } ∧ sp.offsets.data.size = 0
func emptied(sp0, sp blockSplit) bool { return true }

// within says that sp has only offsets of these sequences.
//
//lean:def ∀ k : Nat, k < sp.offsets.data.size → (sp.offsets.data[k]!).data.size = 2 ∧ ((sp.offsets.data[k]!).data[0]!).toNat < seqs.data.size
func within(sp blockSplit, seqs []seq) bool { return true }

// putBack says that new is old, with the first i of the offsets of sp.
//
//lean:def new.data.size = old.data.size ∧ ∀ k : Nat, k < old.data.size → (∃ j : Nat, j < i.toInt.toNat ∧ j < sp.offsets.data.size ∧ ((sp.offsets.data[j]!).data[0]!).toNat = k ∧ new.data[k]! = { old.data[k]! with offset := (sp.offsets.data[j]!).data[1]! }) ∨ (∀ j : Nat, j < i.toInt.toNat → j < sp.offsets.data.size → ((sp.offsets.data[j]!).data[0]!).toNat ≠ k) ∧ new.data[k]! = old.data[k]!
func putBack(sp blockSplit, old, new []seq, i int) bool { return true }

// saved says that the encoders have the tables that k has.
//
//lean:def (pk% k.litPrev).held.prev = (pk% s).held.prev ∧ k.reuse = s.Reuse ∧ k.llPrev = ll ∧ k.ofPrev = of ∧ k.mlPrev = ml
func saved(k splitSaved, s huff0Scratch, ll, of, ml fseEncoder) bool { return true }

// framed says that new is old and the header of a frame with what f says. Without a single segment, the size is only there from 256 on.
//
//lean:def ∃ head, (new.data.toList.map (·.toNat)) = (old.data.toList.map (·.toNat)) ++ head ∧ Zstd.Written.Heads ⟨if f.SingleSegment then f.ContentSize.toNat else f.WindowSize.toNat, if f.SingleSegment = false ∧ f.ContentSize.toNat < 256 then none else some f.ContentSize.toNat, f.DictID.toNat, f.Checksum⟩ head
func framed(f frameHeader, old, new []byte) bool { return true }

// windowed says that w is a power of two from 2^10 to 2^31.
//
//lean:def ∃ k : Nat, 10 ≤ k ∧ k ≤ 31 ∧ w.toNat = 2 ^ k
func windowed(w uint32) bool { return true }

// between says where the encoder is between two blocks: new is old and those of all without rest, and it is right about each decoder that has read them.
//
//lean:def ∃ done blocks, (new.data.toList.map (·.toNat)) = (old.data.toList.map (·.toNat)) ++ blocks ∧ (all.data.toList.map (·.toNat)) = done ++ (rest.data.toList.map (·.toNat)) ∧ Zstd.Written.Between (d.map fun d => (⟨d.litEnc.map fun s => (pk% s).held, (fun | .ll => d.llEnc.bind fun e => (if e.useRLE = true ∨ e.symbolLen = 0 then none else some (.fse e.actualTableLog.toNat ((e.norm.data.toList.map (·.toInt)).take e.symbolLen.toNat))) | .off => d.ofEnc.bind fun e => (if e.useRLE = true ∨ e.symbolLen = 0 then none else some (.fse e.actualTableLog.toNat ((e.norm.data.toList.map (·.toInt)).take e.symbolLen.toNat))) | .ml => d.mlEnc.bind fun e => (if e.useRLE = true ∨ e.symbolLen = 0 then none else some (.fse e.actualTableLog.toNat ((e.norm.data.toList.map (·.toInt)).take e.symbolLen.toNat)))), ⟨(d.offsets.data[0]!).toInt.toNat, (d.offsets.data[1]!).toInt.toNat, (d.offsets.data[2]!).toInt.toNat⟩, (d.content.data.toList.map (·.toNat))⟩ : Zstd.Written.FromDict)) window.toInt.toNat (rest.data.size = 0) blocks done ⟨(pk% e).held, dict.map fun s => (pk% s).held, (fun | .ll => (if ll.useRLE = true ∨ ll.symbolLen = 0 then none else some (.fse ll.actualTableLog.toNat ((ll.norm.data.toList.map (·.toInt)).take ll.symbolLen.toNat))) | .off => (if of.useRLE = true ∨ of.symbolLen = 0 then none else some (.fse of.actualTableLog.toNat ((of.norm.data.toList.map (·.toInt)).take of.symbolLen.toNat))) | .ml => (if ml.useRLE = true ∨ ml.symbolLen = 0 then none else some (.fse ml.actualTableLog.toNat ((ml.norm.data.toList.map (·.toInt)).take ml.symbolLen.toNat))))⟩
func between(d *dict, window int, all, rest, old, new []byte, e huff0Scratch, dict *huff0Scratch, ll, of, ml fseEncoder) bool {
	return true
}

// skipped says that new is old, and a skippable frame if n is not 0.
//
//lean:def ∃ skip, (new.data.toList.map (·.toNat)) = (old.data.toList.map (·.toNat)) ++ skip ∧ (skip = [] ∨ Zstd.Written.Skippable skip)
func skipped(old, new []byte) bool { return true }

// joined says that new is old and the four bytes of the checksum of data.
//
//lean:def (new.data.toList.map (·.toNat)) = (old.data.toList.map (·.toNat)) ++ Zstd.Written.le 4 (Zstd.Written.sum64 (data.data.toList.map (·.toNat)))
func joined(old, new, data []byte) bool { return true }

// seeded says that d has the table of s, or none.
//
//lean:def (if d.useRLE = true ∨ d.symbolLen = 0 then none else some (Zstd.Written.Kept.fse d.actualTableLog.toNat ((d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat))) = s.bind fun e => (if e.useRLE = true ∨ e.symbolLen = 0 then none else some (Zstd.Written.Kept.fse e.actualTableLog.toNat ((e.norm.data.toList.map (·.toInt)).take e.symbolLen.toNat)))
func seeded(d fseEncoder, s *fseEncoder) bool { return true }

// taken says that the first n of a are in b.
//
//lean:def ∀ k : Nat, (k : Int) < n.toInt → b.data[k]! = a.data[k]!
func taken(a, b []symbolTransform, n int) bool { return true }

// begun says that the encoder is right about each decoder that begins with d.
//
//lean:def ∀ a, Zstd.Written.Starts (d.map fun d => (⟨d.litEnc.map fun s => (pk% s).held, (fun | .ll => d.llEnc.bind fun e => (if e.useRLE = true ∨ e.symbolLen = 0 then none else some (.fse e.actualTableLog.toNat ((e.norm.data.toList.map (·.toInt)).take e.symbolLen.toNat))) | .off => d.ofEnc.bind fun e => (if e.useRLE = true ∨ e.symbolLen = 0 then none else some (.fse e.actualTableLog.toNat ((e.norm.data.toList.map (·.toInt)).take e.symbolLen.toNat))) | .ml => d.mlEnc.bind fun e => (if e.useRLE = true ∨ e.symbolLen = 0 then none else some (.fse e.actualTableLog.toNat ((e.norm.data.toList.map (·.toInt)).take e.symbolLen.toNat)))), ⟨(d.offsets.data[0]!).toInt.toNat, (d.offsets.data[1]!).toInt.toNat, (d.offsets.data[2]!).toInt.toNat⟩, (d.content.data.toList.map (·.toNat))⟩ : Zstd.Written.FromDict)) a → Zstd.Written.Thinks.Right ⟨(pk% e).held, dict.map fun s => (pk% s).held, (fun | .ll => (if ll.useRLE = true ∨ ll.symbolLen = 0 then none else some (.fse ll.actualTableLog.toNat ((ll.norm.data.toList.map (·.toInt)).take ll.symbolLen.toNat))) | .off => (if of.useRLE = true ∨ of.symbolLen = 0 then none else some (.fse of.actualTableLog.toNat ((of.norm.data.toList.map (·.toInt)).take of.symbolLen.toNat))) | .ml => (if ml.useRLE = true ∨ ml.symbolLen = 0 then none else some (.fse ml.actualTableLog.toNat ((ml.norm.data.toList.map (·.toInt)).take ml.symbolLen.toNat))))⟩ a.keeps
func begun(d *dict, e huff0Scratch, dict *huff0Scratch, ll, of, ml fseEncoder) bool { return true }

// spans says that w is the window that asked says.
//
//lean:def w.toInt = ((if n.toInt.toNat < most.toInt.toNat then max 1024 (2 ^ (Nat.log2 n.toInt.toNat + 1)) else most.toInt.toNat : Nat) : Int) ∧ ∃ k : Nat, 10 ≤ k ∧ k ≤ 30 ∧ w.toInt = 2 ^ k
func spans(most int32, n int64, w int32) bool { return true }

// blocks says that new is old and all blocks of a frame for src.
//
//lean:def ∃ out, (new.data.toList.map (·.toNat)) = (old.data.toList.map (·.toNat)) ++ out ∧ ∀ a, Zstd.Written.Starts (d.map fun d => (⟨d.litEnc.map fun s => (pk% s).held, (fun | .ll => d.llEnc.bind fun e => (if e.useRLE = true ∨ e.symbolLen = 0 then none else some (.fse e.actualTableLog.toNat ((e.norm.data.toList.map (·.toInt)).take e.symbolLen.toNat))) | .off => d.ofEnc.bind fun e => (if e.useRLE = true ∨ e.symbolLen = 0 then none else some (.fse e.actualTableLog.toNat ((e.norm.data.toList.map (·.toInt)).take e.symbolLen.toNat))) | .ml => d.mlEnc.bind fun e => (if e.useRLE = true ∨ e.symbolLen = 0 then none else some (.fse e.actualTableLog.toNat ((e.norm.data.toList.map (·.toInt)).take e.symbolLen.toNat)))), ⟨(d.offsets.data[0]!).toInt.toNat, (d.offsets.data[1]!).toInt.toNat, (d.offsets.data[2]!).toInt.toNat⟩, (d.content.data.toList.map (·.toNat))⟩ : Zstd.Written.FromDict)) a → ∃ b, Zstd.Written.Steps window.toInt.toNat a.hist.length true a out b ∧ b.hist = a.hist ++ (src.data.toList.map (·.toNat))
func blocks(d *dict, window int, src, old, new []byte) bool { return true }

// probable says that d has probabilities that part t can have.
//
//lean:def d.norm.data.size = 256 ∧ d.symbolLen.toNat ≤ Zstd.Dec.codes (Zstd.Dec.part t.toNat) ∧ d.actualTableLog.toNat ≤ (if Zstd.Dec.part t.toNat = .off then 8 else 9) ∧ Zstd.Fse.Valid d.actualTableLog.toNat ((d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat)
func probable(t tableIndex, d decoded) bool { return true }

// usual says that d has the probabilities of Predefined_Mode.
//
//lean:def (d.actualTableLog.toNat, (d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat) = Zstd.Dec.default' (Zstd.Dec.part t.toNat)
func usual(t tableIndex, d decoded) bool { return true }

// builtin says that e has the table of Predefined_Mode for part t.
//
//lean:def standard (Int64.ofNat t.toNat) e
func builtin(t tableIndex, e fseEncoder) bool { return true }

// suited says that e has the table of part t for a decoder.
//
//lean:def e.norm.data.size = 256 ∧ good (Int64.ofNat t.toNat) e
func suited(t tableIndex, e fseEncoder) bool { return true }

// carried says that e is for the probabilities of d.
//
//lean:def e.norm = d.norm ∧ e.symbolLen = d.symbolLen ∧ e.actualTableLog = d.actualTableLog
func carried(d decoded, e fseEncoder) bool { return true }

// inside says that b is within its bytes.
//
//lean:def 0 ≤ b.off.toInt ∧ b.off.toInt ≤ b.b.data.size
func inside(b byteReader) bool { return true }

// unseen says that rest is what b has not read.
//
//lean:def rest.data.toList = b.b.data.toList.drop b.off.toInt.toNat
func unseen(b byteReader, rest []byte) bool { return true }

// ahead says that off1 is n behind off0.
//
//lean:def off1.toInt = off0.toInt + n.toNat
func ahead(off0, off1 int, n uint) bool { return true }

// word says that v are the four bytes at off.
//
//lean:def Zstd.Written.le 4 v.toNat = ((buf.data.toList.map (·.toNat)).drop off.toInt.toNat).take 4
func word(buf []byte, off int, v uint32) bool { return true }

// tabled says that the bytes in begin with a Huffman table, that s has it for the next block, and that remain is behind it.
//
//lean:def ∃ ws L, Zstd.Huff.Taken (in_.data.toList.map (·.toNat)) ws (remain.data.toList.map (·.toNat)) ∧ Zstd.Huff.Whole L ws ∧ (pk% s).held.prev.lens = ws.map (Zstd.Written.length L) ∧ (pk% s).held.prev.L = L
func tabled(in_ []byte, s huff0Scratch, remain []byte) bool { return true }

// got says that the bytes from off0 to off are a table with the probabilities of s.
//
//lean:def Zstd.Input.Read ((buf.data.toList.map (·.toNat)).drop off0.toInt.toNat) s.actualTableLog.toNat ((s.norm.data.toList.map (·.toInt)).take s.symbolLen.toNat) (off.toInt.toNat - off0.toInt.toNat)
func got(buf []byte, off0 int, s decoded, off int) bool { return true }

// huff0ReadTable stands for huff0's ReadTable. encgo/dictcall.lean proves the contract from the one in huffgo.
//
//lean:trusted
//lean:requires s == nil && len(in) < 1<<48
//lean:ensures err == nil ==> s2 != nil && huffReady(*s2) && tabled(in, *s2, remain)
func huff0ReadTable(in []byte, s *huff0Scratch) (s2 *huff0Scratch, remain []byte, err error) {
	return nil, nil, nil
}

// readNCount stands for zstd's, which also builds the table of a decoder. encgo/dictcall.lean proves the contract from the one in zstdgo.
//
//lean:trusted
//lean:requires s != nil && len(s.norm) == 256 && b != nil && inside(*b) && len(b.b) < 1<<62 && t <= 2
//lean:ensures result == nil ==> s != nil && b != nil && eq(old(b).b, b.b)
//lean:ensures result == nil ==> len(s.norm) == 256 && inside(*b) && old(b.off) <= b.off && probable(t, *s) && got(old(b).b, old(b.off), *s, b.off)
func (s *decoded) readNCount(b *byteReader, t tableIndex) error {
	s.norm[0], s.symbolLen, s.actualTableLog = 0, 0, 0
	b.off = 0
	return nil
}
