// What only the proofs need: nobody has to trust a word of it.
//
//lean:import Bridge.Spec
//lean:import Bridge.InputFacts
package zstdgo

// asmOk is what the assembly asks for: Vars.Ok of the assembly proofs.
//
//lean:def (⟨d.dt.data.toList.map (·.toNat), d.symbolLen.toNat, d.actualTableLog.toNat, d.maxBits.toNat, d.stateTable.data.toList.map (·.toNat), d.norm.data.toList.map (·.toInt), d.preDefined.toNat⟩ : Zstd.Fse.Vars).Ok (ext.data.toList.map (·.toNat))
func asmOk(d fseDecoder, ext symbolExt) bool { return true }

// asmBuilt is what the assembly promises: Vars.Built, with the result 0.
//
//lean:def (⟨d.dt.data.toList.map (·.toNat), d.symbolLen.toNat, d.actualTableLog.toNat, d.maxBits.toNat, d.stateTable.data.toList.map (·.toNat), d.norm.data.toList.map (·.toInt), d.preDefined.toNat⟩ : Zstd.Fse.Vars).Built (⟨e.dt.data.toList.map (·.toNat), e.symbolLen.toNat, e.actualTableLog.toNat, e.maxBits.toNat, e.stateTable.data.toList.map (·.toNat), e.norm.data.toList.map (·.toInt), e.preDefined.toNat⟩ : Zstd.Fse.Vars) (ext.data.toList.map (·.toNat)) (ext.data.toList.map (·.toNat)) 0
func asmBuilt(d, e fseDecoder, ext symbolExt) bool { return true }

// table says that the table is the one of RFC 8878, 4.1.1, for the probabilities in d.
//
//lean:def ∀ u, u < 2 ^ d.actualTableLog.toNat → (d.dt.data.toList.map (·.toNat)).getD u 0 = Zstd.Fse.cellWord ((ext.data.toList.map (·.toNat)).getD (Zstd.Fse.cell d.actualTableLog.toNat (⟨d.dt.data.toList.map (·.toNat), d.symbolLen.toNat, d.actualTableLog.toNat, d.maxBits.toNat, d.stateTable.data.toList.map (·.toNat), d.norm.data.toList.map (·.toInt), d.preDefined.toNat⟩ : Zstd.Fse.Vars).probs u).sym 0) (Zstd.Fse.cell d.actualTableLog.toNat (⟨d.dt.data.toList.map (·.toNat), d.symbolLen.toNat, d.actualTableLog.toNat, d.maxBits.toNat, d.stateTable.data.toList.map (·.toNat), d.norm.data.toList.map (·.toInt), d.preDefined.toNat⟩ : Zstd.Fse.Vars).probs u)
func table(d fseDecoder, ext symbolExt) bool { return true }

// most says that maxBits is the number of extra bits of the last symbol.
//
//lean:def 0 < d.symbolLen.toNat → d.maxBits.toNat = (ext.data.toList.map (·.toNat)).getD (d.symbolLen.toNat - 1) 0 / 256 % 256
func most(d fseDecoder, ext symbolExt) bool { return true }

// kept says that e has the probabilities of d.
//
//lean:def e.symbolLen = d.symbolLen ∧ e.actualTableLog = d.actualTableLog ∧ e.norm.data.toList.map (·.toInt) = d.norm.data.toList.map (·.toInt)
func kept(d, e fseDecoder) bool { return true }

// known says that the first n symbols are codes of the table t.
//
//lean:def n.toNat ≤ Zstd.Dec.codes (Zstd.Dec.part t.toNat)
func known(t tableIndex, n uint16) bool { return true }

// allowed says that the format allows a table t with this log: RFC 8878, 3.1.1.3.2.1, has at most 8 for offsets, and 9 for the others.
//
//lean:def log.toNat ≤ if Zstd.Dec.part t.toNat = .off then 8 else 9
func allowed(t tableIndex, log uint8) bool { return true }

// fillDtable stands for zstd's, which calls buildDtable_asm. Bridge/Contracts.lean proves the contract.
//
//lean:trusted
//lean:requires s != nil && ext != nil && len(s.dt) == 512 && len(s.norm) == 256 && full(*ext) && asmOk(*s, *ext)
//lean:ensures s != nil && result == nil && asmBuilt(*old(s), *s, *ext)
func (s *fseDecoder) fillDtable(ext *symbolExt) error {
	s.dt[0] = ext[0]
	s.stateTable[0] = 0
	return nil
}

// valid is what buildDtable_asm needs: Zstd.Fse.Valid in the assembly proofs.
//
//lean:def 5 ≤ log.toNat ∧ log.toNat ≤ 9 ∧ n.toNat ≤ 256 ∧ norm.data.size = 256 ∧ (∀ p ∈ norm.data.toList.take n.toNat, -1 ≤ p.toInt) ∧ ((norm.data.toList.take n.toNat).map fun p => if p.toInt = -1 then 1 else p.toInt.toNat).sum = 2 ^ log.toNat
func valid(norm [maxSymbolValue + 1]int16, n uint16, log uint8) bool { return true }

// filled says that the first n probabilities add up to total.
//
//lean:def norm.data.size = 256 ∧ n.toNat ≤ 256 ∧ (∀ p ∈ norm.data.toList.take n.toNat, -1 ≤ p.toInt) ∧ (((norm.data.toList.take n.toNat).map fun p => if p.toInt = -1 then 1 else p.toInt.toNat).sum : Int) = total.toInt
func filled(norm [maxSymbolValue + 1]int16, n uint16, total int32) bool { return true }

// width says that threshold is a power of two, and nbBits its number of bits.
//
//lean:def 1 ≤ nbBits.toNat ∧ nbBits.toNat ≤ 10 ∧ threshold.toInt = 2 ^ (nbBits.toNat - 1)
func width(threshold int32, nbBits uint) bool { return threshold == 1<<(nbBits-1) }

// threes says that the loop has taken k pairs of ones from bitStream.
//
//lean:def ∃ k, n.toNat = n0.toNat + 3 * k ∧ count.toNat = count0.toNat + 2 * k ∧ bits.toNat * 4 ^ k + (4 ^ k - 1) = bits0.toNat
func threes(n0, n uint16, count0, count uint, bits0, bits uint32) bool { return true }

// run says that the loop over pairs of ones has added what it took from bits to n and count.
// Before it, n was at most 2000, count at most 7 or the reader near its end, and the low 16 bits not all ones.
//
//lean:def ∃ (n0 : UInt16) (count0 : UInt64) (bits0 : UInt32), threes n0 n count0 count bits0 bits ∧ ¬ (bits0 &&& 65535 = 65535) ∧ charnum.toNat ≤ n0.toNat ∧ n0.toNat ≤ 2000 ∧ (count0.toNat ≤ 7 ∨ (buf.data.size : Int) - off.toInt ≤ 5) ∧ count0.toNat ≤ 7 + 48 * charnum.toNat + 16 * n0.toNat
func run(charnum, n uint16, count uint, bits uint32, buf []byte, off int) bool { return true }

// moved is to == from+n. A contract cannot compare an int with a uint.
//
//lean:def to_.toInt = from_.toInt + n.toNat
func moved(from_, to_ int, n uint) bool { return to_ == from_+int(n) }

// word says that x is the 4 bytes from off on.
//
//lean:def x.toNat = Zstd.Huff.stream (buf.data.toList.map (·.toNat)) / 2 ^ (8 * off.toInt.toNat) % 2 ^ 32
func word(buf []byte, off int, x uint32) bool { return true }

// window says that bits is what those 4 bytes have from bit count on, if at least a byte follows.
//
//lean:def 8 * off.toInt.toNat + count.toNat + 8 ≤ 8 * buf.data.size → bits.toNat = Zstd.Huff.stream (buf.data.toList.map (·.toNat)) / 2 ^ (8 * off.toInt.toNat) % 2 ^ 32 / 2 ^ count.toNat
func window(buf []byte, off int, count uint, bits uint32) bool { return true }

// follows says that the input from off0 on begins with a table exactly if that begins with the first charnum probabilities of s and then zeros up to n,
// and its rest is what the input has from bit count of the byte off on.
//
//lean:def Zstd.Input.Follows (Zstd.Huff.stream (buf.data.toList.map (·.toNat))) (8 * buf.data.size - 8) s.actualTableLog.toNat (8 * off0.toInt.toNat + 4) ((s.norm.data.toList.map (·.toInt)).take charnum.toNat ++ List.replicate (n.toNat - charnum.toNat) 0) remaining.toInt.toNat (8 * off.toInt.toNat + count.toNat) previous0 ∧ Zstd.Huff.stream (buf.data.toList.map (·.toNat)) / 2 ^ (8 * off0.toInt.toNat) % 16 = s.actualTableLog.toNat - 5 ∧ total.toInt + remaining.toInt = 2 ^ s.actualTableLog.toNat + 1 ∧ (previous0 = true → 1 < remaining.toInt) ∧ 8 * off0.toInt.toNat + 4 ≤ 8 * off.toInt.toNat + count.toNat
func follows(buf []byte, off0 int, s fseDecoder, charnum, n uint16, total, remaining int32, previous0 bool, off int, count uint) bool {
	return true
}

// taken says all that holds when one more probability is read, for the code after that: its proofs then need not look back at the paths to here.
//
//lean:def (0 ≤ b.off.toInt ∧ 4 ≤ (b.b.data.size : Int) - b.off.toInt ∧ (b.b.data.size : Int) < 4611686018427387904) ∧ ((5 ≤ (s.actualTableLog.toNat : Int) ∧ (s.actualTableLog.toNat : Int) ≤ 9) ∧ (s.norm.data.size : Int) = 256 ∧ (s.dt.data.size : Int) = 512 ∧ allowed t s.actualTableLog) ∧ filled s.norm charnum total ∧ width threshold nbBits ∧ (1 ≤ remaining.toInt ∧ remaining.toInt < 2 * threshold.toInt ∧ 0 ≤ total.toInt ∧ total.toInt + remaining.toInt ≤ 513) ∧ ((count.toNat : Int) ≤ 17 ∨ (b.b.data.size : Int) - b.off.toInt ≤ 6) ∧ (count.toNat : Int) ≤ 7 + 64 * (charnum.toNat : Int) ∧ same buf b.b ∧ follows buf off0 s charnum charnum total remaining previous0 b.off count
func taken(t tableIndex, buf []byte, off0 int, s fseDecoder, b byteReader, threshold int32, nbBits uint, charnum uint16, total, remaining int32, previous0 bool, count uint) bool {
	return true
}

// packed says that r has the four parts.
//
//lean:def r.toNat = n.toNat + 256 * a.toNat + 65536 * s.toNat + 4294967296 * b.toNat
func packed(r decSymbol, n, a uint8, s uint16, b uint32) bool { return true }

// meant says that r is the word of symbol c, without a next state.
//
//lean:def r.toNat = 256 * (t.data[c.toNat]!).addBits.toNat + 4294967296 * (t.data[c.toNat]!).baseLine.toNat
func meant(t []baseOffset, c uint8, r decSymbol) bool { return true }

// only says that r is the only state of d.
//
//lean:def d.actualTableLog = 0 ∧ d.dt.data.size = 512 ∧ d.dt.data[0]! = r ∧ d.maxBits.toNat = r.toNat / 256 % 256
func only(d fseDecoder, r decSymbol) bool { return true }

// next says that base is what the numbers of the first n codes, from b on, leave.
//
//lean:def base.toNat = b.toNat + ((bits.data.toList.take n.toInt.toNat).map fun x => 2 ^ x.toNat).sum
func next(b uint32, bits []uint8, n int, base uint32) bool { return true }

// in31 says that the numbers of all codes fit in 31 bits.
//
//lean:def b.toNat + (bits.data.toList.map fun x => 2 ^ x.toNat).sum ≤ 2 ^ 31 ∧ ∀ x ∈ bits.data.toList, x.toNat ≤ 30
func in31(b uint32, bits []uint8) bool { return true }

// based says that the first n rows begin where the one before ends.
//
//lean:def ∀ j : Nat, j < n.toInt.toNat → (dst.data[j]!).addBits = bits.data[j]! ∧ (dst.data[j]!).baseLine.toNat = b.toNat + ((bits.data.toList.take j).map fun x => 2 ^ x.toNat).sum
func based(b uint32, bits []uint8, dst []baseOffset, n int) bool { return true }

// each says it of all rows.
//
//lean:def based b bits dst bits.len
func each(b uint32, bits []uint8, dst []baseOffset) bool { return true }

// plain says that the first n rows have no extra bits.
//
//lean:def ∀ j : Nat, j < n.toInt.toNat → (t.data[j]!).addBits = 0 ∧ (t.data[j]!).baseLine.toNat = j + from_.toNat
func plain(t []baseOffset, n int, from_ uint32) bool { return true }

// upto says that ext has the meaning of the first n codes.
//
//lean:def ∀ c r, c < n.toInt.toNat → Zstd.Dec.row (Zstd.Dec.part i.toNat) c = some r → Zstd.Dec.cell (Zstd.Dec.part i.toNat) ((ext.data.toList.map (·.toNat)).getD c 0) = ⟨0, 0, r.2, r.1⟩
func upto(i tableIndex, ext symbolExt, n int) bool { return true }
