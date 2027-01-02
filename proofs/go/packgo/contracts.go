// Package packgo is huff0's compress: it chooses between a new table and the one that the decoder has.
//
//lean:import TCB.Packed
package packgo

import "slices"

// ready says that d may be given to a call.
//
//lean:def (pk% d).Ready
func ready(d Scratch) bool { return true }

// packs says that out is a table and data, or data alone, for the codes that e then keeps.
//
//lean:def Zstd.Written.Packs four (pk% d).log (src.data.toList.map (·.toNat)) (pk% d).held (pk% e).held (.packed (out.data.toList.map (·.toNat)) (e.OutTable.data.toList.map (·.toNat)) (e.OutData.data.toList.map (·.toNat)) reused)
func packs(four bool, d, e Scratch, src, out []byte, reused bool) bool { return true }

// single says that all bytes of src are the same.
//
//lean:def Zstd.Written.Packs four (pk% d).log (src.data.toList.map (·.toNat)) (pk% d).held (pk% e).held .rle
func single(four bool, d, e Scratch, src []byte) bool { return true }

// hard says what is left if src is not written.
//
//lean:def Zstd.Written.Packs four (pk% d).log (src.data.toList.map (·.toNat)) (pk% d).held (pk% e).held .incompressible
func hard(four bool, d, e Scratch, src []byte) bool { return true }

// refuses says that the call is not taken.
//
//lean:def Zstd.Written.Packs four (pk% d).log (src.data.toList.map (·.toNat)) (pk% d).held (pk% e).held .refused
func refuses(four bool, d, e Scratch, src []byte) bool { return true }

// two says that src has two different bytes, and that its counts are in d.
//
//lean:def (pk% d).Two (src.data.toList.map (·.toNat))
func two(d Scratch, src []byte) bool { return true }

// coded says that cTable is a code that has every byte of src.
//
//lean:def Zstd.Written.Code (pk% d).cur.lens (pk% d).cur.vals (pk% d).cur.L ∧ (pk% d).cur.L ≤ 11 ∧ Zstd.Written.Known (pk% d).cur.lens (src.data.toList.map (·.toNat))
func coded(d Scratch, src []byte) bool { return true }

// eq says that a and b have the same bytes.
//
//lean:def a = b
func eq(a, b []byte) bool { return true }

// same says that d and e are the same.
//
//lean:def e = d
func same(d, e Scratch) bool { return true }

// logs says that TableLog is the same, or 11 if it was 0.
//
//lean:def e.TableLog = d.TableLog ∨ d.TableLog = 0 ∧ e.TableLog = 11
func logs(d, e Scratch) bool { return true }

// restored says that e is d with the table from before the last call.
//
//lean:def (pk% e).held = (pk% d).held.restored
func restored(d, e Scratch) bool { return true }

// transferred says that e is d with the table of s.
//
//lean:def (pk% e).held = (pk% d).held.transferred (pk% s).held
func transferred(d, s, e Scratch) bool { return true }

// holds says that a call may use prevTable.
//
//lean:def (pk% d).reuse ≠ .none ∧ (pk% d).prev.lens ≠ []
func holds(d Scratch) bool { return true }

// estTableSize estimates the size of a header. It is trusted to return, and to change nothing that the proof speaks of. Whatever it returns, the output is right.
//
//lean:trusted
//lean:requires s != nil && two(*s, in) && coded(*s, in)
//lean:ensures s != nil && same(*old(s), *s)
func (s *Scratch) estTableSize(in []byte) (int, error) { return 0, nil }

// minNewSize estimates the size of the output with a new table, and is trusted like estTableSize. Its table of logarithms is made with floating point, which go2lean does not have.
//
//lean:trusted
//lean:requires s != nil && len(s.count) == 256 && s.symbolLen <= 256 && 1 <= total && total <= BlockSizeMax
//lean:ensures s != nil && same(*old(s), *s)
func (s *Scratch) minNewSize(total int) int { return 0 }

// What follows stands in for code of the package: a cut in annotate.py puts it there. It must do what that code does.

// front is count[:n].
//
//lean:requires len(count) == 256 && n <= 256
//lean:ensures len(result) == int(n) && begins(count, result)
func front(count [256]uint32, n uint16) []uint32 { return slices.Clone(count[:n]) }
