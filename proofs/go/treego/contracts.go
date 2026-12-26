// Package treego is the part of huff0 that builds the code for a table.
//
//lean:import Bridge.TreeNode
//lean:import Bridge.CodeLoops
package treego

import "slices"

// counts is count[:n].
//
//lean:requires len(count) == 256 && n <= 256
//lean:ensures len(result) == int(n) && tells(count, result)
func counts(count [256]uint32, n uint16) []uint32 { return slices.Clone(count[:n]) }

// tells says that r is the beginning of count.
//
//lean:def ∀ k : Nat, k < r.data.size → r.data[k]! = count.data[k]!
func tells(count [256]uint32, r []uint32) bool { return true }

// room is memory for n nodes. In huff0 it can be old, so nothing says what is in it.
//
//lean:requires 0 <= n && n < 1<<40
//lean:ensures len(result) == n
func room(n int) []nodeElt { return make([]nodeElt, n) }

// at is the count of nodes[i], or of the barrier for -1.
//
//lean:requires -1 <= i && int(i) < len(nodes)
//lean:ensures peeks(nodes, barrier, i, result)
func at(nodes []nodeElt, barrier nodeElt, i int16) uint32 {
	if i < 0 {
		return barrier.count()
	}
	return nodes[i].count()
}

//lean:def r.toNat = if i.toInt < 0 then Zstd.Written.nCount b else Zstd.Written.cs a i.toInt.toNat
func peeks(a []nodeElt, b nodeElt, i int16, r uint32) bool { return true }

//lean:def r.toNat = Zstd.Written.nCount e
func isCount(e nodeElt, r uint32) bool { return true }

//lean:def r.toNat = Zstd.Written.nParent e
func isParent(e nodeElt, r uint16) bool { return true }

//lean:def r.toNat = Zstd.Written.nSym e
func isSymbol(e nodeElt, r byte) bool { return true }

//lean:def r.toNat = Zstd.Written.nBits e
func isBits(e nodeElt, r uint8) bool { return true }

// putCount says that v is e with the count c.
//
//lean:def Zstd.Written.nCount v = c.toNat ∧ Zstd.Written.nParent v = Zstd.Written.nParent e ∧ Zstd.Written.nSym v = Zstd.Written.nSym e ∧ Zstd.Written.nBits v = Zstd.Written.nBits e
func putCount(e, v nodeElt, c uint32) bool { return true }

// putParent says that v is e with the parent p.
//
//lean:def Zstd.Written.nCount v = Zstd.Written.nCount e ∧ (Zstd.Written.nParent v : Int) = p.toInt ∧ Zstd.Written.nSym v = Zstd.Written.nSym e ∧ Zstd.Written.nBits v = Zstd.Written.nBits e
func putParent(e, v nodeElt, p int16) bool { return true }

// putBits says that v is e with the length n.
//
//lean:def Zstd.Written.nCount v = Zstd.Written.nCount e ∧ Zstd.Written.nParent v = Zstd.Written.nParent e ∧ Zstd.Written.nSym v = Zstd.Written.nSym e ∧ Zstd.Written.nBits v = n.toNat
func putBits(e, v nodeElt, n uint8) bool { return true }

//lean:def Zstd.Written.nCount v = c.toNat ∧ Zstd.Written.nSym v = s.toNat
func isNode(v nodeElt, c uint32, s byte) bool { return true }

//lean:def n.toNat = Nat.log2 v.toNat
func isLog(v, n uint32) bool { return true }

// asked says what huff0 knows of the histogram when it builds a code: the last symbol is used and another one too, the counts add up to 1<<19 - 2 at most (more than a block has, because BuildCTable rounds up what it scales), and there are
// not more used symbols than codes of actualTableLog bits.
//
//lean:def d.count.data.size = 256 ∧ Zstd.Written.Asked (Zstd.Written.hist d.count) d.symbolLen.toNat d.actualTableLog.toNat
func asked(d Scratch) bool { return true }

// kept says that only the nodes of e can be others than those of d.
//
//lean:def e.count = d.count ∧ e.symbolLen = d.symbolLen ∧ e.actualTableLog = d.actualTableLog ∧ e.cTable = d.cTable
func kept(d, e Scratch) bool { return true }

// sorted says that the nodes are the symbols, highest count first.
//
//lean:def d.nodes.data.size = 512 ∧ Zstd.Written.Sorted (Zstd.Written.hist d.count) d.symbolLen.toNat (Zstd.Written.cs d.nodes) (Zstd.Written.sy d.nodes)
func sorted(d Scratch) bool { return true }

// tallied says that the first i symbols are counted, each in the bucket of its count.
//
//lean:def k.data.size = 32 ∧ ∀ r, r < 32 → (k.data[r]!).base.toNat = Zstd.Written.inside (Zstd.Written.hist d.count) r i.toInt.toNat ∧ (k.data[r]!).current.toNat = 0
func tallied(d Scratch, k [32]rankPos, i int) bool { return true }

// summed says that the buckets from n on know where they begin.
//
//lean:def k.data.size = 32 ∧ n.toInt ≤ 19 ∧ ∀ r : Nat, r < 32 → (r ≤ 19 → (k.data[r]!).base.toNat = if n.toInt ≤ (r : Int) then Zstd.Written.above (Zstd.Written.hist d.count) r d.symbolLen.toNat else Zstd.Written.inside (Zstd.Written.hist d.count) r d.symbolLen.toNat) ∧ (k.data[r]!).current.toNat = 0
func summed(d Scratch, k [32]rankPos, n int) bool { return true }

// copied says that the first n buckets are empty.
//
//lean:def k.data.size = 32 ∧ ∀ r, r ≤ 19 → (k.data[r]!).base.toNat = Zstd.Written.above (Zstd.Written.hist d.count) r d.symbolLen.toNat ∧ (k.data[r]!).current.toNat = if (r : Int) < n.toInt then Zstd.Written.above (Zstd.Written.hist d.count) r d.symbolLen.toNat else 0
func copied(d Scratch, k [32]rankPos, n int) bool { return true }

// sorting says that the first i symbols are in their buckets, highest count first in each.
//
//lean:def Zstd.Written.Buckets (Zstd.Written.hist d.count) d.symbolLen.toNat i.toInt.toNat (k.data.toList.map fun p => (p.base.toNat, p.current.toNat)) d.nodes
func sorting(d Scratch, k [32]rankPos, i int) bool { return true }

// moving says that symbol i, with count c, goes to pos in bucket r or before it. What is behind pos has moved up.
//
//lean:def Zstd.Written.Moving (Zstd.Written.hist d.count) d.symbolLen.toNat i.toInt.toNat c.toNat r.toNat pos.toNat prev (k.data.toList.map fun p => (p.base.toNat, p.current.toNat)) d.nodes
func moving(d Scratch, k [32]rankPos, i int, c, r, pos uint32, prev nodeElt) bool { return true }

// uneven says that the lengths of the nodes 0 to k are those of a complete code, shortest first, and that a code of actualTableLog bits has room for them.
//
//lean:def d.nodes.data.size = 512 ∧ 1 ≤ d.actualTableLog.toNat ∧ d.actualTableLog.toNat ≤ 11 ∧ 0 ≤ k.toInt ∧ k.toInt < 256 ∧ k.toInt.toNat + 1 ≤ 2 ^ d.actualTableLog.toNat ∧ Zstd.Written.bs d.nodes k.toInt.toNat ≤ 37 ∧ Zstd.Written.Filled k.toInt.toNat (Zstd.Written.bs d.nodes k.toInt.toNat) (Zstd.Written.bs d.nodes)
func uneven(d Scratch, k int) bool { return true }

// levelled says that e has the nodes of d, with the lengths of a complete code whose longest has n bits, and not more than actualTableLog.
//
//lean:def Zstd.Written.Relined d.nodes e.nodes ∧ n.toNat ≤ d.actualTableLog.toNat ∧ Zstd.Written.Filled k.toInt.toNat n.toNat (Zstd.Written.bs e.nodes)
func levelled(d, e Scratch, k int, n uint8) bool { return true }

// relined says that only the lengths of the nodes are others.
//
//lean:def Zstd.Written.Relined d.nodes e.nodes
func relined(d, e Scratch) bool { return true }

// cutting says that the nodes behind n are cut, and what that costs.
//
//lean:def Zstd.Written.Cutting d.actualTableLog.toNat k.toInt.toNat n.toNat (Zstd.Written.bs d.nodes) (Zstd.Written.bs e.nodes) cost.toInt
func cutting(d, e Scratch, k int, n uint32, cost int) bool { return true }

// skipping says that all nodes behind n have the longest codes.
//
//lean:def Zstd.Written.Skipping d.actualTableLog.toNat k.toInt.toNat n.toNat (Zstd.Written.bs d.nodes)
func skipping(d Scratch, k int, n uint32) bool { return true }

// blank says that the first n ranks are empty.
//
//lean:def r.data.size = 13 ∧ ∀ j : Nat, (j : Int) < n.toInt → Zstd.Written.hist r j = Zstd.Written.none'
func blank(r [13]uint32, n int) bool { return true }

// finding says that r is right for the nodes behind pos.
//
//lean:def r.data.size = 13 ∧ -1 ≤ pos.toInt ∧ Zstd.Written.Finding d.actualTableLog.toNat k.toInt.toNat c.toNat pos.toInt (Zstd.Written.bs d.nodes) (Zstd.Written.hist r)
func finding(d Scratch, r [13]uint32, k int, c uint8, pos int) bool { return true }

// paying says that r has the last node of each length, and that cost is still owed.
//
//lean:def r.data.size = 13 ∧ Zstd.Written.Paying d.actualTableLog.toNat k.toInt.toNat n.toNat (Zstd.Written.bs d.nodes) (Zstd.Written.hist r) cost.toInt
func paying(d Scratch, r [13]uint32, k int, n uint32, cost int) bool { return true }

// ranked says that r has nodes.
//
//lean:def r.data.size = 13 ∧ a.data.size = 512 ∧ ∀ j, 1 ≤ j → j < 13 → Zstd.Written.hist r j = Zstd.Written.none' ∨ Zstd.Written.hist r j < 512
func ranked(a []nodeElt, r [13]uint32) bool { return true }

// picked says that rank m has a node, or that no lower rank has one.
//
//lean:def 1 ≤ m.toNat ∧ m.toNat ≤ n.toNat ∧ (Zstd.Written.hist r m.toNat ≠ Zstd.Written.none' ∨ m.toNat = 1)
func picked(r [13]uint32, n, m uint8) bool { return true }

// seeking says that rank n has a node and pays not more than cost, or that no lower rank has one.
//
//lean:def 1 ≤ n.toNat ∧ n.toNat ≤ 12 ∧ ((Zstd.Written.hist r n.toNat ≠ Zstd.Written.none' ∧ (2 ^ (n.toNat - 1) : Int) ≤ cost.toInt) ∨ ∀ j, 1 ≤ j → j < n.toNat → Zstd.Written.hist r j = Zstd.Written.none')
func seeking(r [13]uint32, n uint8, cost int) bool { return true }

// coding says that d and e have the same histogram, and that the longest code of e has no more bits than the limit of d.
//
//lean:def e.count = d.count ∧ e.symbolLen = d.symbolLen ∧ e.actualTableLog.toNat ≤ d.actualTableLog.toNat
func coding(d, e Scratch) bool { return true }

// emptied says that e has the histogram and the limit of d, and an empty table.
//
//lean:def e.count = d.count ∧ e.symbolLen = d.symbolLen ∧ e.actualTableLog = d.actualTableLog ∧ e.cTable.data.size = d.symbolLen.toNat ∧ ∀ j : Nat, e.cTable.data[j]! = default
func emptied(d, e Scratch) bool { return true }

// coded says that cTable has the codes for the histogram.
//
//lean:def Zstd.Written.Chosen ((List.range d.symbolLen.toNat).map (Zstd.Written.hist d.count)) (d.cTable.data.toList.map fun p => p.nBits.toNat) (d.cTable.data.toList.map fun p => p.val.toNat) d.actualTableLog.toNat
func coded(d Scratch) bool { return true }

// ending says that the symbols behind node k are not used.
//
//lean:def d.nodes.data.size = 512 ∧ Zstd.Written.Ending (Zstd.Written.hist d.count) d.symbolLen.toNat k.toNat (Zstd.Written.cs d.nodes) (Zstd.Written.sy d.nodes)
func ending(d Scratch, k uint16) bool { return true }

// filling says that the tree has the nodes below m, and that the leaves up to l and the inner nodes from n on wait for a parent. Those from m to f have a count that no real one has.
//
//lean:def 0 ≤ m.toInt ∧ -1 ≤ l.toInt ∧ 0 ≤ n.toInt ∧ m.toInt ≤ f.toInt ∧ f.toInt ≤ d.symbolLen.toNat + k.toNat ∧ Zstd.Written.Growing (Zstd.Written.hist d.count) d.symbolLen.toNat k.toNat m.toInt.toNat (l.toInt + 1).toNat n.toInt.toNat f.toInt.toNat d.nodes
func filling(d Scratch, k uint16, m, l, n, f int16) bool { return true }

// growing says the same when all nodes behind m have that count, up to r, which will be the root.
//
//lean:def 0 ≤ m.toInt ∧ -1 ≤ l.toInt ∧ 0 ≤ n.toInt ∧ r.toInt + 1 = d.symbolLen.toNat + k.toNat ∧ Zstd.Written.Growing (Zstd.Written.hist d.count) d.symbolLen.toNat k.toNat m.toInt.toNat (l.toInt + 1).toNat n.toInt.toNat (d.symbolLen.toNat + k.toNat) d.nodes
func growing(d Scratch, k uint16, m, l, n, r int16) bool { return true }

// falling says that the inner nodes behind n have their lengths.
//
//lean:def (d.symbolLen.toNat : Int) ≤ n.toInt + 1 ∧ n.toInt < d.symbolLen.toNat + k.toNat - 1 ∧ Zstd.Written.Spread (Zstd.Written.hist d.count) d.symbolLen.toNat k.toNat (n.toInt + 1).toNat 0 d.nodes
func falling(d Scratch, k uint16, n int16) bool { return true }

// landing says that the first n leaves have their lengths, and all inner nodes.
//
//lean:def n.toNat ≤ k.toNat + 1 ∧ Zstd.Written.Spread (Zstd.Written.hist d.count) d.symbolLen.toNat k.toNat d.symbolLen.toNat n.toNat d.nodes
func landing(d Scratch, k, n uint16) bool { return true }

// limited says that the nodes 0 to k are the used symbols, with the lengths of a complete code whose longest has actualTableLog bits.
//
//lean:def Zstd.Written.Limited (Zstd.Written.hist d.count) d.symbolLen.toNat k.toNat d.actualTableLog.toNat d.nodes
func limited(d Scratch, k uint16) bool { return true }

// ranking says that r has how many of the first i nodes have each length.
//
//lean:def r.data.size = 12 ∧ ∀ w, w < 12 → (r.data[w]!).toNat = Zstd.Written.upto (fun x => if Zstd.Written.bs d.nodes x = w then 1 else 0) i.toInt.toNat
func ranking(d Scratch, r [12]uint16, i int) bool { return true }

// starting says that m is the first code of n bits, and that v has that of each longer length.
//
//lean:def v.data.size = 16 ∧ Zstd.Written.Starting d.actualTableLog.toNat k.toNat (Zstd.Written.bs d.nodes) n.toNat m.toNat (fun l => (v.data[l]!).toNat)
func starting(d Scratch, k uint16, v [16]uint16, n uint8, m uint16) bool { return true }

// started says that v has the first code of each length.
//
//lean:def v.data.size = 16 ∧ ∀ l, 0 < l → l ≤ d.actualTableLog.toNat → (v.data[l]!).toNat * 2 ^ (d.actualTableLog.toNat - l) = Zstd.Huff.acc (Zstd.Written.heavy d.actualTableLog.toNat k.toNat (Zstd.Written.bs d.nodes)) (d.actualTableLog.toNat - l)
func started(d Scratch, k uint16, v [16]uint16) bool { return true }

// given says that the symbols of the first i nodes have their lengths in cTable, and that no other has one.
//
//lean:def d.cTable.data.size = d.symbolLen.toNat ∧ Zstd.Written.Given d.actualTableLog.toNat (Zstd.Written.bs d.nodes) (Zstd.Written.sy d.nodes) i.toInt.toNat (d.cTable.data.toList.map fun p => p.nBits.toNat)
func given(d Scratch, i int) bool { return true }

// valued says that the first n symbols have their codes, and that v has the next one of each length. t has the lengths.
//
//lean:def v.data.size = 16 ∧ t.data.size = d.symbolLen.toNat ∧ d.cTable.data.size = t.data.size ∧ (∀ j : Nat, (d.cTable.data[j]!).nBits = (t.data[j]!).nBits) ∧ Zstd.Written.Given d.actualTableLog.toNat (Zstd.Written.bs d.nodes) (Zstd.Written.sy d.nodes) (k.toNat + 1) (t.data.toList.map fun p => p.nBits.toNat) ∧ Zstd.Written.Valued d.actualTableLog.toNat (t.data.toList.map fun p => p.nBits.toNat) n.toInt.toNat (fun l => (v.data[l]!).toNat) (fun x => (d.cTable.data[x]!).val.toNat)
func valued(d Scratch, k uint16, t []cTableEntry, v [16]uint16, n int) bool { return true }
