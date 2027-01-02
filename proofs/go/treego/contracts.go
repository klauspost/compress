// Package treego is the part of huff0 that builds the code for a table.
package treego

import "slices"

// What follows stands in for code of the package: a cut in annotate.py puts it there. It must do what that code does.

// counts is count[:n].
//
//lean:requires len(count) == 256 && n <= 256
//lean:ensures len(result) == int(n) && tells(count, result)
func counts(count [256]uint32, n uint16) []uint32 { return slices.Clone(count[:n]) }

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
