package huff0

import (
	"errors"
	"math"
)

// BuildCTable builds a Huffman compression table from a precomputed symbol
// histogram and installs it as the previous (reuse) table on s.
//
// After this call:
//   - EstimateSize/CanUseTable can probe the table against other histograms.
//   - Compress1X/Compress4X with Reuse = ReusePolicyMust will encode without
//     emitting a new table header.
//   - TransferCTable can hand the table to a sibling Scratch.
//
// count[i] is the number of occurrences of symbol i. The histogram must have
// at least 2 distinct non-zero symbols; ErrUseRLE is returned for a single
// symbol and an error is returned for an empty histogram.
func (s *Scratch) BuildCTable(count *[256]uint32) error {
	if s == nil {
		return errors.New("huff0: BuildCTable on nil Scratch")
	}
	if count == nil {
		return errors.New("huff0: nil count passed to BuildCTable")
	}
	var err error
	s, err = s.prepare(nil)
	if err != nil {
		return err
	}
	s.count = *count
	var total, nonZero uint64
	var maxCount uint32
	var symLen uint16
	for i, v := range s.count {
		if v == 0 {
			continue
		}
		total += uint64(v)
		if v > maxCount {
			maxCount = v
		}
		symLen = uint16(i) + 1
		nonZero++
	}
	if total == 0 {
		return errors.New("huff0: empty histogram")
	}
	if symLen < 2 || uint64(maxCount) == total {
		return ErrUseRLE
	}
	// huff0's internal rank table assumes total ≤ BlockSizeMax (it uses
	// highBit32(count+1) + 1 as a rank index into a fixed-size array).
	// Histograms summed across multiple blocks can exceed that; scale the
	// counts down preserving the distribution. Non-zero entries round up so
	// rare symbols stay representable.
	if total > BlockSizeMax {
		shift := uint(0)
		// Each non-zero symbol can gain up to 1 from ceiling rounding.
		for (total>>shift)+nonZero > BlockSizeMax {
			shift++
		}
		round := (uint64(1) << shift) - 1
		var newTotal uint64
		var newMax uint32
		for i, v := range s.count {
			if v == 0 {
				continue
			}
			scaled := uint32((uint64(v) + round) >> shift)
			s.count[i] = scaled
			newTotal += uint64(scaled)
			if scaled > newMax {
				newMax = scaled
			}
		}
		total = newTotal
		maxCount = newMax
		if uint64(maxCount) == total {
			return ErrUseRLE
		}
	}
	s.symbolLen = symLen
	s.maxCount = int(maxCount)
	s.srcLen = int(total)
	if err := s.buildCTable(); err != nil {
		return err
	}
	if cap(s.prevTable) < len(s.cTable) {
		s.prevTable = make(cTable, 0, maxSymbolValue+1)
	}
	s.prevTable = s.prevTable[:len(s.cTable)]
	copy(s.prevTable, s.cTable)
	s.prevTableLog = s.actualTableLog
	// Force the next Compress* to recount from real input.
	s.clearCount = true
	s.maxCount = 0
	return nil
}

// EstimateSize returns an estimated compressed payload size in bytes for the
// supplied histogram using the table currently stored in prevTable. It returns
// -1 when the table cannot encode every non-zero symbol of hist (i.e. when
// CanUseTable would return false). The estimate excludes the table header.
func (s *Scratch) EstimateSize(hist *[256]uint32) int {
	if s == nil || hist == nil || len(s.prevTable) == 0 {
		return -1
	}
	pt := s.prevTable
	nbBits := uint64(7)
	for i, v := range hist {
		if v == 0 {
			continue
		}
		if i >= len(pt) || pt[i].nBits == 0 {
			return -1
		}
		nbBits += uint64(pt[i].nBits) * uint64(v)
	}
	return int(min(nbBits>>3, uint64(math.MaxInt)))
}

// CanUseTable reports whether the table in prevTable can encode every
// non-zero symbol present in hist.
func (s *Scratch) CanUseTable(hist *[256]uint32) bool {
	if s == nil || hist == nil || len(s.prevTable) == 0 {
		return false
	}
	pt := s.prevTable
	for i, v := range hist {
		if v == 0 {
			continue
		}
		if i >= len(pt) || pt[i].nBits == 0 {
			return false
		}
	}
	return true
}

// AppendTable serializes the table currently stored in prevTable (e.g. as
// installed by BuildCTable or carried over from a previous Compress call)
// into a self-delimiting zstd-style header and appends it to dst. The
// returned slice can be parsed back by ReadTable. It does not reuse s.Out
// as workspace.
func (s *Scratch) AppendTable(dst []byte) ([]byte, error) {
	if s == nil || len(s.prevTable) == 0 {
		return dst, errors.New("huff0: AppendTable with empty table")
	}
	if s.fse == nil {
		// Lazily init in case AppendTable is called on a fresh Scratch.
		if _, err := s.prepare(nil); err != nil {
			return dst, err
		}
	}
	return s.prevTable.appendHeader(dst, s, s.prevTableLog, uint16(len(s.prevTable)))
}
