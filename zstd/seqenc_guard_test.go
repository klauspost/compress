// Copyright 2026+ Klaus Post. All rights reserved.
// License information can be found in the LICENSE file.

//go:build !appengine && !nounsafe

package zstd

import (
	"testing"
	"unsafe"

	"github.com/klauspost/compress/internal/guard"
)

// TestSeqEncMmapGuard places the output buffer and the read-only input seqs
// slice flush against guard pages so any OOB assembly write or read faults.
func TestSeqEncMmapGuard(t *testing.T) {
	if !seqEncAsmEnabled {
		t.Skip("sequence encoder assembly disabled")
	}
	counts := []int{1, 2, 3, 64}

	t.Run("out", func(t *testing.T) {
		fix := makeMaxBitsSeqEnc(t, 16, 16, 31)
		runSeqEncVariants(t, func(t *testing.T) {
			for _, count := range counts {
				out := guard.Output(t, count*seqMaxBytes+16)
				seqs := make([]seq, count)
				for i := range seqs {
					seqs[i] = seq{litLen: 0xffffffff, matchLen: 0xffffffff, offset: 0xffffffff}
				}
				for _, w0 := range []bitState{{c: 0x7fffffff, nb: 31}, {c: 0x1555555555, nb: 37}} {
					checkSeqEncBuf(t, seqs, count-1, -1, out, w0, fix)
				}
			}
		})
	})

	t.Run("seqs", func(t *testing.T) {
		fix := makePredefSeqEnc()
		runSeqEncVariants(t, func(t *testing.T) {
			for _, count := range counts {
				seqBytes := count * int(unsafe.Sizeof(seq{}))
				for _, alignRight := range []bool{false, true} {
					g := guard.ForTest(t, seqBytes)
					mem := g.Slice(seqBytes, alignRight)
					seqs := unsafe.Slice((*seq)(unsafe.Pointer(&mem[0])), count)
					for i := range seqs {
						ll, ml, of := uint32(i*17), uint32(i*13), uint32(1+i*31)
						seqs[i] = seq{litLen: ll, matchLen: ml, offset: of, llCode: llCode(ll), mlCode: mlCode(ml), ofCode: ofCode(of)}
					}
					g.SetReadOnly(true)
					checkSeqEncBuf(t, seqs, count-1, -1, make([]byte, count*seqMaxBytes+16), bitState{c: 0x3, nb: 2}, fix)
				}
			}
		})
	})
}
