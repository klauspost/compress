// Copyright 2026+ Klaus Post. All rights reserved.
// License information can be found in the LICENSE file.

//go:build linux && !appengine && !nounsafe

package zstd

import (
	"os"
	"syscall"
	"testing"
	"unsafe"
)

// TestSeqEncMmapGuard places the output buffer and input seqs slice flush
// against PROT_NONE guard pages so any OOB assembly write or read faults.
func TestSeqEncMmapGuard(t *testing.T) {
	if !seqEncAsmEnabled {
		t.Skip("sequence encoder assembly disabled")
	}
	pageSize := os.Getpagesize()
	counts := []int{1, 2, 3, 64}

	mmap := func(t *testing.T, n int) []byte {
		t.Helper()
		mem, err := syscall.Mmap(-1, 0, n, syscall.PROT_READ|syscall.PROT_WRITE, syscall.MAP_PRIVATE|syscall.MAP_ANONYMOUS)
		if err != nil {
			t.Fatalf("mmap: %v", err)
		}
		return mem
	}
	mprotect := func(t *testing.T, b []byte, prot int) {
		t.Helper()
		if err := syscall.Mprotect(b, prot); err != nil {
			t.Fatalf("mprotect: %v", err)
		}
	}

	t.Run("out", func(t *testing.T) {
		fix := makeMaxBitsSeqEnc(t, 16, 16, 31)
		runSeqEncVariants(t, func(t *testing.T) {
			for _, count := range counts {
				func() {
					room := count*seqMaxBytes + 16
					dataBytes := max((room+pageSize-1)/pageSize, 1) * pageSize
					mem := mmap(t, dataBytes+pageSize)
					defer func() { _ = syscall.Munmap(mem) }()
					mprotect(t, mem[dataBytes:], syscall.PROT_NONE)
					out := mem[dataBytes-room : dataBytes : dataBytes]
					seqs := make([]seq, count)
					for i := range seqs {
						seqs[i] = seq{litLen: 0xffffffff, matchLen: 0xffffffff, offset: 0xffffffff}
					}
					for _, w0 := range []bitState{{c: 0x7fffffff, nb: 31}, {c: 0x1555555555, nb: 37}} {
						checkSeqEncBuf(t, seqs, count-1, -1, out, w0, fix, true)
					}
				}()
			}
		})
	})

	t.Run("seqs", func(t *testing.T) {
		fix := makePredefSeqEnc()
		runSeqEncVariants(t, func(t *testing.T) {
			for _, count := range counts {
				seqBytes := count * int(unsafe.Sizeof(seq{}))
				dataBytes := max((seqBytes+pageSize-1)/pageSize, 1) * pageSize
				for _, alignRight := range []bool{false, true} {
					func() {
						mem := mmap(t, pageSize+dataBytes+pageSize)
						defer func() { _ = syscall.Munmap(mem) }()
						mprotect(t, mem[:pageSize], syscall.PROT_NONE)
						mprotect(t, mem[pageSize+dataBytes:], syscall.PROT_NONE)
						off := pageSize
						if alignRight {
							off = pageSize + dataBytes - seqBytes
						}
						seqs := unsafe.Slice((*seq)(unsafe.Pointer(&mem[off])), count)
						for i := range seqs {
							ll, ml, of := uint32(i*17), uint32(i*13), uint32(1+i*31)
							seqs[i] = seq{litLen: ll, matchLen: ml, offset: of, llCode: llCode(ll), mlCode: mlCode(ml), ofCode: ofCode(of)}
						}
						mprotect(t, mem[pageSize:pageSize+dataBytes], syscall.PROT_READ)
						checkSeqEncBuf(t, seqs, count-1, -1, make([]byte, count*seqMaxBytes+16), bitState{c: 0x3, nb: 2}, fix, true)
					}()
				}
			}
		})
	})
}
