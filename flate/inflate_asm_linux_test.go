// Copyright 2026+ Klaus Post. All rights reserved.
// License information can be found in the LICENSE file.

//go:build linux && !appengine

package flate

import (
	"bytes"
	"os"
	"syscall"
	"testing"
)

// TestInflateAsmMmapGuard places both pbuf and hist flush against leading and
// trailing PROT_NONE guard pages so any OOB assembly read or write faults.
func TestInflateAsmMmapGuard(t *testing.T) {
	if !decodeFastAsmEnabled {
		t.Skip("decodeFast assembly disabled")
	}
	fixedHuffmanDecoderInit()
	pageSize := os.Getpagesize()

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

	// withGuardedSlice maps [PROT_NONE | dataPages | PROT_NONE] and returns a
	// slice of length n aligned flush left (alignRight=false) or flush right
	// (alignRight=true), optionally marked read-only after init.
	withGuarded := func(t *testing.T, n int, alignRight, readOnly bool, init func([]byte), fn func([]byte)) {
		t.Helper()
		dataBytes := max((n+pageSize-1)/pageSize, 1) * pageSize
		mem := mmap(t, pageSize+dataBytes+pageSize)
		defer func() { _ = syscall.Munmap(mem) }()
		mprotect(t, mem[:pageSize], syscall.PROT_NONE)
		mprotect(t, mem[pageSize+dataBytes:], syscall.PROT_NONE)
		off := pageSize
		if alignRight {
			off = pageSize + dataBytes - n
		}
		s := mem[off : off+n : off+n]
		if init != nil {
			init(s)
		}
		if readOnly {
			mprotect(t, mem[pageSize:pageSize+dataBytes], syscall.PROT_READ)
		}
		fn(s)
	}

	lt, dt, lLens, lCodes, dLens, dCodes := makeSubtableFixture(t)
	emitLit := func(b *testBitBuf, sym int) { b.write(uint64(lCodes[sym]), uint(lLens[sym])) }
	emitDst := func(b *testBitBuf, sym int) { b.write(uint64(dCodes[sym]), uint(dLens[sym])) }

	prefix := make([]byte, 32768)
	for i := range prefix {
		prefix[i] = byte(i*131 + i/7 + 1)
	}

	t.Run("hist_right_edge_worst_overhang", func(t *testing.T) {
		// wrPos = limit-1, hist aligned flush against trailing PROT_NONE page:
		// 3 literals + 258-byte match + 2x16B wild copy exercises max write
		// index (limit-1)+3+287 = limit+289 < limit+dictPad.
		runDecodeFastVariants(t, func(t *testing.T) {
			for _, dist := range []int{1, 2, 3, 4, 5, 6, 7, 8, 15, 16, 32, 32768} {
				var b testBitBuf
				for _, c := range []int{'a', 'b', 'c'} {
					encodeFixedSym(&b, c)
				}
				encodeMatch(&b, func(s int) { encodeFixedSym(&b, s) }, func(s int) { encodeFixedDist(&b, s) }, 258, dist)
				encodeFixedSym(&b, 256)
				raw := b.finish(32)

				limit := len(prefix) + 1
				histLen := limit + dictPad
				withGuarded(t, len(raw), true, true, func(p []byte) { copy(p, raw) }, func(pbuf []byte) {
					withGuarded(t, histLen, true, false, func(h []byte) { copy(h, prefix) }, func(hist []byte) {
						_, _, _, wr, st := decodeFast(pbuf, 0, 0, 0, hist, len(prefix), limit, &fixedLitTable.table, &fixedDistTable.table)
						if st != fastFlush || wr < limit {
							t.Fatalf("dist=%d: st=%d wr=%d limit=%d", dist, st, wr, limit)
						}
					})
				})
			}
		})
	})

	t.Run("hist_left_edge_backward_dist", func(t *testing.T) {
		// hist[0] sits directly after a PROT_NONE page: valid dist == wrPos must
		// succeed, while dist == wrPos+1 and dist == 32768 must return fastCorrupt
		// without touching hist[-1].
		runDecodeFastVariants(t, func(t *testing.T) {
			for _, tc := range []struct {
				wrPos int
				dist  int
				want  fastStatus
			}{
				{16, 16, fastEOB},
				{16, 17, fastCorrupt},
				{0, 1, fastCorrupt},
				{10, 32768, fastCorrupt},
				{32768, 32768, fastEOB},
			} {
				var b testBitBuf
				encodeMatch(&b, func(s int) { encodeFixedSym(&b, s) }, func(s int) { encodeFixedDist(&b, s) }, 18, tc.dist)
				encodeFixedSym(&b, 256)
				raw := b.finish(32)

				limit := max(tc.wrPos+64, 128)
				histLen := limit + dictPad
				withGuarded(t, len(raw), false, true, func(p []byte) { copy(p, raw) }, func(pbuf []byte) {
					withGuarded(t, histLen, false, false, func(h []byte) { copy(h, prefix[:tc.wrPos]) }, func(hist []byte) {
						_, _, _, _, st := decodeFast(pbuf, 0, 0, 0, hist, tc.wrPos, limit, &fixedLitTable.table, &fixedDistTable.table)
						if st != tc.want {
							t.Fatalf("wrPos=%d dist=%d: st=%d, want %d", tc.wrPos, tc.dist, st, tc.want)
						}
					})
				})
			}
		})
	})

	t.Run("pbuf_edges", func(t *testing.T) {
		// pbuf aligned flush against trailing and leading PROT_NONE pages with
		// true 48-bit subtable matches (sym 284 + 5 extra + dist 29 + 13 extra)
		// and 8/9/10-bit Slot-0 literals hitting fnb==38/0 and subtable refill.
		emit48BitMatch := func(b *testBitBuf) {
			emitLit(b, 284)
			b.write(30, 5)
			emitDst(b, 29)
			b.write(32768-24577, 13)
		}
		streams := []struct {
			name string
			emit func(*testBitBuf)
		}{
			{"mixed_48bit", func(b *testBitBuf) {
				for range 8 {
					emitLit(b, 'A')
					emitLit(b, 'B')
					emitLit(b, 'Z')
					emit48BitMatch(b)
				}
			}},
			{"lit8_fnb0_48bit", func(b *testBitBuf) {
				for range 4 {
					emitLit(b, 8) // 8-bit lit -> fnb==38 skip-refill -> fnb==0
					emit48BitMatch(b)
				}
			}},
			{"lit9_subrefill_48bit", func(b *testBitBuf) {
				for range 4 {
					emitLit(b, 9) // 9-bit lit -> fnb==37 < 38 subtable refill
					emit48BitMatch(b)
				}
			}},
			{"lit10_subrefill_48bit", func(b *testBitBuf) {
				for range 4 {
					emitLit(b, 10) // 10-bit lit -> fnb==36 < 38 subtable refill
					emit48BitMatch(b)
				}
			}},
		}

		for _, sc := range streams {
			t.Run(sc.name, func(t *testing.T) {
				var b testBitBuf
				sc.emit(&b)
				emitLit(&b, 256)
				full := b.finish(4)
				refHist := make([]byte, len(prefix)+4096+dictPad)
				copy(refHist, prefix)
				_, _, _, refWr, refSt := decodeFastGo(append(bytes.Clone(full), make([]byte, 32)...), 0, 0, 0, refHist, len(prefix), len(prefix)+4096, &lt.table, &dt.table)
				if refSt != fastEOB {
					t.Fatalf("ref status=%d, want fastEOB", refSt)
				}

				runDecodeFastVariants(t, func(t *testing.T) {
					for _, n := range []int{24, 25, 31, 32, 48, len(full)} {
						if n > len(full) {
							continue
						}
						for _, alignRight := range []bool{false, true} {
							withGuarded(t, n, alignRight, true, func(p []byte) { copy(p, full[:n]) }, func(pbuf []byte) {
								hist := make([]byte, len(prefix)+4096+dictPad)
								copy(hist, prefix)
								pos, fb, fnb, wr, st := decodeFast(pbuf, 0, 0, 0, hist, len(prefix), len(prefix)+4096, &lt.table, &dt.table)
								if fnb > 7 || (fb>>fnb) != 0 || pos < 0 || pos > n || st == fastCorrupt {
									t.Fatalf("n=%d alignRight=%v: pos=%d fb=0x%x fnb=%d st=%d", n, alignRight, pos, fb, fnb, st)
								}
								if n >= fastInputSlack && (wr <= len(prefix) || pos <= 0) {
									t.Fatalf("n=%d alignRight=%v: expected progress, got wr=%d/%d pos=%d st=%d", n, alignRight, wr, len(prefix), pos, st)
								}
								if wr > refWr || !bytes.Equal(hist[:wr], refHist[:wr]) {
									t.Fatalf("n=%d alignRight=%v: output mismatch at wr=%d/%d", n, alignRight, wr, refWr)
								}
							})
						}
					}
				})
			})
		}
	})
}
