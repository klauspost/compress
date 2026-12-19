package main

//go:generate go run gen_inflate.go -out ../inflate_fast.s -arch amd64,arm64 -arm64-prefer-bmi2 -pkg=flate

import (
	"flag"
	"fmt"

	_ "github.com/klauspost/compress"

	. "github.com/honeycombio/avo/build"
	. "github.com/honeycombio/avo/operand"
	"github.com/honeycombio/avo/reg"
)

const (
	litRootBits  = 10
	litRootMask  = (1 << litRootBits) - 1
	distRootBits = 9
	distRootMask = (1 << distRootBits) - 1

	// Entry requires at least 24 readable bytes so Initial Refill (<= 7B) leaves
	// inPtr <= len(pbuf)-17 <= inEnd (len(pbuf)-16). Inside the loop, at most one
	// mid-refill (<= 4B, leaving inPtr <= len-12) plus one post-match refill (reads
	// 8 bytes ending at <= len-5 < len) can run before checking inPtr <= inEnd.
	fastInputSlack = 24
	loopInputSlack = 16

	litEntrySubtable    = 1 << 30
	litEntryEOB         = 1 << 29
	litEntryInvalid     = 1 << 28
	litEntryExceptional = litEntrySubtable | litEntryEOB | litEntryInvalid

	distEntrySubtableFlag = 1 << 30

	fastMoreInput = 0
	fastFlush     = 1
	fastEOB       = 2
	fastCorrupt   = 3
)

func main() {
	flag.Parse()
	Target() // Runs the generator once per architecture.

	ConstraintExpr("!noasm,gc")

	genDecodeFast("decodeFast_amd64", false)
	genDecodeFast("decodeFast_bmi2", true)
	Generate()
}

// decodeFastCtx field offsets are resolved directly by avo via ctx.Field(...).
func genDecodeFast(name string, bmi2 bool) {
	Package("github.com/klauspost/compress/flate")
	TEXT(name, 0, "func(ctx *decodeFastCtx)")
	Doc(name+" runs the hot 64-bit register-buffered DEFLATE Huffman decode loop.", "")
	Pragma("noescape")

	isARM64 := Target() == "arm64"

	inPtr := GP64()
	wrPtr := GP64()
	fb := GP64()
	fnb := GP64()
	litTab := GP64()
	distTab := GP64()

	// Hold loop bounds and histBase in registers on BMI2 & ARM64 (zero stack
	// frame, zero hot-loop memory traffic). On non-BMI2 amd64 (where RCX is
	// fixed for shifts), stack slots avoid register spills.
	var inEndReg, wrLimitReg, histBaseReg reg.GPVirtual
	var inEndSlot, wrLimitSlot, histBaseSlot Mem
	useBoundRegs := bmi2 || isARM64
	if useBoundRegs {
		inEndReg = GP64()
		wrLimitReg = GP64()
		histBaseReg = GP64()
	} else {
		inEndSlot = AllocLocal(8)
		wrLimitSlot = AllocLocal(8)
		histBaseSlot = AllocLocal(8)
	}

	{
		ctx := Dereference(Param("ctx"))
		inBase := GP64()
		inLen := GP64()
		pos := GP64()
		Load(ctx.Field("pbuf").Base(), inBase)
		Load(ctx.Field("pbuf").Len(), inLen)
		Load(ctx.Field("pos"), pos)
		LEAQ(Mem{Base: inBase, Index: pos, Scale: 1}, inPtr)

		histBase := GP64()
		wrPos := GP64()
		limit := GP64()
		Load(ctx.Field("hist").Base(), histBase)
		Load(ctx.Field("wrPos"), wrPos)
		Load(ctx.Field("limit"), limit)
		LEAQ(Mem{Base: histBase, Index: wrPos, Scale: 1}, wrPtr)
		LEAQ(Mem{Base: histBase, Index: limit, Scale: 1}, limit)

		Load(ctx.Field("fb"), fb)
		Load(ctx.Field("fnb"), fnb)
		Load(ctx.Field("litTab"), litTab)
		Load(ctx.Field("distTab"), distTab)

		// Prologue guards (ensure raw calls without Go wrapper are also safe).
		CMPQ(wrPtr, limit)
		JAE(LabelRef(name + "_done_flush"))
		CMPQ(inLen, U8(fastInputSlack))
		JB(LabelRef(name + "_done_more"))

		inInitEnd := GP64()
		LEAQ(Mem{Base: inBase, Index: inLen, Scale: 1, Disp: -fastInputSlack}, inInitEnd)
		CMPQ(inPtr, inInitEnd)
		JA(LabelRef(name + "_done_more"))

		ADDQ(U8(fastInputSlack-loopInputSlack), inInitEnd)
		if useBoundRegs {
			MOVQ(inInitEnd, inEndReg)
			MOVQ(limit, wrLimitReg)
			MOVQ(histBase, histBaseReg)
		} else {
			MOVQ(inInitEnd, inEndSlot)
			MOVQ(limit, wrLimitSlot)
			MOVQ(histBase, histBaseSlot)
		}
	}

	// lowBits returns the low (n & 63) bits of v (for n in [0..22]).
	lowBits := func(n, v reg.GPVirtual) reg.GPVirtual {
		dst := GP64()
		if isARM64 {
			ARM64("MOVD $-1, %2; LSL %0, %2, %2; BIC %2, %1, %2", []Op{n, v}, []Op{dst})
		} else {
			BZHIQ(n, v, dst)
		}
		return dst
	}

	// emitSubFnb subtracts uint8(src) from fnb (which always stays in [0..63]).
	emitSubFnb := func(src reg.GP) {
		if isARM64 {
			ARM64("SUB %0.UXTB, %1, %2", []Op{src.(Op), fnb}, []Op{fnb})
		} else {
			SUBB(src.As8(), fnb.As8())
		}
	}

	// emitLoadLit loads litTab[fb & litRootMask] into dst.
	emitLoadLit := func(dst reg.GPVirtual) {
		idx := GP64()
		if isARM64 {
			ARM64(fmt.Sprintf("AND $0x%x, %%0, %%1", litRootMask), []Op{fb}, []Op{idx})
		} else {
			MOVL(fb.As32(), idx.As32())
			ANDL(U32(litRootMask), idx.As32())
		}
		MOVL(Mem{Base: litTab, Index: idx, Scale: 4}, dst.As32())
	}

	// emitRefill performs Fabian Giesen Variant 4 branchless refill:
	//   fb |= load64(inPtr) << fnb
	//   inPtr += 7 - (fnb >> 3)
	//   fnb |= 56
	// Requires at least 8 readable bytes at inPtr. Advances inPtr by at most 7.
	emitRefill := func() {
		tmp := GP64()
		MOVQ(Mem{Base: inPtr}, tmp)
		if isARM64 {
			SHLXQ(fnb, tmp, tmp)
			ORQ(tmp, fb)
			ADDQ(U8(7), inPtr)
			ARM64("SUB %0>>3, %1, %2", []Op{fnb, inPtr}, []Op{inPtr})
			ORQ(U8(56), fnb)
		} else if bmi2 {
			SHLXQ(fnb, tmp, tmp)
			ORQ(tmp, fb)
			MOVQ(fnb, tmp)
			SHRQ(U8(3), tmp)
			ADDQ(U8(7), inPtr)
			SUBQ(tmp, inPtr)
			ORQ(U8(56), fnb)
		} else {
			MOVQ(fnb, reg.RCX)
			SHLQ(reg.CL, tmp)
			ORQ(tmp, fb)
			SHRQ(U8(3), reg.RCX)
			ADDQ(U8(7), inPtr)
			SUBQ(reg.RCX, inPtr)
			ORQ(U8(56), fnb)
		}
	}

	emitLoopCheck := func() {
		if useBoundRegs {
			CMPQ(wrPtr, wrLimitReg)
			JAE(LabelRef(name + "_done_flush"))
			CMPQ(inPtr, inEndReg)
			JA(LabelRef(name + "_done_more"))
		} else {
			CMPQ(wrPtr, wrLimitSlot)
			JAE(LabelRef(name + "_done_flush"))
			CMPQ(inPtr, inEndSlot)
			JA(LabelRef(name + "_done_more"))
		}
	}

	entry := GP64()

	Comment("Initial refill and preload first litTab entry before hot loop")
	emitRefill()
	emitLoadLit(entry)

	// Hot loop invariant:
	//   wrPtr < wrLimit, inPtr <= inEnd (len-16), fnb in [56..63],
	//   entry == litTab[fb & litRootMask].
	PCALIGN(U8(64))
	Label(name + "_loop")

	Comment("Unroll 4 root-table literals per refill (<= 40 of >= 56 bits; fnb >= 16 at end)")
	const numUnroll = 4
	for i := range numUnroll {
		TESTL(entry.As32(), entry.As32())
		if i == 0 {
			JNS(LabelRef(name + "_non_lit_ready"))
		} else {
			JNS(LabelRef(fmt.Sprintf("%s_not_lit_%d", name, i)))
		}
		if bmi2 {
			SHRXQ(entry, fb, fb)
			emitSubFnb(entry)
			SHRL(U8(16), entry.As32())
			MOVB(entry.As8(), Mem{Base: wrPtr, Disp: i})
		} else {
			MOVL(entry.As32(), reg.ECX)
			SHRQ(reg.CL, fb)
			emitSubFnb(reg.RCX)
			SHRL(U8(16), reg.ECX)
			MOVB(reg.CL, Mem{Base: wrPtr, Disp: i})
		}
		// Start loading next litTab entry immediately (even after slot 3, because
		// fnb >= 16 >= litRootBits so the upcoming refill preserves low bits!).
		emitLoadLit(entry)
	}
	ADDQ(U8(numUnroll), wrPtr)
	// Refill runs in parallel with the already-issued litTab load for next slot 0!
	emitRefill()
	emitLoopCheck()
	JMP(LabelRef(name + "_loop"))

	// Exit stubs for literal unroll slots 1..3 hitting a non-literal.
	// Slot 1 has fnb >= 46, sufficient for any root match or dist subtable.
	// Slots 2..3 refill so fnb >= 56 before match/subtable decode (preserving
	// low fnb >= 26 bits so entry stays valid).
	Label(name + "_not_lit_1")
	ADDQ(U8(1), wrPtr)
	JMP(LabelRef(name + "_non_lit_ready"))

	Label(name + "_not_lit_2")
	ADDQ(U8(2), wrPtr)
	JMP(LabelRef(name + "_non_lit_refill"))

	Label(name + "_not_lit_3")
	ADDQ(U8(3), wrPtr)

	Label(name + "_non_lit_refill")
	Comment("Mid-refill: preserves low fnb (>= 26) bits so entry stays valid; brings fnb to [56..63]")
	emitRefill()

	Label(name + "_non_lit_ready")
	TESTL(U32(litEntryExceptional), entry.As32())
	JNZ(LabelRef(name + "_lit_exceptional"))

	Label(name + "_match_len")
	Comment("Decode match length in 1 fb-shift and launch distTab load immediately: entry = baseLen<<16 | codeLen<<8 | totalBits")
	length := GP64()
	dEntry := GP64()
	if bmi2 {
		extraBits := lowBits(entry, fb)
		SHRXQ(entry, fb, fb)
		emitSubFnb(entry)
		// Launch distTab L1 load while computing extraBits + baseLen in parallel!
		dIdx := GP64()
		if isARM64 {
			ARM64(fmt.Sprintf("AND $0x%x, %%0, %%1", distRootMask), []Op{fb}, []Op{dIdx})
		} else {
			MOVL(fb.As32(), dIdx.As32())
			ANDL(U32(distRootMask), dIdx.As32())
		}
		MOVL(Mem{Base: distTab, Index: dIdx, Scale: 4}, dEntry.As32())

		SHRL(U8(8), entry.As32())
		SHRXQ(entry, extraBits, extraBits)
		SHRL(U8(8), entry.As32())
		LEAQ(Mem{Base: entry, Index: extraBits, Scale: 1}, length)
	} else {
		MOVL(entry.As32(), reg.ECX)
		extraBits := GP64()
		MOVQ(U64(1), extraBits)
		SHLQ(reg.CL, extraBits)
		DECQ(extraBits)
		ANDQ(fb, extraBits)
		SHRQ(reg.CL, fb)
		emitSubFnb(reg.RCX)
		dIdx := GP64()
		MOVL(fb.As32(), dIdx.As32())
		ANDL(U32(distRootMask), dIdx.As32())
		MOVL(Mem{Base: distTab, Index: dIdx, Scale: 4}, dEntry.As32())

		SHRL(U8(8), reg.ECX)
		SHRQ(reg.CL, extraBits)
		SHRL(U8(8), reg.ECX)
		LEAQ(Mem{Base: reg.RCX, Index: extraBits, Scale: 1}, length)
	}

	TESTL(dEntry.As32(), dEntry.As32())
	JS(LabelRef(name + "_dist_exceptional"))

	Label(name + "_dist_valid")
	Comment("Decode distance in 1 fb-shift and overlap post-match refill + next litTab preload")
	dist := GP64()
	if bmi2 {
		dExtraBits := lowBits(dEntry, fb)
		SHRXQ(dEntry, fb, fb)
		emitSubFnb(dEntry)
		SHRL(U8(8), dEntry.As32())
		SHRXQ(dEntry, dExtraBits, dExtraBits)
		SHRL(U8(8), dEntry.As32())
		LEAQ(Mem{Base: dEntry, Index: dExtraBits, Scale: 1}, dist)
	} else {
		MOVL(dEntry.As32(), reg.ECX)
		dExtraBits := GP64()
		MOVQ(U64(1), dExtraBits)
		SHLQ(reg.CL, dExtraBits)
		DECQ(dExtraBits)
		ANDQ(fb, dExtraBits)
		SHRQ(reg.CL, fb)
		emitSubFnb(reg.RCX)
		SHRL(U8(8), reg.ECX)
		SHRQ(reg.CL, dExtraBits)
		SHRL(U8(8), reg.ECX)
		LEAQ(Mem{Base: reg.RCX, Index: dExtraBits, Scale: 1}, dist)
	}

	// Refill #3 is observationally invariant under _exit (preserves inPtr - fnb>>3
	// and low fnb&7 bits) and strictly in-bounds (inPtr <= len(pbuf)-12), so we can
	// start it and the next litTab L1 load before src validation and match copy.
	emitRefill()
	emitLoadLit(entry)

	Comment("Compute src = wrPtr - dist and validate src >= histBase (dist in [1..32768] < histBase)")
	src := GP64()
	if isARM64 {
		ARM64("SUB %1, %0, %2", []Op{wrPtr, dist}, []Op{src})
	} else {
		MOVQ(wrPtr, src)
		SUBQ(dist, src)
	}
	if useBoundRegs {
		CMPQ(src, histBaseReg)
	} else {
		CMPQ(src, histBaseSlot)
	}
	JB(LabelRef(name + "_done_corrupt"))

	Comment("Inline match copy: fast path dist >= 16 with 16-byte vector wild copies")
	CMPQ(dist, U8(16))
	JB(LabelRef(name + "_match_dist_lt16"))

	v0 := XMM()
	MOVUPS(Mem{Base: src}, v0)
	MOVUPS(v0, Mem{Base: wrPtr})
	CMPQ(length, U8(16))
	JBE(LabelRef(name + "_match_done"))

	MOVUPS(Mem{Base: src, Disp: 16}, v0)
	MOVUPS(v0, Mem{Base: wrPtr, Disp: 16})
	CMPQ(length, U8(32))
	JBE(LabelRef(name + "_match_done"))

	// length > 32 and dist >= 16: 2x16B sequential wild copy loop.
	end := GP64()
	dst := GP64()
	LEAQ(Mem{Base: wrPtr, Index: length, Scale: 1}, end)
	LEAQ(Mem{Base: wrPtr, Disp: 32}, dst)
	ADDQ(U8(32), src)
	Label(name + "_copy16_loop")
	MOVUPS(Mem{Base: src}, v0)
	MOVUPS(v0, Mem{Base: dst})
	MOVUPS(Mem{Base: src, Disp: 16}, v0)
	MOVUPS(v0, Mem{Base: dst, Disp: 16})
	ADDQ(U8(32), src)
	ADDQ(U8(32), dst)
	CMPQ(dst, end)
	JB(LabelRef(name + "_copy16_loop"))
	MOVQ(end, wrPtr)
	emitLoopCheck()
	JMP(LabelRef(name + "_loop"))

	Label(name + "_match_done")
	ADDQ(length, wrPtr)
	emitLoopCheck()
	JMP(LabelRef(name + "_loop"))

	// Cold match copy paths: 1 <= dist < 16.
	Label(name + "_match_dist_lt16")
	CMPQ(dist, U8(8))
	JB(LabelRef(name + "_match_dist_lt8"))

	Comment("8 <= dist < 16: 8-byte wild copy")
	q0 := GP64()
	MOVQ(Mem{Base: src}, q0)
	MOVQ(q0, Mem{Base: wrPtr})
	CMPQ(length, U8(8))
	JBE(LabelRef(name + "_match_done"))
	end8 := GP64()
	dst8 := GP64()
	LEAQ(Mem{Base: wrPtr, Index: length, Scale: 1}, end8)
	LEAQ(Mem{Base: wrPtr, Disp: 8}, dst8)
	ADDQ(U8(8), src)
	Label(name + "_copy8_loop")
	MOVQ(Mem{Base: src}, q0)
	MOVQ(q0, Mem{Base: dst8})
	ADDQ(U8(8), src)
	ADDQ(U8(8), dst8)
	CMPQ(dst8, end8)
	JB(LabelRef(name + "_copy8_loop"))
	MOVQ(end8, wrPtr)
	emitLoopCheck()
	JMP(LabelRef(name + "_loop"))

	Label(name + "_match_dist_lt8")
	CMPQ(dist, U8(1))
	JNE(LabelRef(name + "_match_dist_2to7"))

	Comment("dist == 1: splat byte across 8 bytes and wild-store")
	splat := GP64()
	mul := GP64()
	MOVBQZX(Mem{Base: src}, splat)
	MOVQ(U64(0x0101010101010101), mul)
	IMULQ(mul, splat)
	MOVQ(splat, Mem{Base: wrPtr})
	CMPQ(length, U8(8))
	JBE(LabelRef(name + "_match_done"))
	MOVQ(splat, Mem{Base: wrPtr, Disp: 8})
	CMPQ(length, U8(16))
	JBE(LabelRef(name + "_match_done"))
	end1 := GP64()
	dst1 := GP64()
	LEAQ(Mem{Base: wrPtr, Index: length, Scale: 1}, end1)
	LEAQ(Mem{Base: wrPtr, Disp: 16}, dst1)
	Label(name + "_copy1_loop")
	MOVQ(splat, Mem{Base: dst1})
	MOVQ(splat, Mem{Base: dst1, Disp: 8})
	ADDQ(U8(16), dst1)
	CMPQ(dst1, end1)
	JB(LabelRef(name + "_copy1_loop"))
	MOVQ(end1, wrPtr)
	emitLoopCheck()
	JMP(LabelRef(name + "_loop"))

	Label(name + "_match_dist_2to7")
	Comment("2 <= dist <= 7: prime 8 bytes then jump into 8-byte wild-copy loop at step >= 8")
	for i := range 8 {
		b := GP64()
		MOVBQZX(Mem{Base: src, Disp: i}, b)
		MOVB(b.As8(), Mem{Base: wrPtr, Disp: i})
	}
	CMPQ(length, U8(8))
	JBE(LabelRef(name + "_match_done"))
	// step = (0x0E0C0A0809080800 >> (dist * 8)) & 0xFF -> {8,9,8,10,12,14} for dist 2..7.
	step := GP64()
	MOVQ(U64(0x0E0C0A0809080800), step)
	if bmi2 {
		SHLQ(U8(3), dist)
		SHRXQ(dist, step, step)
	} else {
		MOVQ(dist, reg.RCX)
		SHLQ(U8(3), reg.RCX)
		SHRQ(reg.CL, step)
	}
	ANDQ(U32(0xFF), step)
	LEAQ(Mem{Base: wrPtr, Index: length, Scale: 1}, end8)
	LEAQ(Mem{Base: wrPtr, Disp: 8}, dst8)
	MOVQ(dst8, src)
	SUBQ(step, src)
	JMP(LabelRef(name + "_copy8_loop"))

	// Cold litlen exceptional path: subtable, EOB, or invalid.
	Label(name + "_lit_exceptional")
	TESTL(U32(litEntrySubtable), entry.As32())
	JZ(LabelRef(name + "_lit_eob_or_invalid"))

	Comment("LitLen subtable lookup")
	SHRQ(U8(litRootBits), fb)
	SUBQ(U8(litRootBits), fnb)
	// Ensure >= 38 bits remain (max 5 subCodeLen + 5 lenExtra + 15 distCode + 13 distExtra).
	// Can only be < 38 when arriving from not_lit_1 without mid-refill (so <= 1 refill so far).
	CMPQ(fnb, U8(38))
	JAE(LabelRef(name + "_lit_sub_bits_ok"))
	emitRefill()
	Label(name + "_lit_sub_bits_ok")
	subMask := GP64()
	MOVBQZX(entry.As8(), subMask)
	ANDQ(fb, subMask)
	SHRL(U8(16), entry.As32())
	ANDL(U32(0xFFF), entry.As32())
	ADDQ(subMask, entry)
	MOVL(Mem{Base: litTab, Index: entry, Scale: 4}, entry.As32())
	TESTL(entry.As32(), entry.As32())
	JNS(LabelRef(name + "_lit_sub_non_lit"))
	// Subtable literal (fnb >= 38 - 5 = 33 >= litRootBits):
	if bmi2 {
		SHRXQ(entry, fb, fb)
		emitSubFnb(entry)
	} else {
		MOVL(entry.As32(), reg.ECX)
		SHRQ(reg.CL, fb)
		emitSubFnb(reg.RCX)
	}
	SHRL(U8(16), entry.As32())
	MOVB(entry.As8(), Mem{Base: wrPtr})
	INCQ(wrPtr)
	emitLoadLit(entry)
	emitRefill()
	emitLoopCheck()
	JMP(LabelRef(name + "_loop"))

	Label(name + "_lit_sub_non_lit")
	TESTL(U32(litEntryEOB|litEntryInvalid), entry.As32())
	JZ(LabelRef(name + "_match_len"))

	Label(name + "_lit_eob_or_invalid")
	if bmi2 {
		SHRXQ(entry, fb, fb)
		emitSubFnb(entry)
	} else {
		MOVL(entry.As32(), reg.ECX)
		SHRQ(reg.CL, fb)
		emitSubFnb(reg.RCX)
	}
	TESTL(U32(litEntryEOB), entry.As32())
	JNZ(LabelRef(name + "_done_eob"))
	JMP(LabelRef(name + "_done_corrupt"))

	// Cold distance exceptional path: subtable or invalid.
	Label(name + "_dist_exceptional")
	TESTL(U32(distEntrySubtableFlag), dEntry.As32())
	JZ(LabelRef(name + "_dist_invalid"))
	SHRQ(U8(distRootBits), fb)
	SUBQ(U8(distRootBits), fnb)
	dSubMask := GP64()
	MOVBQZX(dEntry.As8(), dSubMask)
	ANDQ(fb, dSubMask)
	SHRL(U8(16), dEntry.As32())
	ANDL(U32(0xFFF), dEntry.As32())
	ADDQ(dSubMask, dEntry)
	MOVL(Mem{Base: distTab, Index: dEntry, Scale: 4}, dEntry.As32())
	TESTL(dEntry.As32(), dEntry.As32())
	JNS(LabelRef(name + "_dist_valid"))

	Label(name + "_dist_invalid")
	if bmi2 {
		SHRXQ(dEntry, fb, fb)
		emitSubFnb(dEntry)
	} else {
		MOVL(dEntry.As32(), reg.ECX)
		SHRQ(reg.CL, fb)
		emitSubFnb(reg.RCX)
	}
	JMP(LabelRef(name + "_done_corrupt"))

	// Exit paths: set status, rewind whole unread bytes, write back ctx.
	status := GP64()
	Label(name + "_done_more")
	MOVQ(U64(fastMoreInput), status)
	JMP(LabelRef(name + "_exit"))

	Label(name + "_done_flush")
	MOVQ(U64(fastFlush), status)
	JMP(LabelRef(name + "_exit"))

	Label(name + "_done_eob")
	MOVQ(U64(fastEOB), status)
	JMP(LabelRef(name + "_exit"))

	Label(name + "_done_corrupt")
	MOVQ(U64(fastCorrupt), status)

	Label(name + "_exit")
	Comment("Rewind whole unread bytes back to inPtr and mask fb to fnb in [0..7]")
	if isARM64 {
		ARM64("SUB %0>>3, %1, %2", []Op{fnb, inPtr}, []Op{inPtr})
	} else {
		wholeBytes := GP64()
		MOVQ(fnb, wholeBytes)
		SHRQ(U8(3), wholeBytes)
		SUBQ(wholeBytes, inPtr)
	}
	ANDQ(U8(7), fnb)
	if bmi2 {
		fb = lowBits(fnb, fb)
	} else {
		mask := GP64()
		MOVQ(U64(1), mask)
		MOVQ(fnb, reg.RCX)
		SHLQ(reg.CL, mask)
		DECQ(mask)
		ANDQ(mask, fb)
	}

	{
		ctx := Dereference(Param("ctx"))
		inBase := GP64()
		Load(ctx.Field("pbuf").Base(), inBase)
		SUBQ(inBase, inPtr)
		Store(inPtr, ctx.Field("pos"))
		Store(fb, ctx.Field("fb"))
		Store(fnb, ctx.Field("fnb"))
		histBase := GP64()
		Load(ctx.Field("hist").Base(), histBase)
		SUBQ(histBase, wrPtr)
		Store(wrPtr, ctx.Field("wrPos"))
		Store(status.As8(), ctx.Field("status"))
	}
	RET()
}
