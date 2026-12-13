package main

//go:generate go run gen_seqenc.go -out ../seqenc.s -arch amd64,arm64 -arm64-promote-stack-slots -arm64-prefer-bmi2 -pkg=zstd

import (
	"flag"

	_ "github.com/klauspost/compress"

	. "github.com/honeycombio/avo/build"
	. "github.com/honeycombio/avo/operand"
	"github.com/honeycombio/avo/reg"
)

func main() {
	flag.Parse()
	Target() // Runs the generator once per architecture; see lowBits.

	ConstraintExpr("!noasm,gc")

	genEncodeSeqs("encodeSeqs_amd64", false)
	genEncodeSeqs("encodeSeqs_bmi2", true)
	Generate()
}

// seq struct offsets (verified by TestSeqEncAsm/layout):
//
//	litLen   uint32 @ 0
//	matchLen uint32 @ 4
//	offset   uint32 @ 8
//	llCode   uint8  @ 12
//	mlCode   uint8  @ 13
//	ofCode   uint8  @ 14
//	sizeof   = 16
//
// symbolTransform struct offsets (verified by TestSeqEncAsm/layout):
//
//	deltaNbBits    uint32 @ 0
//	deltaFindState int16  @ 4
//	outBits        uint8  @ 6
//	sizeof         = 8
func genEncodeSeqs(name string, bmi2 bool) {
	Package("github.com/klauspost/compress/zstd")
	TEXT(name, 0, "func(ctx *seqEncCtx)")
	Doc(name+" encodes a chunk of zstd sequences in reverse order into ctx.out.", "")
	Pragma("noescape")

	// Keep the 6 table base pointers in local stack slots. On amd64 this frees
	// the ctx pointer register so all 8 loop-carried values plus scratch fit
	// without spills; on arm64 -arm64-promote-stack-slots hoists all 6 slots
	// into R19..R24 for zero memory traffic on table bases inside the hot loop.
	ofTTSlot := AllocLocal(8)
	mlTTSlot := AllocLocal(8)
	llTTSlot := AllocLocal(8)
	ofTabSlot := AllocLocal(8)
	mlTabSlot := AllocLocal(8)
	llTabSlot := AllocLocal(8)

	seqsPtr := GP64()
	count := GP64()
	outPtr := GP64()
	bitCont := GP64()
	nBits := GP64()
	ofState := GP64()
	mlState := GP64()
	llState := GP64()

	{
		ctx := Dereference(Param("ctx"))
		Load(ctx.Field("seqs"), seqsPtr)
		Load(ctx.Field("count"), count)
		Load(ctx.Field("out").Base(), outPtr)
		outPos := GP64()
		Load(ctx.Field("outPos"), outPos)
		ADDQ(outPos, outPtr)
		Load(ctx.Field("bitCont"), bitCont)
		Load(ctx.Field("nBits"), nBits)
		Load(ctx.Field("ofState"), ofState)
		Load(ctx.Field("mlState"), mlState)
		Load(ctx.Field("llState"), llState)

		stash := func(field string, slot Mem) {
			tmp := GP64()
			Load(ctx.Field(field), tmp)
			MOVQ(tmp, slot)
		}
		stash("ofTT", ofTTSlot)
		stash("mlTT", mlTTSlot)
		stash("llTT", llTTSlot)
		stash("ofTab", ofTabSlot)
		stash("mlTab", mlTabSlot)
		stash("llTab", llTabSlot)
	}

	TESTQ(count, count)
	JLE(LabelRef(name + "_done"))

	// lowBits returns the low n bits of v, for n < 64. BZHI also defines larger
	// n, which costs a compare and select on arm64 that isn't needed here: n is
	// at most 16 for a state and 31 for extra bits.
	lowBits := func(n, v reg.GPVirtual) reg.GPVirtual {
		dst := GP64()
		if Target() == "arm64" {
			ARM64("MOVD $-1, %2; LSL %0, %2, %2; BIC %2, %1, %2", []Op{n, v}, []Op{dst})
		} else {
			BZHIQ(n, v, dst)
		}
		return dst
	}

	emitStateUpdate := func(codeDisp int, ttSlot, tabSlot Mem, state, outBits reg.GPVirtual) {
		code := GP64()
		MOVBQZX(Mem{Base: seqsPtr, Disp: codeDisp}, code)
		ttBase := GP64()
		MOVQ(ttSlot, ttBase)
		ttPtr := GP64()
		LEAQ(Mem{Base: ttBase, Index: code, Scale: 8}, ttPtr)

		if bmi2 {
			nbBits := GP64()
			MOVL(Mem{Base: ttPtr, Disp: 0}, nbBits.As32())
			ADDL(state.As32(), nbBits.As32())
			SHRL(U8(16), nbBits.As32())

			tmp := lowBits(nbBits, state)
			SHLXQ(nBits, tmp, tmp)
			ORQ(tmp, bitCont)
			ADDQ(nbBits, nBits)
			// Use 64-bit SHRXQ (not SHRXL) for arm64 lowering compatibility;
			// state is a zero-extended uint16 so bits 16..63 are already zero.
			SHRXQ(nbBits, state, state)
		} else {
			// Compute nbBitsOut directly in RCX so both masking and state shift reuse CL.
			MOVL(Mem{Base: ttPtr, Disp: 0}, reg.ECX)
			ADDL(state.As32(), reg.ECX)
			SHRL(U8(16), reg.ECX)

			// masked = state & ((1 << nbBitsOut) - 1); handles nbBitsOut == 0 cleanly.
			tmp := GP64()
			MOVQ(U64(1), tmp)
			SHLQ(reg.CL, tmp)
			DECQ(tmp)
			ANDQ(state, tmp)

			SHRQ(reg.CL, state)

			nbSaved := GP64()
			MOVQ(reg.RCX, nbSaved)
			MOVQ(nBits, reg.RCX)
			SHLQ(reg.CL, tmp)
			ORQ(tmp, bitCont)
			ADDQ(nbSaved, nBits)
		}

		delta := GP64()
		MOVWQSX(Mem{Base: ttPtr, Disp: 4}, delta)
		MOVBQZX(Mem{Base: ttPtr, Disp: 6}, outBits)
		ANDQ(U8(31), outBits)
		ADDQ(delta, state)

		tabPtr := GP64()
		MOVQ(tabSlot, tabPtr)
		MOVWQZX(Mem{Base: tabPtr, Index: state, Scale: 2}, state)
	}

	emitAddExtra := func(valDisp int, bits reg.GPVirtual) {
		val := GP64()
		MOVL(Mem{Base: seqsPtr, Disp: valDisp}, val.As32())
		if bmi2 {
			val = lowBits(bits, val)
			SHLXQ(nBits, val, val)
			ORQ(val, bitCont)
			ADDQ(bits, nBits)
		} else {
			mask := GP64()
			MOVQ(U64(1), mask)
			MOVQ(bits, reg.RCX)
			SHLQ(reg.CL, mask)
			DECQ(mask)
			ANDQ(mask, val)
			MOVQ(nBits, reg.RCX)
			SHLQ(reg.CL, val)
			ORQ(val, bitCont)
			ADDQ(bits, nBits)
		}
	}

	emitFlush := func() {
		MOVQ(bitCont, Mem{Base: outPtr})
		if bmi2 {
			nBytes := GP64()
			MOVQ(nBits, nBytes)
			SHRQ(U8(3), nBytes)
			ADDQ(nBytes, outPtr)
			ANDQ(U8(7), nBits)
			SHLQ(U8(3), nBytes)
			SHRXQ(nBytes, bitCont, bitCont)
		} else {
			MOVQ(nBits, reg.RCX)
			SHRQ(U8(3), reg.RCX)
			ADDQ(reg.RCX, outPtr)
			ANDQ(U8(7), nBits)
			SHLQ(U8(3), reg.RCX)
			SHRQ(reg.CL, bitCont)
		}
	}

	// Align loop head to 64 bytes; always emit PCALIGN before the label.
	PCALIGN(U8(64))
	Label(name + "_loop")

	Comment("Update OF, ML, LL FSE states and load extra-bit counts")
	ofBits := GP64()
	mlBits := GP64()
	llBits := GP64()
	emitStateUpdate(14, ofTTSlot, ofTabSlot, ofState, ofBits)
	emitStateUpdate(13, mlTTSlot, mlTabSlot, mlState, mlBits)
	emitStateUpdate(12, llTTSlot, llTabSlot, llState, llBits)

	Comment("Check if nBits + extraN fits in 64-bit bitCont without flushing")
	extraN := GP64()
	LEAQ(Mem{Base: llBits, Index: mlBits, Scale: 1}, extraN)
	ADDQ(ofBits, extraN)

	totalBits := GP64()
	LEAQ(Mem{Base: nBits, Index: extraN, Scale: 1}, totalBits)
	CMPQ(totalBits, U8(63))
	JA(LabelRef(name + "_flush_before_extra"))

	Label(name + "_add_extra")
	Comment("Emit litLen, matchLen, offset extra bits and flush full bytes")
	emitAddExtra(0, llBits)
	emitAddExtra(4, mlBits)
	emitAddExtra(8, ofBits)
	emitFlush()

	Label(name + "_next")
	SUBQ(U8(16), seqsPtr)
	SUBQ(U8(1), count)
	JNZ(LabelRef(name + "_loop"))

	Label(name + "_done")
	{
		ctx := Dereference(Param("ctx"))
		outBase := GP64()
		Load(ctx.Field("out").Base(), outBase)
		SUBQ(outBase, outPtr)
		Store(outPtr, ctx.Field("outPos"))
		Store(bitCont, ctx.Field("bitCont"))
		Store(nBits, ctx.Field("nBits"))
		Store(ofState.As16(), ctx.Field("ofState"))
		Store(mlState.As16(), ctx.Field("mlState"))
		Store(llState.As16(), ctx.Field("llState"))
	}
	RET()

	Label(name + "_flush_before_extra")
	Comment("Flush state bits before adding extra bits; split if extraN > 56")
	emitFlush()
	CMPQ(extraN, U8(56))
	JBE(LabelRef(name + "_add_extra"))

	// Only offsets over 24 bits get here: write ll + ml, flush, then offset.
	emitAddExtra(0, llBits)
	emitAddExtra(4, mlBits)
	emitFlush()
	emitAddExtra(8, ofBits)
	emitFlush()
	JMP(LabelRef(name + "_next"))
}
