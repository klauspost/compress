package main

//go:generate go run gen.go -out ../seqdec.s -arch amd64,arm64 -arm64-promote-stack-slots -arm64-pair-vector-moves -pkg=zstd

import (
	"fmt"
	"runtime"

	_ "github.com/klauspost/compress"

	. "github.com/honeycombio/avo/build"
	"github.com/honeycombio/avo/gotypes"
	. "github.com/honeycombio/avo/operand"
	"github.com/honeycombio/avo/reg"
)

// insert extra checks here and there.
const debug = false

// error reported when mo == 0 && ml > 0
const errorMatchLenOfsMismatch = 1

// error reported when ml > maxMatchLen
const errorMatchLenTooBig = 2

// error reported when mo > t or mo > s.windowSize
const errorMatchOffTooBig = 3

// error reported when the sum of literal lengths exceeds the literal buffer size
const errorNotEnoughLiterals = 4

// error reported when capacity of `out` is too small
const errorNotEnoughSpace = 5

// error reported when bits are overread.
const errorOverread = 6

const maxMatchLen = 131074

// compressedBlockOverAlloc mirrors the constant of the same name in the zstd
// package (they must agree): the number of extra bytes callers over-allocate
// so the extended copies may overrun a run by up to this many bytes minus one,
// and an empty literal run may read and write a full block past its position.
// The widest such copy is the non-overlapping match's first block, which
// overruns by up to matchFirstBlock-1 bytes (ml can be 1 after a history
// split), so this must be at least matchFirstBlock.
const compressedBlockOverAlloc = matchFirstBlock

// matchFirstBlock is the number of bytes the extended non-overlapping match
// copy writes unconditionally before looping in 32-byte steps. A multiple of
// 16, at least 32.
const matchFirstBlock = 32

// size of struct seqVals
const seqValsSize = 24

// prefetchDist is how many sequences ahead executeSimple prefetches the
// match source: the knee of a distance sweep on a Neoverse N1 (see
// executeSimple.generateProcedure). Whether the prefetch runs is decided
// per call by executeAsmContext.prefetch.
const prefetchDist = 8

func main() {
	ConstraintExpr("!noasm,gc")

	o := options{
		bmi2:     false,
		fiftysix: false,
		useSeqs:  true,
	}
	o.genDecodeSeqAsm("sequenceDecs_decode_amd64")
	o.fiftysix = true
	o.genDecodeSeqAsm("sequenceDecs_decode_56_amd64")
	o.bmi2 = true
	o.fiftysix = false
	o.genDecodeSeqAsm("sequenceDecs_decode_bmi2")
	o.fiftysix = true
	o.genDecodeSeqAsm("sequenceDecs_decode_56_bmi2")

	exec := executeSimple{
		useSeqs: true,
		safeMem: false,
	}
	exec.generateProcedure("sequenceDecs_executeSimple_amd64")
	exec.safeMem = true
	exec.generateProcedure("sequenceDecs_executeSimple_safe_amd64")

	decodeSync := decodeSync{}
	decodeSync.setBMI2(false)
	decodeSync.decode.fiftysix = false
	decodeSync.generateProcedure("sequenceDecs_decodeSync_amd64")
	decodeSync.decode.fiftysix = true
	decodeSync.generateProcedure("sequenceDecs_decodeSync_56_amd64")
	decodeSync.setBMI2(true)
	decodeSync.decode.fiftysix = false
	decodeSync.generateProcedure("sequenceDecs_decodeSync_bmi2")
	decodeSync.decode.fiftysix = true
	decodeSync.generateProcedure("sequenceDecs_decodeSync_56_bmi2")

	decodeSync.execute.safeMem = true
	decodeSync.decode.fiftysix = false
	decodeSync.setBMI2(false)
	decodeSync.generateProcedure("sequenceDecs_decodeSync_safe_amd64")
	decodeSync.setBMI2(true)
	decodeSync.generateProcedure("sequenceDecs_decodeSync_safe_bmi2")

	Generate()
}

func debugval(v Op) {
	value := reg.R15
	MOVQ(v, value)
	INT(Imm(3))
}

func debugval32(v Op) {
	value := reg.R15L
	MOVL(v, value)
	INT(Imm(3))
}

var assertCounter int

// assert will insert code if debug is enabled.
// The code should jump to 'ok' is assertion is success.
func assert(fn func(ok LabelRef)) {
	if debug {
		caller := [100]uintptr{0}
		runtime.Callers(2, caller[:])
		frame, _ := runtime.CallersFrames(caller[:]).Next()

		ok := fmt.Sprintf("assert_check_%d_ok_srcline_%d", assertCounter, frame.Line)
		fn(LabelRef(ok))
		// Emit several since delve is imprecise.
		INT(Imm(3))
		INT(Imm(3))
		Label(ok)
		assertCounter++
	}
}

type options struct {
	bmi2     bool
	fiftysix bool // Less than max 56 bits/loop
	useSeqs  bool // Generate code that uses the `seqs` auxiliary table

	// Set by generateBody once the frame is laid out.
	tableSlot     map[string]Mem // ctx.<table> base pointers, copied to locals at entry
	iterSlot      Mem            // ctx.iteration, kept in a local for the whole call
	litRemainSlot Mem            // ctx.litRemain, kept in a local for the whole call
	prevOffSlot   [3]Mem         // s.prevOffset[0..2], kept in locals when !useSeqs
}

func (o options) genDecodeSeqAsm(name string) {
	Package("github.com/klauspost/compress/zstd")
	TEXT(name, 0, "func(s *sequenceDecs, br *bitReader, ctx *decodeAsmContext) int")
	Doc(name+" decodes a sequence", "")
	Pragma("noescape")

	nop := func(ctx *executeSingleTripleContext, handleLoop func()) {}

	o.generateBody(name, nop)
}

func (o options) generateBody(name string, executeSingleTriple func(ctx *executeSingleTripleContext, handleLoop func())) {
	// registers used by `decode`
	brValue := GP64()
	brBitsRead := GP64()
	brOffset := GP64()
	llState := GP64()
	mlState := GP64()
	ofState := GP64()
	var seqBase reg.GPVirtual // allocated only when o.useSeqs is true

	// values used by `execute` (allocated only when o.useSeqs is false)
	ec := executeSingleTripleContext{}

	// 1. load bitReader (done once)
	brPointerStash := AllocLocal(8)
	{
		br := Dereference(Param("br"))
		brPointer := GP64()
		Load(br.Field("value"), brValue)
		Load(br.Field("bitsRead"), brBitsRead)
		Load(br.Field("in").Base(), brPointer)
		Load(br.Field("cursor"), brOffset)
		ADDQ(brOffset, brPointer) // Add current offset to read pointer.
		MOVQ(brPointer, brPointerStash)
	}

	// 2. load states (done once)
	var moP Mem
	var mlP Mem
	var llP Mem

	{
		ctx := Dereference(Param("ctx"))
		Load(ctx.Field("llState"), llState)
		Load(ctx.Field("mlState"), mlState)
		Load(ctx.Field("ofState"), ofState)

		// The table base pointers, iteration counter, and remaining literal
		// count live in ctx, and the loop cannot spare registers for them.
		// Reading them through ctx costs a dependent pair of loads (ctx from
		// the frame, then the field) at every use -- three tables plus two
		// counter accesses and one litRemain update per sequence. A local slot
		// is one load. iterSlot (when useSeqs) and litRemainSlot are written
		// back to ctx on every exit where the caller reads them (see
		// returnWithCode).
		o.tableSlot = make(map[string]Mem)
		for _, table := range []string{"llTable", "mlTable", "ofTable"} {
			tmp := GP64()
			Load(ctx.Field(table).Base(), tmp)
			slot := AllocLocal(8)
			MOVQ(tmp, slot)
			o.tableSlot[table] = slot
		}
		{
			tmp := GP64()
			Load(ctx.Field("iteration"), tmp)
			o.iterSlot = AllocLocal(8)
			MOVQ(tmp, o.iterSlot)
		}
		{
			tmp := GP64()
			Load(ctx.Field("litRemain"), tmp)
			o.litRemainSlot = AllocLocal(8)
			MOVQ(tmp, o.litRemainSlot)
		}

		if o.useSeqs {
			seqBase = GP64()
			Load(ctx.Field("seqs").Base(), seqBase)
			moP = Mem{Base: seqBase, Disp: 2 * 8} // Pointer to current mo
			mlP = Mem{Base: seqBase, Disp: 1 * 8} // Pointer to current ml
			llP = Mem{Base: seqBase, Disp: 0 * 8} // Pointer to current ll
		} else {
			moP = AllocLocal(8)
			mlP = AllocLocal(8)
			llP = AllocLocal(8)
			ec.moPtr = moP
			ec.mlPtr = mlP
			ec.llPtr = llP
			zero := GP64()
			XORQ(zero, zero)
			MOVQ(zero, moP)
			MOVQ(zero, mlP)
			MOVQ(zero, llP)

			ec.outBase = GP64()
			ec.outEndPtr = AllocLocal(8)
			ec.literals = GP64()
			ec.outPosition = GP64()
			ec.histLenPtr = AllocLocal(8)
			ec.histBasePtr = AllocLocal(8)
			ec.windowSizePtr = AllocLocal(8)

			loadField := func(field gotypes.Component, target Mem) {
				tmp := GP64()
				Load(field, tmp)
				MOVQ(tmp, target)
			}

			Load(ctx.Field("out").Base(), ec.outBase)
			loadField(ctx.Field("out").Cap(), ec.outEndPtr)
			Load(ctx.Field("literals").Base(), ec.literals)
			Load(ctx.Field("outPosition"), ec.outPosition)
			loadField(ctx.Field("windowSize"), ec.windowSizePtr)
			loadField(ctx.Field("history").Base(), ec.histBasePtr)
			loadField(ctx.Field("history").Len(), ec.histLenPtr)

			{
				tmp := GP64()
				MOVQ(ec.histLenPtr, tmp)
				ADDQ(tmp, ec.histBasePtr) // Note: we always copy from &hist[len(hist) - v]
			}

			Comment("Calculate pointer to s.out[cap(s.out)] (a past-end pointer)")
			ADDQ(ec.outBase, ec.outEndPtr)

			Comment("outBase += outPosition")
			ADDQ(ec.outPosition, ec.outBase)

		}
	}

	// Store previous offsets in registers (decode) or local slots (decodeSync).
	var offsets [3]reg.GPVirtual
	if o.useSeqs {
		s := Dereference(Param("s"))
		for i := range offsets {
			offsets[i] = GP64()
			po, err := s.Field("prevOffset").Index(i).Resolve()
			if err != nil {
				panic(err)
			}

			MOVQ(po.Addr, offsets[i])
		}
	} else {
		s := Dereference(Param("s"))
		tmp := GP64()
		for i := range o.prevOffSlot {
			po, err := s.Field("prevOffset").Index(i).Resolve()
			if err != nil {
				panic(err)
			}
			o.prevOffSlot[i] = AllocLocal(8)
			MOVQ(po.Addr, tmp)
			MOVQ(tmp, o.prevOffSlot[i])
		}
	}

	// MAIN LOOP:
	// Align the loop head (and so the function) to 64 bytes. Otherwise it
	// lands wherever the linker happens to place the function, and the same
	// code measured ±2% apart between builds that differed only in what
	// came before it. The padding runs once per call.
	PCALIGN(U8(64))
	Label(name + "_main_loop")

	{
		brPointer := GP64()
		MOVQ(brPointerStash, brPointer)

		Comment("Fill bitreader to have enough for the offset and match length.")
		o.bitreaderFill(name+"_fill", brValue, brBitsRead, brOffset, brPointer, LabelRef("error_overread"))

		Comment("Update offset")
		// Up to 32 extra bits
		o.updateLength(name+"_of_update", brValue, brBitsRead, ofState, moP)

		Comment("Update match length")
		// Up to 16 extra bits
		o.updateLength(name+"_ml_update", brValue, brBitsRead, mlState, mlP)

		// If we need more than 56 in total, we must refill here.
		if !o.fiftysix {
			Comment("Fill bitreader to have enough for the remaining")
			o.bitreaderFill(name+"_fill_2", brValue, brBitsRead, brOffset, brPointer, LabelRef("error_overread"))
		}

		Comment("Update literal length")
		// Up to 16 bits
		o.updateLength(name+"_ll_update", brValue, brBitsRead, llState, llP)

		Comment("Fill bitreader for state updates")
		MOVQ(brPointer, brPointerStash)
	}

	R14 := GP64()
	if o.bmi2 {
		MOVQ(ofState, reg.RAX)
		MOVBLZX(reg.RAX.As8H(), reg.RAX.As32())
		MOVQ(reg.RAX, R14)
	} else {
		MOVQ(ofState, R14) // copy ofState, its current value is needed below
		SHRQ(U8(8), R14)   // moB (from the ofState before its update)
		MOVBQZX(R14.As8(), R14)
	}

	// if ctx.iteration != 0, do update
	CMPQ(o.iterSlot, U8(0))
	JZ(LabelRef(name + "_skip_update"))

	// Update states, max tablelog 28
	{
		if o.bmi2 {
			// Get total number of bits (it is safe, as nBits is <= 9, thus 3*9 < 255)
			total := GP64()
			LEAQ(Mem{Base: llState, Index: mlState, Scale: 1}, total)
			ADDQ(ofState, total)
			MOVBQZX(total.As8(), total) // total = llState.As8() + mlState.As8() + ofState.As8()

			// Read `total` bits
			bits := o.getBits(total, brValue, brBitsRead)

			// Update states
			Comment("Update Offset State")
			{
				nBits := ofState // Note: SHRXQ uses lower 6 bits of shift amount and BZHIQ lower 8 bits of count
				lowBits := GP64()
				BZHIQ(nBits, bits, lowBits) // lowBits = bits & ((1 << nBits) - 1))
				SHRXQ(nBits, bits, bits)    // bits >>= nBits
				o.nextState(ofState, lowBits, "ofTable")
			}
			Comment("Update Match Length State")
			{
				nBits := mlState
				lowBits := GP64()
				BZHIQ(nBits, bits, lowBits) // lowBits = bits & ((1 << nBits) - 1))
				SHRXQ(nBits, bits, bits)    // lowBits >>= nBits
				o.nextState(mlState, lowBits, "mlTable")
			}
			Comment("Update Literal Length State")
			{
				nBits := llState
				lowBits := GP64()
				BZHIQ(nBits, bits, lowBits) // lowBits = bits & ((1 << nBits) - 1))
				o.nextState(llState, lowBits, "llTable")
			}
		} else {
			Comment("Update Literal Length State")
			o.updateState(llState, brValue, brBitsRead, "llTable")
			Comment("Update Match Length State")
			o.updateState(mlState, brValue, brBitsRead, "mlTable")
			Comment("Update Offset State")
			o.updateState(ofState, brValue, brBitsRead, "ofTable")
		}
	}
	Label(name + "_skip_update")

	Comment("Adjust offset")

	var offset reg.GPVirtual
	end := LabelRef(name + "_after_adjust")
	if o.useSeqs {
		offset = o.adjustOffset(name+"_adjust", moP, llP, R14, &offsets, end)
	} else {
		offset = o.adjustOffsetInMemory(name+"_adjust", moP, llP, R14, end)
	}
	Label(name + "_after_adjust")

	if o.useSeqs {
		MOVQ(offset, moP) // Store offset
	}

	Comment("Check values")
	ml := GP64()
	MOVQ(mlP, ml)
	ll := GP64()
	MOVQ(llP, ll)

	// Update length
	if o.useSeqs {
		length := GP64()
		LEAQ(Mem{Base: ml, Index: ll, Scale: 1}, length)
		s := Dereference(Param("s"))
		seqSizeP, err := s.Field("seqSize").Resolve()
		if err != nil {
			panic(err)
		}
		ADDQ(length, seqSizeP.Addr) // s.seqSize += ml + ll
	}
	// Otherwise every sequence advances outPosition by exactly ll + ml, so
	// the sum is recovered once at loop_finished from the position delta
	// instead of a load/add/store on s.seqSize per sequence. The caller reads
	// seqSize only on success.

	SUBQ(ll, o.litRemainSlot) // ctx.litRemain -= ll
	JS(LabelRef("error_not_enough_literals"))
	{
		// 	if ml > maxMatchLen {
		//		return fmt.Errorf("match len (%d) bigger than max allowed length", ml)
		//	}
		CMPQ(ml, U32(maxMatchLen))
		JA(LabelRef(name + "_error_match_len_too_big"))
	}
	{
		// 	if mo == 0 && ml > 0 {
		//		return fmt.Errorf("zero matchoff and matchlen (%d) > 0", ml)
		//	}
		TESTQ(offset, offset)
		JNZ(LabelRef(name + "_match_len_ofs_ok")) // mo != 0
		TESTQ(ml, ml)
		JNZ(LabelRef(name + "_error_match_len_ofs_mismatch"))
	}

	Label(name + "_match_len_ofs_ok")

	if !o.useSeqs {
		handleLoop := func() {
			JMP(LabelRef("handle_loop"))
		}

		// The checks above already hold ll, mo and ml in registers; hand
		// them over rather than reloading the three stack slots.
		ec.ll, ec.mo, ec.ml = ll, offset, ml
		executeSingleTriple(&ec, handleLoop)
	}

	Label("handle_loop")
	if o.useSeqs {
		ADDQ(U8(seqValsSize), seqBase)
	}

	DECQ(o.iterSlot)
	JNS(LabelRef(name + "_main_loop"))

	Label("loop_finished")

	// Store offsets
	if o.useSeqs {
		s := Dereference(Param("s"))
		for i := range offsets {
			po, _ := s.Field("prevOffset").Index(i).Resolve()
			MOVQ(offsets[i], po.Addr)
		}
	} else {
		s := Dereference(Param("s"))
		tmp := GP64()
		for i := range o.prevOffSlot {
			po, err := s.Field("prevOffset").Index(i).Resolve()
			if err != nil {
				panic(err)
			}
			MOVQ(o.prevOffSlot[i], tmp)
			MOVQ(tmp, po.Addr)
		}
	}

	// update bitreader state before returning
	br := Dereference(Param("br"))
	Store(brValue, br.Field("value"))
	Store(brBitsRead.As8(), br.Field("bitsRead"))
	Store(brOffset, br.Field("cursor"))

	if !o.useSeqs {
		Comment("s.seqSize += outPosition - ctx.outPosition")
		{
			ctx := Dereference(Param("ctx"))
			outPositionP, err := ctx.Field("outPosition").Resolve()
			if err != nil {
				panic(err)
			}
			s := Dereference(Param("s"))
			seqSizeP, err := s.Field("seqSize").Resolve()
			if err != nil {
				panic(err)
			}
			tmp := GP64()
			MOVQ(ec.outPosition, tmp)
			SUBQ(outPositionP.Addr, tmp) // ctx.outPosition is still the entry value
			ADDQ(tmp, seqSizeP.Addr)
		}

		Comment("Update the context")
		ctx := Dereference(Param("ctx"))
		Store(ec.outPosition, ctx.Field("outPosition"))

		// compute litPosition
		tmp := GP64()
		Load(ctx.Field("literals").Base(), tmp)
		SUBQ(tmp, ec.literals) // litPosition := current - initial literals pointer
		Store(ec.literals, ctx.Field("litPosition"))
	}

	Comment("Return success")
	o.returnWithCode(0)

	Comment("Return with match length error")
	{
		Label(name + "_error_match_len_ofs_mismatch")
		if !o.useSeqs {
			tmp := GP64()
			MOVQ(mlP, tmp)
			ctx := Dereference(Param("ctx"))
			Store(tmp, ctx.Field("ml"))
		}
		o.returnWithCode(errorMatchLenOfsMismatch)
	}

	Comment("Return with match too long error")
	{
		Label(name + "_error_match_len_too_big")
		if !o.useSeqs {
			ctx := Dereference(Param("ctx"))
			tmp := GP64()
			MOVQ(mlP, tmp)
			Store(tmp, ctx.Field("ml"))
		}
		o.returnWithCode(errorMatchLenTooBig)
	}

	Comment("Return with match offset too long error")
	{
		Label("error_match_off_too_big")
		if !o.useSeqs {
			ctx := Dereference(Param("ctx"))
			Store(offset, ctx.Field("mo"))
			Store(ec.outPosition, ctx.Field("outPosition"))
		}
		o.returnWithCode(errorMatchOffTooBig)
	}

	Comment("Return with not enough literals error")
	{
		Label("error_not_enough_literals")
		if !o.useSeqs {
			ctx := Dereference(Param("ctx"))
			tmp := GP64()
			MOVQ(llP, tmp)
			Store(tmp, ctx.Field("ll"))
		}
		// Note: litRemain is written back in returnWithCode.

		o.returnWithCode(errorNotEnoughLiterals)
	}

	Comment("Return with overread error")
	{
		Label("error_overread")
		o.returnWithCode(errorOverread)
	}

	if !o.useSeqs {
		Comment("Return with not enough output space error")
		Label("error_not_enough_space")
		{
			ctx := Dereference(Param("ctx"))
			tmp := GP64()
			MOVQ(llP, tmp)
			Store(tmp, ctx.Field("ll"))
			MOVQ(mlP, tmp)
			Store(tmp, ctx.Field("ml"))
			Store(ec.outPosition, ctx.Field("outPosition"))

			o.returnWithCode(errorNotEnoughSpace)
		}
	}
}

func (o options) returnWithCode(returnCode uint32) {
	ctx := Dereference(Param("ctx"))
	tmp := GP64()
	if o.useSeqs {
		// decode() locates the failing sequence from ctx.iteration.
		MOVQ(o.iterSlot, tmp)
		Store(tmp, ctx.Field("iteration"))
	}
	MOVQ(o.litRemainSlot, tmp)
	Store(tmp, ctx.Field("litRemain"))
	a, err := ReturnIndex(0).Resolve()
	if err != nil {
		panic(err)
	}
	MOVQ(U32(returnCode), a.Addr)
	RET()
}

// bitreaderFill will make sure at least 56 bits are available.
func (o options) bitreaderFill(name string, brValue, brBitsRead, brOffset, brPointer reg.GPVirtual, overread LabelRef) {
	// bitreader_fill begin
	CMPQ(brOffset, U8(8)) //  b.off >= 8
	JL(LabelRef(name + "_byte_by_byte"))

	off := GP64()
	MOVQ(brBitsRead, off)
	SHRQ(U8(3), off)                    // off = brBitsRead / 8
	SUBQ(off, brPointer)                // brPointer = brPointer - off
	MOVQ(Mem{Base: brPointer}, brValue) // brValue = brPointer[0]
	SUBQ(off, brOffset)                 // brOffset = brOffset - off
	ANDQ(U8(7), brBitsRead)             // brBitsRead = brBitsRead & 7
	JMP(LabelRef(name + "_end"))

	Label(name + "_byte_by_byte")
	CMPQ(brOffset, U8(0)) /* for b.off > 0 */
	JLE(LabelRef(name + "_check_overread"))

	CMPQ(brBitsRead, U8(7)) /* for brBitsRead > 7 */
	JLE(LabelRef(name + "_end"))

	SHLQ(U8(8), brValue) /* b.value << 8 | uint8(mem) */
	SUBQ(U8(1), brPointer)
	SUBQ(U8(1), brOffset)
	SUBQ(U8(8), brBitsRead)

	if false {
		// Appears slightly worse (AMD Zen2)
		MOVB(Mem{Base: brPointer}, brValue.As8L())
	} else {
		tmp := GP64()
		MOVBQZX(Mem{Base: brPointer}, tmp)
		ORQ(tmp, brValue)
	}
	JMP(LabelRef(name + "_byte_by_byte"))

	Label(name + "_check_overread")
	CMPQ(brBitsRead, U8(64))
	JA(overread)

	Label(name + "_end")
}

func (o options) updateLength(name string, brValue, brBitsRead, state reg.GPVirtual, out Mem) {
	if o.bmi2 {
		// Same branch-free shift math as the generic path, using 1-uop
		// non-destructive BMI2 SHLXQ/SHRXQ instead of 3-uop ROLQ CL and
		// MOVBLZX AH, ECX instead of 2-uop BEXTRQ. Both RAX and RCX are
		// pinned so neither operand needs a REX prefix (forbidden with AH).
		bits := GP64()
		MOVQ(state, reg.RAX)
		SHLXQ(brBitsRead, brValue, bits)        // bits = br.value << br.bitsRead
		SHRQ(U8(1), bits)                       // one bit of the 64-n shift, so the rest is 63-n
		MOVBLZX(reg.RAX.As8H(), reg.RCX.As32()) // RCX = n = addBits (byte #1 of state)
		SHRQ(U8(32), reg.RAX)                   // RAX = baseline (the higher dword of state)
		ADDQ(reg.RCX, brBitsRead)               // br.bitsRead += n
		XORQ(U8(63), reg.RCX)                   // RCX = 63 - n
		SHRXQ(reg.RCX, bits, bits)              // bits = br.getBits(n)
		ADDQ(bits, reg.RAX)                     // RAX = baseline + br.getBits(n)
		MOVQ(reg.RAX, out)                      // Store result
	} else {
		// Branch-free: the same value as bitReader.getBits for every n the
		// tables can hold (addBits is at most 30, see fseDecoder.transform),
		// including n == 0, which yields 0. Reading n bits from the top of
		// value<<bitsRead is a right shift by 64-n; splitting one bit off
		// into a fixed shift makes the variable shift 63-n, which stays in
		// range for n == 0 instead of degenerating to a shift by 64 that x86
		// and arm64 both mask to 0. The BMI2 twin never checked for overread
		// here either: the fill preceding each group of reads guarantees the
		// bits, and a stream that runs dry is reported at the next fill.
		BX := GP64()
		CX := reg.CL
		AX := reg.RAX
		MOVQ(state, AX.As64()) // So we can grab high bytes.
		MOVQ(brBitsRead, CX.As64())
		MOVQ(brValue, BX)
		SHLQ(CX, BX)    // BX = br.value << br.bitsRead
		SHRQ(U8(1), BX) // one bit of the 64-n shift, so the rest is 63-n
		// Zero-extending write: MOVBLZX is unconditionally correct, avoids the
		// partial-register merge, and lowers to a single fresh UBFX on arm64.
		MOVBLZX(AX.As8H(), CX.As32()) // CX = n = addBits (byte #1 of the state)
		SHRQ(U8(32), AX)              // AX = baseline (the higher dword of the state)
		ADDQ(CX.As64(), brBitsRead)   // br.bitsRead += n
		XORQ(U8(63), CX.As64())       // CX = 63 - n
		SHRQ(CX, BX)                  // BX = br.getBits(n)
		ADDQ(BX, AX)                  // AX = baseline + br.getBits(n)
		MOVQ(AX, out)                 // Store result
	}
}

func (o options) updateState(state, brValue, brBitsRead reg.GPVirtual, table string) {
	AX := GP64()
	MOVBQZX(state.As8(), AX) // AX = nBits
	// Check we have a reasonable nBits
	assert(func(ok LabelRef) {
		CMPQ(AX, U8(9))
		JBE(ok)
	})

	DX := GP64()
	MOVL(state.As32(), DX.As32()) // Clear the top 32 bits.
	SHRL(U8(16), DX.As32())

	{
		lowBits := o.getBits(AX, brValue, brBitsRead)
		// Check if below tablelog
		assert(func(ok LabelRef) {
			CMPQ(lowBits, U32(512))
			JB(ok)
		})
		ADDQ(lowBits, DX)
	}

	// Load table pointer
	tablePtr := GP64()
	Comment("Load ctx." + table)
	MOVQ(o.tableSlot[table], tablePtr)

	// Check if below tablelog
	assert(func(ok LabelRef) {
		CMPQ(DX, U32(512))
		JB(ok)
	})
	// Load new state
	MOVQ(Mem{Base: tablePtr, Index: DX, Scale: 8}, state)
}

func (o options) nextState(state, lowBits reg.GPVirtual, table string) {
	DX := GP64()
	MOVL(state.As32(), DX.As32()) // Clear the top 32 bits.
	SHRL(U8(16), DX.As32())

	ADDQ(lowBits, DX)

	// Load table pointer
	tablePtr := GP64()
	Comment("Load ctx." + table)
	MOVQ(o.tableSlot[table], tablePtr)

	// Check if below tablelog
	assert(func(ok LabelRef) {
		CMPQ(DX, U32(512))
		JB(ok)
	})
	// Load new state
	MOVQ(Mem{Base: tablePtr, Index: DX, Scale: 8}, state)
}

// getBits will return nbits bits from brValue. nBits must be below 64.
// Clobbers nBits.
func (o options) getBits(nBits, brValue, brBitsRead reg.GPVirtual) reg.GPVirtual {
	BX := GP64()

	if o.bmi2 {
		SHLXQ(brBitsRead, brValue, BX) // BX = br.value << br.bitsRead
		SHRQ(U8(1), BX)                // one bit of the 64-n shift, so the rest is 63-n
		ADDQ(nBits, brBitsRead)        // br.bitsRead += nBits
		XORQ(U8(63), nBits)            // nBits = 63 - nBits
		SHRXQ(nBits, BX, BX)           // BX = br.getBits(nBits)
	} else {
		// Same shape as updateLength: shift the wanted bits to the top, then
		// down by 64-n as a fixed 1 plus a variable 63-n, which is in range
		// for n == 0. That replaces the rotate and the (1<<n)-1 mask build,
		// and on arm64 lowers to plain three-operand shifts.
		CX := reg.CL
		MOVQ(brBitsRead, CX.As64())
		MOVQ(brValue, BX)
		SHLQ(CX, BX)
		SHRQ(U8(1), BX)
		ADDQ(nBits, brBitsRead)
		XORQ(U8(63), nBits) // 63 - n
		MOVQ(nBits, CX.As64())
		SHRQ(CX, BX)
	}
	return BX
}

func (o options) adjustOffset(name string, moP, llP Mem, offsetB reg.GPVirtual, offsets *[3]reg.GPVirtual, end LabelRef) (offset reg.GPVirtual) {
	offset = GP64()
	MOVQ(moP, offset)
	{
		// if offsetB > 1 {
		//     s.prevOffset[2] = s.prevOffset[1]
		//     s.prevOffset[1] = s.prevOffset[0]
		//     s.prevOffset[0] = offset
		//     return offset
		// }
		CMPQ(offsetB, U8(1))
		JBE(LabelRef(name + "_offsetB_1_or_0"))

		MOVQ(offsets[1], offsets[2]) //  s.prevOffset[2] = s.prevOffset[1]
		MOVQ(offsets[0], offsets[1]) // s.prevOffset[1] = s.prevOffset[0]
		MOVQ(offset, offsets[0])     // s.prevOffset[0] = offset
		JMP(end)
	}

	Label(name + "_offsetB_1_or_0")
	// if litLen == 0 {
	//     offset++
	// }
	{
		if true {
			CMPQ(llP, U32(0))
			JNE(LabelRef(name + "_offset_maybezero"))
			INCQ(offset)
			JMP(LabelRef(name + "_offset_nonzero"))
		} else {
			// No idea why this doesn't work:
			tmp := GP64()
			LEAQ(Mem{Base: offset, Disp: 1}, tmp)
			CMPQ(llP, U32(0))
			CMOVQEQ(tmp, offset)
		}

		// if offset == 0 {
		//     return s.prevOffset[0]
		// }
		{
			Label(name + "_offset_maybezero")
			TESTQ(offset, offset)
			JNZ(LabelRef(name + "_offset_nonzero"))
			MOVQ(offsets[0], offset)
			JMP(end)
		}
	}
	Label(name + "_offset_nonzero")
	{
		// if offset == 3 {
		//     temp = s.prevOffset[0] - 1
		// } else {
		//     temp = s.prevOffset[offset]
		// }
		temp := GP64()
		CMPQ(offset, U8(1))
		JB(LabelRef(name + "_zero"))
		JEQ(LabelRef(name + "_one"))
		CMPQ(offset, U8(2))
		JA(LabelRef(name + "_three"))
		JMP(LabelRef(name + "_two"))

		Label(name + "_zero")
		MOVQ(offsets[0], temp)
		JMP(LabelRef(name + "_test_temp_valid"))

		Label(name + "_one")
		MOVQ(offsets[1], temp)
		JMP(LabelRef(name + "_test_temp_valid"))

		Label(name + "_two")
		MOVQ(offsets[2], temp)
		JMP(LabelRef(name + "_test_temp_valid"))

		Label(name + "_three")
		LEAQ(Mem{Base: offsets[0], Disp: -1}, temp)

		Label(name + "_test_temp_valid")
		// if offset != 1 {
		//     s.prevOffset[2] = s.prevOffset[1]
		// }
		CMPQ(offset, U8(1))
		if false {
			JZ(LabelRef(name + "_skip"))
			MOVQ(offsets[1], offsets[2]) // s.prevOffset[2] = s.prevOffset[1]
			Label(name + "_skip")
		} else {
			CMOVQNE(offsets[1], offsets[2])
		}
		// s.prevOffset[1] = s.prevOffset[0]
		// s.prevOffset[0] = temp
		MOVQ(offsets[0], offsets[1])
		MOVQ(temp, offsets[0])
		MOVQ(temp, offset) // return temp
	}
	JMP(end)
	return offset
}

// adjustOffsetInMemory keeps prevOffset[0..2] in three 8-byte local stack slots
// (loaded from s.prevOffset in the prologue and written back at loop_finished).
// Every access is a fixed-offset 8-byte load/store so there is no store-to-load
// forwarding mismatch from mixing 8-byte and 16-byte accesses, and arm64 stack
// slot promotion can keep them in registers.
func (o options) adjustOffsetInMemory(name string, moP, llP Mem, offsetB reg.GPVirtual, end LabelRef) (offset reg.GPVirtual) {
	po0, po1, po2 := o.prevOffSlot[0], o.prevOffSlot[1], o.prevOffSlot[2]
	offset = GP64()
	MOVQ(moP, offset)
	{
		// if offsetB > 1 {
		//     po2 = po1
		//     po1 = po0
		//     po0 = offset
		//     return offset
		// }
		CMPQ(offsetB, U8(1))
		JBE(LabelRef(name + "_offsetB_1_or_0"))

		t0 := GP64()
		t1 := GP64()
		MOVQ(po1, t1)
		MOVQ(po0, t0)
		MOVQ(t1, po2)
		MOVQ(t0, po1)
		MOVQ(offset, po0)
		JMP(end)
	}

	Label(name + "_offsetB_1_or_0")
	// if litLen == 0 {
	//     offset++
	// }

	{
		CMPQ(llP, U32(0))
		JNE(LabelRef(name + "_offset_maybezero"))
		INCQ(offset)
		JMP(LabelRef(name + "_offset_nonzero"))

		// if offset == 0 {
		//     return po0
		// }
		{
			Label(name + "_offset_maybezero")
			TESTQ(offset, offset)
			JNZ(LabelRef(name + "_offset_nonzero"))
			MOVQ(po0, offset)
			JMP(end)
		}
	}
	Label(name + "_offset_nonzero")
	{
		// Offset is in {1, 2, 3}:
		//   1: temp = po1;     po2 unchanged
		//   2: temp = po2;     po2 = po1
		//   3: temp = po0 - 1; po2 = po1
		// Then po1 = po0; po0 = temp; return temp.
		assert(func(ok LabelRef) {
			CMPQ(offset, U32(0))
			JA(ok)
		})
		assert(func(ok LabelRef) {
			CMPQ(offset, U32(3))
			JBE(ok)
		})

		p0 := GP64()
		p1 := GP64()
		p2 := GP64()
		temp := GP64()
		MOVQ(po0, p0)
		MOVQ(po1, p1)
		MOVQ(po2, p2)
		LEAQ(Mem{Base: p0, Disp: -1}, temp) // case 3: po0 - 1
		CMPQ(offset, U8(2))
		CMOVQEQ(p2, temp) // case 2: po2
		CMOVQCS(p1, temp) // case 1 (< 2): po1
		CMOVQCC(p1, p2)   // offset != 1 (>= 2): po2 = po1
		MOVQ(p2, po2)
		MOVQ(p0, po1)
		MOVQ(temp, po0)
		MOVQ(temp, offset)
	}
	JMP(end)
	return offset
}

type executeSimple struct {
	useSeqs bool // Generate code that uses the `seqs` auxiliary table
	safeMem bool
}

func (e executeSimple) generateProcedure(name string) {
	Package("github.com/klauspost/compress/zstd")
	TEXT(name, 0, "func (ctx *executeAsmContext) bool")
	Doc(name+" implements the main loop of sequenceDecs.decode in x86 asm", "")
	Pragma("noescape")

	seqsBase := GP64()
	seqsLen := GP64()
	seqIndex := GP64()
	outBase := GP64()
	literals := GP64()
	outPosition := GP64()
	windowSize := GP64()
	histBase := GP64()
	histLen := GP64()

	// Match-source prefetch. seqVals already holds every sequence of the
	// block, so a running sum of ll+ml over the next prefetchDist entries
	// names the output position each future match is copied to, and that
	// position minus mo names its source. Touch the source (both halves of
	// a possibly line-straddling copy) prefetchDist sequences before the
	// copy needs it.
	//
	// The helper costs about a quarter of an iteration on data with nothing
	// to hide (small windows), so the caller switches it per call through
	// ctx.prefetch, which folds into the bound check below: with the
	// prefetch off, the end pointer is the start pointer and every helper
	// takes its skip branch.
	//
	// Register budget: the copy code already peaks at the full register
	// file and avo has no spilling, so any new loop-carried register is a
	// generate-time failure (seen with three, two and one). Nothing new is
	// loop-carried in a register. The prefetch cursor always sits exactly
	// 24*prefetchDist bytes ahead of seqsBase, so it is a displacement; the
	// loop-invariant end pointer and the running output position live in
	// stack slots, reloaded (and the latter stored back) by the helper, three
	// L1 accesses per sequence.
	//
	// A match whose offset reaches past the start of out lives in the
	// separate history buffer (streaming decode; DecodeAll keeps the whole
	// frame in out and never takes this path). Its source is histEnd -
	// (mo - pos), which is (q - mo) + (histEnd - outStart) for q the match's
	// absolute output pointer: a fixed offset from the in-out address, so
	// the helper redirects with one compare and one add. Left as garbage
	// addresses below out, those prefetches cost a page walk each and made
	// the small-block seqs.zip benchmark 70% slower.
	seqsEndSlot := AllocLocal(8)
	pfOutSlot := AllocLocal(8)
	outStartSlot := AllocLocal(8)
	histSkewSlot := AllocLocal(8)

	{
		ctx := Dereference(Param("ctx"))
		tmp := GP64()
		Load(ctx.Field("seqs").Len(), seqsLen)
		TESTQ(seqsLen, seqsLen)
		JZ(LabelRef("empty_seqs"))
		Load(ctx.Field("seqs").Base(), seqsBase)
		{
			Comment("seqsEnd = seqsBase + 24 * len(seqs) if ctx.prefetch, else seqsBase (prefetch off)")
			seqsEnd := GP64()
			MOVQ(seqsBase, seqsEnd)
			Load(ctx.Field("prefetch"), tmp)
			TESTQ(tmp, tmp)
			JZ(LabelRef("prefetch_off"))
			LEAQ(Mem{Base: seqsLen, Index: seqsLen, Scale: 2}, seqsEnd) // * 3
			SHLQ(U8(3), seqsEnd)                                        // * 8
			ADDQ(seqsBase, seqsEnd)
			Label("prefetch_off")
			MOVQ(seqsEnd, seqsEndSlot)
		}
		Load(ctx.Field("seqIndex"), seqIndex)
		Load(ctx.Field("out").Base(), outBase)
		Load(ctx.Field("literals").Base(), literals)
		Load(ctx.Field("outPosition"), outPosition)
		Load(ctx.Field("windowSize"), windowSize)
		Load(ctx.Field("history").Base(), histBase)
		Load(ctx.Field("history").Len(), histLen)

		ADDQ(histLen, histBase) // Note: we always copy from &hist[len(hist) - v]

		Comment("seqsBase += 24 * seqIndex")
		LEAQ(Mem{Base: seqIndex, Index: seqIndex, Scale: 2}, tmp) // * 3
		SHLQ(U8(3), tmp)                                          // * 8
		ADDQ(tmp, seqsBase)

		Comment("outBase += outPosition")
		ADDQ(outPosition, outBase)
	}

	var prefetch func(n int, alignAfter bool)
	{
		MOVQ(outBase, pfOutSlot)
		{
			t := GP64()
			MOVQ(outBase, t)
			SUBQ(outPosition, t) // &out[0]
			MOVQ(t, outStartSlot)
			NEGQ(t)
			ADDQ(histBase, t) // histEnd - &out[0]
			MOVQ(t, histSkewSlot)
		}
		// prefetch touches the source of the sequence n entries past
		// seqsBase, if there is one, and advances the pending output
		// position past it. alignAfter aligns the instruction after it, which
		// is where its skip label lands.
		prefetch = func(n int, alignAfter bool) {
			skip := fmt.Sprintf("prefetch_skip_%d", n)
			seq := Mem{Base: seqsBase, Disp: n * seqValsSize}
			v := GP64()
			t := GP64()
			MOVQ(seqsEndSlot, v)
			LEAQ(seq, t)
			CMPQ(t, v)
			JAE(LabelRef(skip))
			inOut := fmt.Sprintf("prefetch_in_out_%d", n)
			w := GP64()
			MOVQ(pfOutSlot, t)
			MOVQ(seq.Offset(0*8), v) // ll
			ADDQ(v, t)               // t = the match's output pointer
			MOVQ(t, w)
			MOVQ(seq.Offset(2*8), v) // mo
			SUBQ(v, w)               // w = its source, if inside out
			MOVQ(outStartSlot, v)
			CMPQ(w, v)
			JAE(LabelRef(inOut))
			MOVQ(histSkewSlot, v)
			ADDQ(v, w) // redirect into the history buffer
			Label(inOut)
			PREFETCHT0(Mem{Base: w})
			PREFETCHT0(Mem{Base: w, Disp: 64})
			MOVQ(seq.Offset(1*8), v) // ml
			ADDQ(v, t)               // past the match
			MOVQ(t, pfOutSlot)
			if alignAfter {
				// PCALIGN goes before the label, never after it: a label on
				// a PCALIGN makes the amd64 assembler jump to the wrong place
				// (Go 1.25 and older, golang/go#74648) or loop forever when
				// it has to widen a branch (Go 1.26 and newer).
				PCALIGN(U8(64))
			}
			Label(skip)
		}
		Comment("Prime the prefetch window")
		// The last one aligns the loop head to 64 bytes; see generateBody.
		for n := 0; n < prefetchDist; n++ {
			prefetch(n, n == prefetchDist-1)
		}
	}

	Label("main_loop")
	prefetch(prefetchDist, false)

	moPtr := Mem{Base: seqsBase, Disp: 2 * 8}
	mlPtr := Mem{Base: seqsBase, Disp: 1 * 8}
	llPtr := Mem{Base: seqsBase, Disp: 0 * 8}

	// generates the loop tail
	handleLoop := func() {
		ADDQ(U8(seqValsSize), seqsBase) // seqs += sizeof(seqVals)
		INCQ(seqIndex)
		CMPQ(seqIndex, seqsLen)
		JB(LabelRef("main_loop"))
	}

	ctx := executeSingleTripleContext{
		llPtr:       llPtr,
		moPtr:       moPtr,
		mlPtr:       mlPtr,
		literals:    literals,
		outBase:     outBase,
		outPosition: outPosition,
		histBase:    histBase,
		histLen:     histLen,
		windowSize:  windowSize,
	}

	e.executeSingleTriple(&ctx, handleLoop)

	Label("handle_loop")
	handleLoop()

	ret, err := ReturnIndex(0).Resolve()
	if err != nil {
		panic(err)
	}

	returnValue := func(val int) {

		Comment("Return value")
		MOVB(U8(val), ret.Addr)

		Comment("Update the context")
		ctx := Dereference(Param("ctx"))
		Store(seqIndex, ctx.Field("seqIndex"))
		Store(outPosition, ctx.Field("outPosition"))

		// litPosition := current - initial literals pointer
		litField, _ := ctx.Field("literals").Base().Resolve()
		SUBQ(litField.Addr, literals)
		Store(literals, ctx.Field("litPosition"))
	}
	Label("loop_finished")
	returnValue(1)
	RET()

	Label("error_match_off_too_big")
	returnValue(0)
	RET()

	Label("empty_seqs")
	Comment("Return value")
	MOVB(U8(1), ret.Addr)
	RET()
}

type executeSingleTripleContext struct {
	// common values
	llPtr Mem
	moPtr Mem
	mlPtr Mem

	literals    reg.GPVirtual
	outBase     reg.GPVirtual
	outPosition reg.GPVirtual

	// ll, mo and ml, when the caller already holds them in registers;
	// otherwise nil and loaded from the pointers above.
	ll, mo, ml reg.GPVirtual

	// values used when useSeqs is true
	histBase   reg.GPVirtual
	histLen    reg.GPVirtual
	windowSize reg.GPVirtual

	// values used when useSeqs is false
	outEndPtr     Mem // pointer to s.out[cap(s.out)]
	histBasePtr   Mem
	histLenPtr    Mem
	windowSizePtr Mem
}

// executeSingleTriple performs copy from literals and history according
// to the decoded values ll, mo and ml.
func (e executeSimple) executeSingleTriple(c *executeSingleTripleContext, handleLoop func()) {
	ll, mo, ml := c.ll, c.mo, c.ml
	if ll == nil {
		ll = GP64()
		MOVQ(c.llPtr, ll)
	}
	if mo == nil {
		mo = GP64()
		MOVQ(c.moPtr, mo)
	}
	if ml == nil {
		ml = GP64()
		MOVQ(c.mlPtr, ml)
	}

	if !e.useSeqs {
		Comment("Check if we have enough space in s.out")
		{
			// baseAfterCopy = ll + ml + c.outBase (+ compressedBlockOverAlloc
			// on the unsafe path, folded into the LEAQ displacement below).
			//
			// The extended copies below write in 16-byte blocks and overrun
			// the logical end by up to compressedBlockOverAlloc-1 bytes.
			// Reserve that margin so the overrun stays within cap(s.out);
			// otherwise a stream whose decoded length lands inside the
			// over-allocation slack passes this check yet writes past cap.
			addMargin := 0
			if !e.safeMem {
				addMargin = compressedBlockOverAlloc
			}
			baseAfterCopy := GP64()
			LEAQ(Mem{Base: ll, Index: ml, Scale: 1, Disp: addMargin}, baseAfterCopy)
			ADDQ(c.outBase, baseAfterCopy)
			CMPQ(baseAfterCopy, c.outEndPtr)
			JA(LabelRef("error_not_enough_space"))
		}
	}

	Comment("Copy literals")
	Label("copy_literals")
	{
		if e.safeMem {
			TESTQ(ll, ll)
			JZ(LabelRef("check_offset"))
			e.copyMemoryPrecise("1", c.literals, c.outBase, ll, 1)
		} else {
			// Measured on the benchdecoder corpus, 68% of sequences have no
			// literals and 99% have at most 16, so the zero test is a
			// poorly predicted branch and the block loop nearly always runs
			// exactly once. Copy the first block unconditionally -- an
			// empty run copies 16 bytes of slack that the match copy then
			// overwrites -- and loop only for the long tail. The literal
			// buffer has compressedBlockOverAlloc readable bytes past its
			// end and the output has the same slack past ll+ml (see
			// useSafeDecodeSync / executeSimple), which covers the ll == 0
			// read and write.
			e.copyMemoryND16("1", c.literals, c.outBase, ll)
			ADDQ(ll, c.literals)
			ADDQ(ll, c.outBase)
		}
		ADDQ(ll, c.outPosition)
	}

	Comment("Malformed input if seq.mo > t+len(hist) || seq.mo > s.windowSize)")
	{
		Label("check_offset")

		tmp := GP64()
		if e.useSeqs {
			LEAQ(Mem{Base: c.outPosition, Index: c.histLen, Scale: 1}, tmp)
		} else {
			MOVQ(c.outPosition, tmp)
			ADDQ(c.histLenPtr, tmp)
		}
		CMPQ(mo, tmp)
		JG(LabelRef("error_match_off_too_big"))

		if e.useSeqs {
			CMPQ(mo, c.windowSize)
		} else {
			CMPQ(mo, c.windowSizePtr)
		}
		JG(LabelRef("error_match_off_too_big"))
	}

	Comment("Copy match from history")
	{
		v := GP64()
		MOVQ(mo, v)

		// v := seq.mo - outPosition
		SUBQ(c.outPosition, v)
		JLS(LabelRef("copy_match")) // do nothing if v <= 0

		// v := seq.mo - t; v > 0 {
		//     start := len(hist) - v
		//     ...
		// }
		assert(func(ok LabelRef) {
			if e.useSeqs {
				TESTQ(c.histLen, c.histLen)
			} else {
				t := GP64()
				MOVQ(c.histLenPtr, t)
				TESTQ(t, t)
			}
			JNZ(ok)
		})
		ptr := GP64()
		if e.useSeqs {
			MOVQ(c.histBase, ptr)
		} else {
			MOVQ(c.histBasePtr, ptr)
		}
		SUBQ(v, ptr) // ptr := &hist[len(hist) - v]
		CMPQ(ml, v)
		JG(LabelRef("copy_all_from_history"))
		/*  if ml <= v {
		        copy(out[outPosition:], hist[start:start+seq.ml])
		        t += seq.ml
		        continue
		    }
		*/
		// We know ml will be at least 3, since we didn't copy anything yet.
		e.copyMemoryPrecise("4", ptr, c.outBase, ml, 3)
		ADDQ(ml, c.outPosition)
		// Note: for the current go tests this branch is taken in 99.53% cases,
		//       this is why we repeat a little code here.
		handleLoop()
		JMP(LabelRef("loop_finished"))

		Label("copy_all_from_history")
		/*  if seq.ml > v {
		        // Some goes into current block.
		        // Copy remainder of history
		        copy(out[outPosition:], hist[start:])
		        outPosition += v
		        seq.ml -= v
		    }
		*/
		e.copyMemoryPrecise("5", ptr, c.outBase, v, 1)
		ADDQ(v, c.outPosition)
		SUBQ(v, ml)
		// ml cannot be 0, since we only jump here is ml > v.
		// Copy rest from current block.
	}

	Comment("Copy match from the current buffer")
	Label("copy_match")
	{
		src := GP64()
		MOVQ(c.outBase, src)
		SUBQ(mo, src) // src = &s.out[t - mo]

		// start := t - mo
		// if ml <= t-start {
		//     // no overlap
		// } else {
		//     // overlapping copy
		// }
		//
		// Note: ml <= t - start
		//       ml <= t - (t - mo)
		//       ml <= mo
		Comment("ml <= mo")
		CMPQ(ml, mo)
		JA(LabelRef("copy_overlapping_match"))

		Comment("Copy non-overlapping match")
		{
			ADDQ(ml, c.outPosition)
			if e.safeMem {
				e.copyMemoryPrecise("2", src, c.outBase, ml, 1)
			} else {
				// The match length decides how many blocks to copy, and on
				// data compressed at SpeedBetterCompression 35-80% of matches
				// are longer than 16 bytes, so a short first block leaves a
				// poorly predicted exit branch on most sequences. Copy
				// matchFirstBlock bytes straight-line, then loop in 32-byte
				// steps; fewer distinct trip counts mean fewer mispredicts.
				//
				// All loads are issued before any store, so the copy is
				// correct for every ml <= mo even when the block reaches
				// into bytes this copy writes: everything past ml is
				// garbage that later output overwrites. The overrun is
				// covered by compressedBlockOverAlloc.
				var ts []reg.VecVirtual
				for i := 0; i < matchFirstBlock/16; i++ {
					t := XMM()
					MOVUPS(Mem{Base: src, Disp: 16 * i}, t)
					ts = append(ts, t)
				}
				for i, t := range ts {
					MOVUPS(t, Mem{Base: c.outBase, Disp: 16 * i})
				}
				CMPQ(ml, U8(matchFirstBlock))
				JA(LabelRef("copy_2_long"))
				ADDQ(ml, c.outBase)
				JMP(LabelRef("handle_loop"))

				Label("copy_2_long")
				dst := GP64()
				LEAQ(Mem{Base: c.outBase, Disp: matchFirstBlock}, dst)
				ADDQ(ml, c.outBase)
				ADDQ(U8(matchFirstBlock), src)
				SUBQ(U8(matchFirstBlock), ml)
				e.copyMemory32("2", src, dst, ml)
			}

			JMP(LabelRef("handle_loop"))
		}

		Comment("Copy overlapping match")
		Label("copy_overlapping_match")
		{
			ADDQ(ml, c.outPosition)
			// With an offset of at least 16, each 16-byte block reads only
			// bytes written before it, so it can be copied in blocks like a
			// non-overlapping match. Repeated content (logs, duplicated
			// documents) is mostly long overlapping matches at such offsets;
			// shorter offsets are rare and are copied byte by byte.
			CMPQ(mo, U8(16))
			JB(LabelRef("copy_slow_3"))
			if !e.safeMem {
				dst := GP64()
				MOVQ(c.outBase, dst)
				ADDQ(ml, c.outBase)
				e.copyMemory("3", src, dst, ml)
				JMP(LabelRef("handle_loop"))
			} else {
				// ml > mo >= 16, so there is at least one whole block.
				t := XMM()
				Label("copy_3_blocks")
				MOVUPS(Mem{Base: src}, t)
				MOVUPS(t, Mem{Base: c.outBase})
				ADDQ(U8(16), src)
				ADDQ(U8(16), c.outBase)
				SUBQ(U8(16), ml)
				CMPQ(ml, U8(16))
				JAE(LabelRef("copy_3_blocks"))
				TESTQ(ml, ml)
				JZ(LabelRef("handle_loop"))
			}
			e.copyOverlappedMemory("3", src, c.outBase, ml)
		}
	}
}

// copyMemory will copy memory in blocks of 16 bytes,
// overwriting up to 15 extra bytes.
// src and dst are updated. length will be zero or less.
func (e executeSimple) copyMemory(suffix string, src, dst, length reg.GPVirtual) {
	label := "copy_" + suffix

	Label(label)
	t := XMM()
	MOVUPS(Mem{Base: src}, t)
	MOVUPS(t, Mem{Base: dst})
	ADDQ(U8(16), src)
	ADDQ(U8(16), dst)
	SUBQ(U8(16), length)
	// jump if (CF == 0 and ZF == 0).
	JHI(LabelRef(label))
}

// copyMemory32 is copyMemory in 32-byte steps (two loads, then two stores),
// overwriting up to 31 extra bytes.
func (e executeSimple) copyMemory32(suffix string, src, dst, length reg.GPVirtual) {
	label := "copy_" + suffix

	Label(label)
	t0, t1 := XMM(), XMM()
	MOVUPS(Mem{Base: src}, t0)
	MOVUPS(Mem{Base: src, Disp: 16}, t1)
	MOVUPS(t0, Mem{Base: dst})
	MOVUPS(t1, Mem{Base: dst, Disp: 16})
	ADDQ(U8(32), src)
	ADDQ(U8(32), dst)
	SUBQ(U8(32), length)
	// jump if (CF == 0 and ZF == 0).
	JHI(LabelRef(label))
}

// copyMemoryND16 copies the first 16-byte block unconditionally and the
// remaining blocks only when length > 16, so the common short case has one
// not-taken branch and no loop. It overwrites up to 16 bytes past length
// (a zero length still copies one block). All parameters are preserved.
func (e executeSimple) copyMemoryND16(suffix string, src, dst, length reg.GPVirtual) {
	label := "copy_" + suffix
	end := LabelRef(label + "_end")

	t := XMM()
	MOVUPS(Mem{Base: src}, t)
	MOVUPS(t, Mem{Base: dst})
	CMPQ(length, U8(16))
	JBE(end)

	ofs := GP64()
	s := Mem{Base: src, Index: ofs, Scale: 1}
	d := Mem{Base: dst, Index: ofs, Scale: 1}
	MOVQ(U32(16), ofs)
	Label(label)
	MOVUPS(s, t)
	MOVUPS(t, d)
	ADDQ(U8(16), ofs)
	CMPQ(ofs, length)
	JB(LabelRef(label))
	Label(label + "_end")
}

// copyMemoryPrecise will copy memory in blocks of 16 bytes,
// without overreading. It adds length to src and dst,
// preserving length.
func (e executeSimple) copyMemoryPrecise(suffix string, src, dst, length reg.GPVirtual, minLength int) {
	assert(func(ok LabelRef) {
		// if length >= minLength, ok
		CMPQ(length, U8(minLength))
		JAE(ok)
	})
	if minLength == 0 {
		TESTQ(length, length)
		JZ(LabelRef("copy_" + suffix + "_end"))
	}
	n := GP64()
	MOVQ(length, n)
	SUBQ(U8(16), n)
	JB(LabelRef("copy_" + suffix + "_small"))

	// If length >= 16, copy blocks of 16 bytes and handle any remainder
	// by a block copy that overlaps with the last full block.
	{
		t := XMM()

		loop := "copy_" + suffix + "_loop"
		Label(loop)
		{
			MOVUPS(Mem{Base: src}, t)
			MOVUPS(t, Mem{Base: dst})
			ADDQ(U8(16), src)
			ADDQ(U8(16), dst)
			SUBQ(U8(16), n)
			JAE(LabelRef(loop))
		}

		// n is now the range [-16,-1].
		// -16 means we copy the entire last block again.
		// That should happen about 1/16th of the time,
		// so we don't bother to check for it.
		LEAQ(Mem{Base: src, Index: n, Disp: 16, Scale: 1}, src)
		LEAQ(Mem{Base: dst, Index: n, Disp: 16, Scale: 1}, dst)
		MOVUPS(Mem{Base: src, Disp: -16}, t)
		MOVUPS(t, Mem{Base: dst, Disp: -16})

		JMP(LabelRef("copy_" + suffix + "_end"))
	}

	Label("copy_" + suffix + "_small")
	{
		name := "copy_" + suffix + "_"
		end := LabelRef("copy_" + suffix + "_end")
		CMPQ(length, U8(3))
		JE(LabelRef(name + "move_3"))
		if minLength < 3 {
			JB(LabelRef(name + "move_1or2"))
		}
		CMPQ(length, U8(8))
		JB(LabelRef(name + "move_4through7"))
		JMP(LabelRef(name + "move_8through16"))
		AX, CX := GP64(), GP64()

		if minLength < 3 {
			Label(name + "move_1or2")
			MOVB(Mem{Base: src}, AX.As8())
			MOVB(Mem{Base: src, Disp: -1, Index: length, Scale: 1}, CX.As8())
			MOVB(AX.As8(), Mem{Base: dst})
			MOVB(CX.As8(), Mem{Base: dst, Disp: -1, Index: length, Scale: 1})
			ADDQ(length, src)
			ADDQ(length, dst)
			JMP(end)
		}

		Label(name + "move_3")
		MOVWQZX(Mem{Base: src}, AX.As64())
		MOVB(Mem{Base: src, Disp: 2}, CX.As8())
		MOVW(AX.As16(), Mem{Base: dst})
		MOVB(CX.As8(), Mem{Base: dst, Disp: 2})
		ADDQ(length, src)
		ADDQ(length, dst)
		JMP(end)

		Label(name + "move_4through7")
		MOVL(Mem{Base: src}, AX.As32())
		MOVL(Mem{Base: src, Disp: -4, Index: length, Scale: 1}, CX.As32())
		MOVL(AX.As32(), Mem{Base: dst})
		MOVL(CX.As32(), Mem{Base: dst, Disp: -4, Index: length, Scale: 1})
		ADDQ(length, src)
		ADDQ(length, dst)
		JMP(end)

		Label(name + "move_8through16")
		MOVQ(Mem{Base: src}, AX)
		MOVQ(Mem{Base: src, Disp: -8, Index: length, Scale: 1}, CX)
		MOVQ(AX, Mem{Base: dst})
		MOVQ(CX, Mem{Base: dst, Disp: -8, Index: length, Scale: 1})
		ADDQ(length, src)
		ADDQ(length, dst)
		JMP(end)
	}
	Label("copy_" + suffix + "_end")
}

// copyOverlappedMemory will copy one byte at the time from src to dst.
// src and dst are updated. length will be zero.
func (e executeSimple) copyOverlappedMemory(suffix string, src, dst, length reg.GPVirtual) {
	label := "copy_slow_" + suffix
	tmp := GP64()

	Label(label)
	MOVBQZX(Mem{Base: src}, tmp) // fresh full-register def; avoids a false RMW dependency on tmp's stale upper bits across iterations
	MOVB(tmp.As8(), Mem{Base: dst})
	INCQ(src)
	INCQ(dst)
	DECQ(length)
	JNZ(LabelRef(label))
}

type decodeSync struct {
	decode  options
	execute executeSimple
}

func (d *decodeSync) setBMI2(flag bool) {
	d.decode.bmi2 = flag
}

func (d *decodeSync) generateProcedure(name string) {
	Package("github.com/klauspost/compress/zstd")
	TEXT(name, 0, "func (s *sequenceDecs, br *bitReader, ctx *decodeSyncAsmContext) int")
	Doc(name+" implements the main loop of sequenceDecs.decodeSync in x86 asm", "")
	Pragma("noescape")

	d.decode.generateBody(name, d.execute.executeSingleTriple)
}
