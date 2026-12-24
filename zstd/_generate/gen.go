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

// error reported when mo > t or mo > s.windowSize
const errorMatchOffTooBig = 3

// error reported when the sum of literal lengths exceeds the literal buffer size
const errorNotEnoughLiterals = 4

// error reported when capacity of `out` is too small
const errorNotEnoughSpace = 5

// error reported when bits are overread.
const errorOverread = 6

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

	Target() // Runs the generator once per architecture; see readBits.

	o := options{
		bmi2:    false,
		useSeqs: true,
	}
	o.genDecodeSeqAsm("sequenceDecs_decode_amd64")
	o.bmi2 = true
	o.genDecodeSeqAsm("sequenceDecs_decode_bmi2")

	exec := executeSimple{
		useSeqs: true,
		safeMem: false,
	}
	exec.generateProcedure("sequenceDecs_executeSimple_amd64")
	exec.safeMem = true
	exec.generateProcedure("sequenceDecs_executeSimple_safe_amd64")

	decodeSync := decodeSync{}
	decodeSync.setBMI2(false)
	decodeSync.generateProcedure("sequenceDecs_decodeSync_amd64")
	decodeSync.setBMI2(true)
	decodeSync.generateProcedure("sequenceDecs_decodeSync_bmi2")

	decodeSync.execute.safeMem = true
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
	bmi2    bool
	useSeqs bool // Generate code that uses the `seqs` auxiliary table

	// Set by generateBody once the frame is laid out.
	tableSlot map[string]Mem // ctx.<table> base pointers, copied to locals at entry
	iterSlot  Mem            // ctx.iteration, kept in a local for the whole call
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
	br := bitReader{bmi2: o.bmi2, base: GP64(), pos: GP64(), first: AllocLocal(8)}
	llState := GP64()
	mlState := GP64()
	ofState := GP64()
	var seqBase reg.GPVirtual // allocated only when o.useSeqs is true

	// values used by `execute` (allocated only when o.useSeqs is false)
	ec := executeSingleTripleContext{}

	// 1. load bitReader (done once)
	{
		p := Dereference(Param("br"))
		Load(p.Field("in").Base(), br.base)
		first, tmp := GP64(), GP64()
		Load(p.Field("value"), first)
		Load(p.Field("in").Len(), tmp)
		CMPQ(tmp, U8(8))
		JB(LabelRef(name + "_short"))
		MOVQ(Mem{Base: br.base}, first)
		Label(name + "_short")
		MOVQ(first, br.first)
		Load(p.Field("cursor"), br.pos)
		Load(p.Field("bitsRead"), tmp)
		SHLQ(U8(3), br.pos)
		SUBQ(tmp, br.pos)
		ADDQ(U8(64-minBits), br.pos)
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

		// The table base pointers and the iteration counter live in ctx, and
		// the loop cannot spare registers for them. Reading them through ctx
		// costs a dependent pair of loads (ctx from the frame, then the field)
		// at every use -- three tables plus two counter accesses per
		// sequence. A local slot is one load. The counter is written back to
		// ctx on every exit where the caller reads it (see returnWithCode).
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

	// Store previous offsets in registers.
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
	}

	// MAIN LOOP:
	// Align the loop head (and so the function) to 64 bytes. Otherwise it
	// lands wherever the linker happens to place the function, and the same
	// code measured ±2% apart between builds that differed only in what
	// came before it. The padding runs once per call.
	PCALIGN(U8(64))
	Label(name + "_main_loop")

	Comment("Fill the bit reader")
	value, left := br.fill(name + "_fill")
	Label(name + "_fill_end")

	Comment("Update offset")
	// Up to 30 extra bits
	br.updateLength(value, left, ofState, moP)

	Comment("Update match length")
	// Up to 16 extra bits
	br.updateLength(value, left, mlState, mlP)

	Comment("Update literal length")
	// Up to 16 extra bits
	br.updateLength(value, left, llState, llP)

	Comment("Add up the bits of all three")
	// Neither sum carries out of its byte.
	sum := GP64()
	LEAQ(Mem{Base: llState, Index: mlState, Scale: 1}, sum)
	ADDQ(ofState, sum)
	extra := GP64()
	MOVQ(sum, extra)
	SHRQ(U8(8), extra)
	MOVBQZX(extra.As8(), extra)

	// The state updates take up to 27 more bits. If the three numbers took so
	// many that those may be missing, which is rare, read the last number again
	// out of line, after another fill.
	CMPQ(extra, U8(minBits-maxStateBits))
	JA(LabelRef(name + "_refill"))
	SUBQ(extra, br.pos)
	Label(name + "_refilled")

	R14 := GP64()
	MOVQ(ofState, R14) // moB, from the ofState before its update
	SHRQ(U8(8), R14)
	MOVBQZX(R14.As8(), R14)

	// if ctx.iteration != 0, do update
	CMPQ(o.iterSlot, U8(0))
	JZ(LabelRef(name + "_skip_update"))

	// Update the states. The offset's bits are the last, so the lowest.
	{
		bits := GP64()
		MOVBQZX(sum.As8(), bits)
		SUBQ(bits, br.pos)
		SUBQ(bits, left)
		Comment("Update Offset State")
		br.updateState(value, left, ofState, o.tableSlot["ofTable"])
		Comment("Update Match Length State")
		br.updateState(value, left, mlState, o.tableSlot["mlTable"])
		Comment("Update Literal Length State")
		br.updateState(value, left, llState, o.tableSlot["llTable"])
	}
	Label(name + "_skip_update")

	Comment("Adjust offset")

	var offset reg.GPVirtual
	end := LabelRef(name + "_after_adjust")
	zero := LabelRef(name + "_error_match_len_ofs_mismatch")
	if o.useSeqs {
		offset = o.adjustOffset(name+"_adjust", moP, llP, R14, &offsets, end, zero)
	} else {
		offset = o.adjustOffsetInMemory(name+"_adjust", moP, llP, R14, end, zero)
	}
	Label(name + "_after_adjust")

	MOVQ(offset, moP) // Store offset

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

	// Reload ctx
	ctx := Dereference(Param("ctx"))
	litRemainP, err := ctx.Field("litRemain").Resolve()
	if err != nil {
		panic(err)
	}
	SUBQ(ll, litRemainP.Addr) // ctx.litRemain -= ll
	JS(LabelRef("error_not_enough_literals"))

	// ml needs no check: the tables only hold the lengths of match length
	// codes, so 3 <= ml <= 131074. readNCount and buildDtable see to that.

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
	}

	// update bitreader state before returning
	br.finish(name + "_finish")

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

	Comment("Fewer than minBits bits are left")
	br.fillTail(name+"_fill", value, left)

	Comment("Fill again before the literal length")
	{
		Label(name + "_refill")
		n := GP64()
		MOVQ(llState, n)
		SHRQ(U8(8), n)
		MOVBQZX(n.As8(), n)
		SUBQ(extra, br.pos)
		ADDQ(n, br.pos)
		lit, again := br.fill(name + "_fill_2")
		Label(name + "_fill_2_end")
		SUBQ(n, br.pos)
		br.updateLength(lit, again, llState, llP)
		MOVQ(lit, value)
		MOVQ(again, left)
		JMP(LabelRef(name + "_refilled"))
		br.fillTail(name+"_fill_2", lit, again)
	}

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

	Comment("Return with match offset too long error")
	{
		Label("error_match_off_too_big")
		if !o.useSeqs {
			ctx := Dereference(Param("ctx"))
			tmp := GP64()
			MOVQ(moP, tmp)
			Store(tmp, ctx.Field("mo"))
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
		// Note: the `litRemain` field is updated in-place (for both useSeqs values)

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
	if o.useSeqs {
		// decode() locates the failing sequence from ctx.iteration.
		tmp := GP64()
		MOVQ(o.iterSlot, tmp)
		ctx := Dereference(Param("ctx"))
		Store(tmp, ctx.Field("iteration"))
	}
	a, err := ReturnIndex(0).Resolve()
	if err != nil {
		panic(err)
	}
	MOVQ(U32(returnCode), a.Addr)
	RET()
}

// minBits is the number of bits that a fill gets if the stream still has that
// many: 64 less the up to 7 bits that are used of the first byte.
const minBits = 57

// maxStateBits is the most bits that the three state updates of a sequence
// read, maxTablelog (9) for each.
const maxStateBits = 27

// bitReader reads the stream of sequences from its last bit to its first.
type bitReader struct {
	bmi2  bool
	base  reg.GPVirtual // the start of the stream
	pos   reg.GPVirtual // how many bits are not read yet, less minBits
	first Mem           // the first 8 bytes of the stream, or all of a shorter one
}

// fill loads the 8 bytes that have the next minBits bits. It returns
// how many bits of value are not read yet, of which only the low 6 bits count:
// all shifts here use it modulo 64. If the stream has less than minBits bits, it
// continues in fillTail. Either ends at the label name_end.
func (b bitReader) fill(name string) (value, left reg.GPVirtual) {
	value, left = GP64(), GP64()
	TESTQ(b.pos, b.pos)
	JL(LabelRef(name + "_tail"))
	MOVQ(b.pos, left)
	SHRQ(U8(3), left)
	MOVQ(Mem{Base: b.base, Index: left, Scale: 1}, value)
	MOVQ(b.pos, left)
	ORQ(U8(minBits-1), left)
	INCQ(left)
	return value, left
}

// fillTail is the rest of fill for the last bits, which are in the first bytes.
func (b bitReader) fillTail(name string, value, left reg.GPVirtual) {
	Label(name + "_tail")
	MOVQ(b.first, value)
	MOVQ(b.pos, left)
	ADDQ(U8(minBits), left)
	TESTQ(left, left)
	JL(LabelRef("error_overread"))
	JMP(LabelRef(name + "_end"))
}

// finish stores the bitReader, with at most 7 bits used unless its cursor is 0.
func (b bitReader) finish(name string) {
	value, used, cursor := GP64(), GP64(), GP64()
	MOVQ(b.first, value)
	XORQ(cursor, cursor)
	MOVQ(b.pos, used)
	TESTQ(used, used)
	JL(LabelRef(name + "_tail"))
	MOVQ(b.pos, cursor)
	SHRQ(U8(3), cursor)
	MOVQ(Mem{Base: b.base, Index: cursor, Scale: 1}, value)
	ANDQ(U8(7), used)
	Label(name + "_tail")
	NEGQ(used)
	ADDQ(U8(64-minBits), used)
	br := Dereference(Param("br"))
	Store(value, br.Field("value"))
	Store(used.As8(), br.Field("bitsRead"))
	Store(cursor, br.Field("cursor"))
}

// readBits sets dst to the n bits of value from bit shift on. Only the low 6
// bits of shift count, and of n only the low 8, which are less than 64.
// dst must not be shift or n.
func (b bitReader) readBits(value, shift, n, dst reg.GPVirtual) {
	switch {
	case b.bmi2:
		SHRXQ(shift, value, dst)
		BZHIQ(n, dst, dst)
	case Target() == "arm64":
		mask := GP64()
		ARM64("LSR %0, %1, %2", []Op{shift, value}, []Op{dst})
		ARM64("MOVD $-1, %1; LSL %0, %1, %1", []Op{n}, []Op{mask})
		ARM64("BIC %1, %0, %0", []Op{dst, mask}, []Op{dst})
	default:
		// Shift the bits to the top, and down again by 64-n: by 1 and by
		// 63-n, which is less than 64 also if n is 0.
		MOVQ(value, dst)
		MOVQ(shift, reg.RCX)
		ADDQ(n, reg.RCX)
		NEGQ(reg.RCX)
		SHLQ(reg.CL, dst)
		SHRQ(U8(1), dst)
		MOVQ(n, reg.RCX)
		XORQ(U8(63), reg.RCX)
		SHRQ(reg.CL, dst)
	}
}

// updateLength reads the number that state stands for: its baseline, the high 4
// bytes, plus as many bits as its second byte says.
func (b bitReader) updateLength(value, left, state reg.GPVirtual, out Mem) {
	n := GP64()
	MOVQ(state, n)
	SHRQ(U8(8), n)
	SUBQ(n, left)
	v := GP64()
	b.readBits(value, left, n, v)
	res := GP64()
	MOVQ(state, res)
	SHRQ(U8(32), res)
	ADDQ(v, res)
	MOVQ(res, out)
}

// updateState moves on to the next state: the third and fourth byte, plus as
// many bits as the first byte says, is its index in the table. It moves left up
// behind the bits.
func (b bitReader) updateState(value, left, state reg.GPVirtual, table Mem) {
	v := GP64()
	b.readBits(value, left, state, v)
	ADDQ(state, left)
	SHRL(U8(16), state.As32())
	ADDQ(v, state)
	tablePtr := GP64()
	MOVQ(table, tablePtr)
	MOVQ(Mem{Base: tablePtr, Index: state, Scale: 8}, state)
}

// adjustOffset jumps to zero if the offset is 0, which is not valid. Only
// prevOffset[0] - 1 can be: the offsets of the codes are at least 1, and so is
// every offset that was accepted before.
func (o options) adjustOffset(name string, moP, llP Mem, offsetB reg.GPVirtual, offsets *[3]reg.GPVirtual, end, zero LabelRef) (offset reg.GPVirtual) {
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
		TESTQ(temp, temp)
		JZ(zero)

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

// adjustOffsetInMemory is an adjustOffset version that does not cache prevOffset values in registers.
// It fetches and stores values directly into the fields of `sequenceDecs` structure.
// It jumps to zero if the offset is 0, as adjustOffset does.
func (o options) adjustOffsetInMemory(name string, moP, llP Mem, offsetB reg.GPVirtual, end, zero LabelRef) (offset reg.GPVirtual) {
	s := Dereference(Param("s"))

	po0, _ := s.Field("prevOffset").Index(0).Resolve()
	po1, _ := s.Field("prevOffset").Index(1).Resolve()
	po2, _ := s.Field("prevOffset").Index(2).Resolve()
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

		tmp := XMM()
		MOVUPS(po0.Addr, tmp)  // tmp = (s.prevOffset[0], s.prevOffset[1])
		MOVQ(offset, po0.Addr) // s.prevOffset[0] = offset
		MOVUPS(tmp, po1.Addr)  // s.prevOffset[1], s.prevOffset[2] = s.prevOffset[0], s.prevOffset[1]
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
		//     return s.prevOffset[0]
		// }
		{
			Label(name + "_offset_maybezero")
			TESTQ(offset, offset)
			JNZ(LabelRef(name + "_offset_nonzero"))
			MOVQ(po0.Addr, offset)
			JMP(end)
		}
	}
	Label(name + "_offset_nonzero")
	{
		// Offset must be 1 -> 3
		assert(func(ok LabelRef) {
			// Test is above or equal (shouldn't be equal)
			CMPQ(offset, U32(0))
			JAE(ok)
		})
		assert(func(ok LabelRef) {
			// Check if Above 0.
			CMPQ(offset, U32(0))
			JA(ok)
		})
		assert(func(ok LabelRef) {
			// Check if Below or Equal to 3.
			CMPQ(offset, U32(3))
			JBE(ok)
		})
		// if offset == 3 {
		//     temp = s.prevOffset[0] - 1
		// } else {
		//     temp = s.prevOffset[offset]
		// }
		//
		// this if got transformed into:
		//
		// ofs   := offset
		// shift := 0
		// if offset == 3 {
		//     ofs   = 0
		//     shift = -1
		// }
		// temp := s.prevOffset[ofs] + shift
		// TODO: This should be easier...
		CX, DX, R15 := GP64(), GP64(), GP64()
		MOVQ(offset, CX)
		XORQ(DX, DX)
		MOVQ(I32(-1), R15)
		CMPQ(offset, U8(3))
		CMOVQEQ(DX, CX)
		CMOVQEQ(R15, DX)
		assert(func(ok LabelRef) {
			CMPQ(CX, U32(0))
			JAE(ok)
		})
		assert(func(ok LabelRef) {
			CMPQ(CX, U32(3))
			JB(ok)
		})
		if po0.Addr.Index != nil {
			// Use temporary (not currently needed)
			prevOffset := GP64()
			LEAQ(po0.Addr, prevOffset) // &prevOffset[0]
			ADDQ(Mem{Base: prevOffset, Index: CX, Scale: 8}, DX)
		} else {
			ADDQ(Mem{Base: po0.Addr.Base, Disp: po0.Addr.Disp, Index: CX, Scale: 8}, DX)
		}

		temp := DX
		TESTQ(temp, temp)
		JZ(zero)

		// if offset != 1 {
		//     s.prevOffset[2] = s.prevOffset[1]
		// }
		CMPQ(offset, U8(1))
		JZ(LabelRef(name + "_skip"))
		tmp := GP64()
		MOVQ(po1.Addr, tmp)
		MOVQ(tmp, po2.Addr) // s.prevOffset[2] = s.prevOffset[1]

		Label(name + "_skip")
		// s.prevOffset[1] = s.prevOffset[0]
		// s.prevOffset[0] = temp
		tmp = GP64()
		MOVQ(po0.Addr, tmp)
		MOVQ(tmp, po1.Addr)  // s.prevOffset[1] = s.prevOffset[0]
		MOVQ(temp, po0.Addr) // s.prevOffset[0] = temp
		MOVQ(temp, offset)   // return temp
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
