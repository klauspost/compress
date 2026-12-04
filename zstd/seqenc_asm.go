// Copyright 2026+ Klaus Post. All rights reserved.
// License information can be found in the LICENSE file.

//go:build (amd64 || arm64) && !noasm && gc

package zstd

const seqEncAsmEnabled = true

type seqEncCtx struct {
	seqs    *seq
	count   int
	out     []byte
	outPos  int
	bitCont uint64
	nBits   uint64
	ofTT    *symbolTransform
	mlTT    *symbolTransform
	llTT    *symbolTransform
	ofTab   *uint16
	mlTab   *uint16
	llTab   *uint16
	ofState uint16
	mlState uint16
	llState uint16
}

func encodeSeqsChunk(
	seqs []seq,
	seqIdx, stop int,
	buf []byte,
	w bitState,
	ofTT, mlTT, llTT []symbolTransform,
	ofTab, mlTab, llTab []uint16,
	ofState, mlState, llState uint16,
) (bitState, uint16, uint16, uint16, bool) {
	if debugSequences || seqIdx <= stop || seqIdx >= len(seqs) || stop < -1 {
		return w, ofState, mlState, llState, false
	}
	count := seqIdx - stop
	if w.pos < 0 || w.pos > len(buf) || len(buf)-w.pos < count*seqMaxBytes+16 || w.nb > 37 {
		return w, ofState, mlState, llState, false
	}
	if len(ofTT) < 256 || len(mlTT) < 256 || len(llTT) < 256 {
		return w, ofState, mlState, llState, false
	}
	if len(ofTab) == 0 || len(mlTab) == 0 || len(llTab) == 0 {
		return w, ofState, mlState, llState, false
	}
	ctx := seqEncCtx{
		seqs:    &seqs[seqIdx],
		count:   count,
		out:     buf,
		outPos:  w.pos,
		bitCont: w.c,
		nBits:   uint64(w.nb),
		ofTT:    &ofTT[0],
		mlTT:    &mlTT[0],
		llTT:    &llTT[0],
		ofTab:   &ofTab[0],
		mlTab:   &mlTab[0],
		llTab:   &llTab[0],
		ofState: ofState,
		mlState: mlState,
		llState: llState,
	}
	encodeSeqsAsm(&ctx)
	w.pos = ctx.outPos
	w.c = ctx.bitCont
	w.nb = uint(ctx.nBits)
	return w, ctx.ofState, ctx.mlState, ctx.llState, true
}
