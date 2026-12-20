// Copyright 2026+ Klaus Post. All rights reserved.
// License information can be found in the LICENSE file.

//go:build (amd64 || arm64) && !noasm && gc

package flate

const (
	decodeFastAsmEnabled = true
	fastInputSlack       = 24
)

// decodeFastCtx passes state to decodeFastAsm. Pointer-bearing fields are
// grouped first to keep the GC pointer bitmap small (48 of 112 bytes).
type decodeFastCtx struct {
	litTab  *[litTableSize]uint32
	distTab *[distTableSize]uint32
	pbuf    []byte
	hist    []byte
	pos     int
	wrPos   int
	limit   int
	fb      uint64
	fnb     uint64
	status  fastStatus
}

// decodeFast runs the assembly 64-bit register-buffered Huffman decode loop.
// Caller guarantees 0 <= fnb <= 7 with upper bits of fb zeroed,
// 0 <= wrPos < limit <= len(hist)-dictPad, and pos+fastInputSlack <= len(pbuf).
// On return, whole unread bytes are rewound back into pos so 0 <= fnb <= 7
// and upper bits of fb are zeroed.
func decodeFast(
	pbuf []byte, pos int, fb uint64, fnb uint,
	hist []byte, wrPos, limit int,
	litTab *[litTableSize]uint32, distTab *[distTableSize]uint32,
) (int, uint64, uint, int, fastStatus) {
	_ = litTab[0]
	_ = distTab[0]
	if limit < 0 || limit > len(hist)-dictPad || wrPos < 0 {
		panic("flate: invalid dictionary bounds")
	}
	if pos < 0 || fnb > 7 {
		panic("flate: invalid bit buffer state")
	}
	if wrPos >= limit {
		return pos, fb, fnb, wrPos, fastFlush
	}
	if len(pbuf)-pos < fastInputSlack {
		return pos, fb, fnb, wrPos, fastMoreInput
	}
	var ctx decodeFastCtx
	ctx.litTab = litTab
	ctx.distTab = distTab
	ctx.pbuf = pbuf
	ctx.hist = hist
	ctx.pos = pos
	ctx.wrPos = wrPos
	ctx.limit = limit
	ctx.fb = fb
	ctx.fnb = uint64(fnb)
	decodeFastAsm(&ctx)
	return ctx.pos, ctx.fb, uint(ctx.fnb), ctx.wrPos, ctx.status
}
