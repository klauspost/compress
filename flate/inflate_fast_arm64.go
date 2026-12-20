// Copyright 2026+ Klaus Post. All rights reserved.
// License information can be found in the LICENSE file.

//go:build arm64 && !noasm && gc

package flate

//go:noescape
func decodeFast_arm64(ctx *decodeFastCtx)

func decodeFastAsm(ctx *decodeFastCtx) {
	decodeFast_arm64(ctx)
}
