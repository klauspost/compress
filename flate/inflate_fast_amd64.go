// Copyright 2026+ Klaus Post. All rights reserved.
// License information can be found in the LICENSE file.

//go:build amd64 && !noasm && gc

package flate

import "github.com/klauspost/compress/internal/cpuinfo"

//go:noescape
func decodeFast_amd64(ctx *decodeFastCtx)

//go:noescape
func decodeFast_bmi2(ctx *decodeFastCtx)

func decodeFastAsm(ctx *decodeFastCtx) {
	if cpuinfo.HasBMI2() {
		decodeFast_bmi2(ctx)
		return
	}
	decodeFast_amd64(ctx)
}
