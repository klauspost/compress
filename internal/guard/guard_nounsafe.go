//go:build nounsafe

package guard

// pastEnd returns an empty slice. Without unsafe it keeps b's address, so it does not point at the guard page.
func pastEnd(b []byte) []byte {
	return b[len(b):]
}
