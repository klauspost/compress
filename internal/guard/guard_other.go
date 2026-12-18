//go:build !linux && !darwin && (!windows || nounsafe)

package guard

const supported = false

func mapPages(size int) ([]byte, func(), error) {
	return make([]byte, size), func() {}, nil
}

func protect([]byte, bool) error { return nil }
