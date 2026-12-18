//go:build linux || darwin

package guard

import "syscall"

const supported = true

// mapPages returns at least size bytes of whole pages between two PROT_NONE pages.
func mapPages(size int) ([]byte, func(), error) {
	pg := syscall.Getpagesize()
	body := max((size+pg-1)/pg, 1) * pg
	all, err := syscall.Mmap(-1, 0, body+2*pg, syscall.PROT_READ|syscall.PROT_WRITE, syscall.MAP_ANON|syscall.MAP_PRIVATE)
	if err != nil {
		return nil, nil, err
	}
	free := func() { syscall.Munmap(all) }
	for _, g := range [][]byte{all[:pg], all[pg+body:]} {
		if err := syscall.Mprotect(g, syscall.PROT_NONE); err != nil {
			free()
			return nil, nil, err
		}
	}
	return all[pg : pg+body : pg+body], free, nil
}

func protect(b []byte, ro bool) error {
	prot := syscall.PROT_READ
	if !ro {
		prot |= syscall.PROT_WRITE
	}
	return syscall.Mprotect(b, prot)
}
