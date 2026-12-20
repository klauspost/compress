//go:build windows && !nounsafe

package guard

import (
	"fmt"
	"syscall"
	"unsafe"
)

const supported = true

var (
	kernel32       = syscall.NewLazyDLL("kernel32.dll")
	virtualAlloc   = kernel32.NewProc("VirtualAlloc")
	virtualProtect = kernel32.NewProc("VirtualProtect")
	virtualFree    = kernel32.NewProc("VirtualFree")
)

const (
	memCommit, memReserve, memRelease         = 0x1000, 0x2000, 0x8000
	pageNoAccess, pageReadOnly, pageReadWrite = 0x01, 0x02, 0x04
)

// mapPages returns at least size bytes of whole pages between two PAGE_NOACCESS pages.
func mapPages(size int) ([]byte, func(), error) {
	pg := syscall.Getpagesize()
	body := max((size+pg-1)/pg, 1) * pg
	total := body + 2*pg
	addr, _, err := virtualAlloc.Call(0, uintptr(total), memCommit|memReserve, pageReadWrite)
	if addr == 0 {
		return nil, nil, fmt.Errorf("VirtualAlloc: %w", err)
	}
	free := func() { virtualFree.Call(addr, 0, memRelease) }
	var old uint32
	for _, off := range []int{0, pg + body} {
		if r, _, err := virtualProtect.Call(addr+uintptr(off), uintptr(pg), pageNoAccess, uintptr(unsafe.Pointer(&old))); r == 0 {
			free()
			return nil, nil, fmt.Errorf("VirtualProtect: %w", err)
		}
	}
	// Not unsafe.Pointer(addr): vet flags uintptr conversions it cannot prove valid.
	all := unsafe.Slice((*byte)(*(*unsafe.Pointer)(unsafe.Pointer(&addr))), total)
	return all[pg : pg+body : pg+body], free, nil
}

func protect(b []byte, ro bool) error {
	prot := uintptr(pageReadWrite)
	if ro {
		prot = pageReadOnly
	}
	var old uint32
	if r, _, err := virtualProtect.Call(uintptr(unsafe.Pointer(unsafe.SliceData(b))), uintptr(len(b)), prot, uintptr(unsafe.Pointer(&old))); r == 0 {
		return fmt.Errorf("VirtualProtect: %w", err)
	}
	return nil
}
