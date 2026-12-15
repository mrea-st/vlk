// Go calling C through cgo: the C functions keep the C ABI and their
// debug information, the Go functions keep Go's register ABI.
package main

// #include "clib.h"
import "C"

import "unsafe"

//go:noinline
func scale(count int32, base int64, factor float64) int64 {
	return int64(C.c_scale(C.int32_t(count), C.int64_t(base), C.double(factor)))
}

//go:noinline
func checksum(data []byte) uint32 {
	return uint32(C.c_checksum((*C.uchar)(unsafe.Pointer(&data[0])), C.size_t(len(data))))
}

//go:noinline
func greeting(formal bool) string {
	flag := C.int(0)
	if formal {
		flag = 1
	}
	return C.GoString(C.c_greeting(flag))
}

//go:noinline
func add(a, b int) int { return a + b }

func main() {
	println(scale(3, 4, 1.5), checksum([]byte("cgo")), greeting(true), add(1, 2))
}
