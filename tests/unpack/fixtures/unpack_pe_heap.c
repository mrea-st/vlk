// The start of unpack_pe_stub.c, in a program that also keeps data on the
// heap.
#define entry restore
#include "unpack_pe_stub.c"
#undef entry

__declspec(dllimport) void *__stdcall GetProcessHeap(void);
__declspec(dllimport) void *__stdcall HeapAlloc(void *heap, uint32_t flags, uintptr_t size);

int entry(void) {
    unsigned char *scratch = HeapAlloc(GetProcessHeap(), 0, 16);
    scratch[3] = 1;
    return restore();
}
