#include "fixtures.c"

extern void external_event(void);
__attribute__((noinline)) void unknown_decoder(u8 *p, u32 n, u32 key) {
    xor_key(p,n,key);
    external_event();
}
u32 case_unknown_call(void) {
    unknown_decoder(xor_data, sizeof(xor_data), 93);
    return 0;
}

u32 case_after_unknown_call(void) {
    external_event();
    xor_key(xor_data, sizeof(xor_data), 93);
    return xor_data[0];
}

__attribute__((noinline)) void waits(void) { for (;;) external_event(); }
__attribute__((noinline)) void stays(void) { waits(); }
u32 case_gives_up(u32 failed) {
    if (failed) stays(), add_key(add_data, sizeof(add_data), 7);
    xor_key(xor_data, sizeof(xor_data), 93);
    return xor_data[0];
}

extern void *malloc(unsigned long size);
__attribute__((noinline)) u8 *decoded_copy(const u8 *from, u32 n) {
    u8 *to = malloc(n);
    for (u32 i = 0; i < n; ++i) to[i] = from[i] ^ 93;
    return to;
}
u32 case_returned(void) { return decoded_copy(xor_data, sizeof(xor_data))[0]; }
u32 case_heap(void) {
    u8 *p = malloc(sizeof(xor_data));
    if (!p) return 0;
    for (u32 i = 0; i < sizeof(xor_data); ++i) p[i] = xor_data[i];
    xor_key(p, sizeof(xor_data), 93);
    return p[0];
}
