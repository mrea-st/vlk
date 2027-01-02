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

struct counted { const u8 *start; unsigned long capacity, size; };
extern void show(const struct counted *);
extern void *realloc(void *, unsigned long);
extern int puts(const char *);
enum { XOR_TEXT = sizeof(xor_data) - 1 };
u32 case_counted(void) {
    u8 *p = malloc(32);
    if (!p) return 0;
    for (u32 i = 0; i < XOR_TEXT; ++i) p[i] = xor_data[i] ^ 93;
    struct counted text = { p, 32, XOR_TEXT };
    show(&text);
    return 0;
}
u32 case_moved(void) {
    u8 *p = malloc(XOR_TEXT);
    if (!p) return 0;
    for (u32 i = 0; i < XOR_TEXT; ++i) p[i] = xor_data[i] ^ 93;
    p = realloc(p, 64);
    if (!p) return 0;
    struct counted text = { p, 64, XOR_TEXT };
    show(&text);
    return 0;
}
char built[16];
__attribute__((noinline)) void build(char *to) {
    volatile char text[16];
    text[0] = 'x'; text[1] = 'o'; text[2] = 'r'; text[3] = ' ';
    text[4] = 's'; text[5] = 'a'; text[6] = 'm'; text[7] = 'p';
    text[8] = 'l'; text[9] = 'e'; text[10] = ' '; text[11] = 't';
    text[12] = 'e'; text[13] = 'x'; text[14] = 't'; text[15] = 0;
    memcpy(to, (const char *)text, sizeof(text));
}
u32 case_built_by_callee(void) {
    build(built);
    puts(built);
    return 0;
}
// A buffer of plain bytes with its size is no hidden text.
u32 plain_counted(void) {
    u8 *p = malloc(32);
    if (!p) return 0;
    memcpy(p, "plain text here", 15);
    struct counted text = { p, 32, 15 };
    show(&text);
    return 0;
}
