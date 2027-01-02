/* Packed for machines that upx.c does not cover, and as a Windows library. */
static const char text[] = "The quick brown fox jumps over the lazy dog while the cat sleeps. ";
const unsigned table[1536] = {1, 2, 3, 4, 5, 6, 7, 8, 9};
int data[600] = {5, 4, 3, 2, 1};
int zero[4000];

__attribute__((noinline)) int mix(int a, int b) {
    for (int i = 0; i < b; i++) a = a * 31 + text[i % 60] + table[i & 511];
    return a;
}

#define DEFINE(number) \
    __attribute__((noinline)) int g##number(int a, int b) { \
        int sum = number; \
        for (int i = 0; i < a; i++) { \
            sum += mix(i, b + number); \
            zero[(sum >> 3) & 1023] ^= sum; \
        } \
        return sum + data[number]; \
    }

DEFINE(1)  DEFINE(2)  DEFINE(3)  DEFINE(4)  DEFINE(5)  DEFINE(6)  DEFINE(7)
DEFINE(8)  DEFINE(9)  DEFINE(10) DEFINE(11) DEFINE(12) DEFINE(13) DEFINE(14)
DEFINE(15) DEFINE(16) DEFINE(17) DEFINE(18) DEFINE(19) DEFINE(20) DEFINE(21)

int all(int a) {
    return g1(a, 2) + g2(a, 3) + g3(a, 4) + g4(a, 5) + g5(a, 6) + g6(a, 7) + g7(a, 8)
        + g8(a, 9) + g9(a, 1) + g10(a, 2) + g11(a, 3) + g12(a, 4) + g13(a, 5) + g14(a, 6)
        + g15(a, 7) + g16(a, 8) + g17(a, 1) + g18(a, 1) + g19(a, 2) + g20(a, 3) + g21(a, 4);
}

#ifdef __powerpc__
/* Words that look like branches, and enough branches for the filter to be used. */
__asm__(".text\n.globl branches\nbranches:\n"
        ".long 0x48000102, 0x48000103, 0x48000100, 0x48000101, 0x4bfffff2, 0x4bfffff3\n"
        ".rept 40\nbl branches\nb branches\n.endr\n");
#endif

#ifdef _WIN32
#ifdef _WIN64
#define SYMBOL(name) name
#else
#define SYMBOL(name) _##name
#endif
__declspec(dllimport) unsigned alpha(unsigned);
__declspec(dllimport) unsigned beta(unsigned);

static int slot;
static void *callbacks[2];
const struct {
    const void *start, *end;
    int *index;
    void **callbacks;
    unsigned zero_fill, alignment;
} _tls_used = {text, text + 16, &slot, callbacks, 0, 0};
const unsigned _load_config_used[18] = {sizeof(unsigned[18])};

int __stdcall entry(void *module, unsigned reason, void *reserved) {
    data[0] = all(data[1]) + alpha(data[2]) + beta(data[3]);
    return 1;
}
#else
void start(void) {
    data[0] = all(data[1]);
    for (;;) {}
}
#endif
