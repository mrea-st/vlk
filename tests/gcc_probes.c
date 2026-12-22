// Functions whose optimized code depends on the calling convention, built by
// GCC and printed. With CHECKS defined the file follows the printed functions,
// which have the prefix printed_, and compares each with its source here.

typedef long long i64;
typedef unsigned long long u64;

#ifdef __i386__
#define STDCALL __attribute__((stdcall))
#define FASTCALL __attribute__((fastcall))
#else
#define STDCALL
#define FASTCALL
#endif
#define LOCAL static __attribute__((noinline))

struct source_point { int x, y; };
struct source_calls { int (*narrow)(int, int); i64 (*wide)(int, i64); };

i64 STDCALL wide_stdcall(i64 a, int b, i64 c) { return a * b - c; }
i64 FASTCALL wide_fastcall(int a, int c, i64 b) { return (b << 3) + a * c; }
i64 FASTCALL wide_between(int a, i64 b, int c) { return (b << 3) - a * c; }
u64 wide_mixed(int a, u64 b, short c, u64 d) { return a ? b / 2 + c : d ^ b; }
i64 wide_negated(i64 a) { return -a; }
i64 wide_absolute(i64 a) { return a < 0 ? -a : a; }
i64 wide_shifts(i64 a, int n) { return (a >> (n & 63)) + (i64)((u64)a << (n & 31)); }

i64 through_wide(i64 (*f)(int, i64), int a, i64 b) { return f(a, b) + 1; }
int through_twice(int (*f)(int, int), int a, int b) { return f(b, a) - f(a, b); }
int through_stdcall(int STDCALL (*f)(int, int, int), int a, int b) { return f(a, b, a ^ b) * 3; }
int through_member(struct source_calls *p, int a, int b) { return p->narrow(b, a) - 1; }
i64 through_wide_member(struct source_calls *p, int a, i64 b) { return p->wide(a, b) - 1; }

LOCAL int local_one(int a) { return a * 7 + 1; }
LOCAL int local_five(int a, int b, int c, int d, int e) { return a * b - c * d + (e ^ a); }
LOCAL i64 local_wide(i64 a, int b) { return a * 3 + b; }
LOCAL int local_split(int a, i64 b, int c) { return a + (int)(b >> 32) * c + (int)b; }
LOCAL int local_stacked(int a, int b, i64 c, int d) { return a - b + (int)(c >> 32) * d; }
LOCAL int local_narrow(signed char a, unsigned short b, short c) { return a * 3 + b - c; }
LOCAL int local_unused(int a, int b, int c) { return a + c * 5; }
LOCAL int local_members(struct source_point *p, int k) { return p->x * k + p->y; }
LOCAL u64 local_product(u64 a, u64 b) { return a * b + (a >> 7); }
LOCAL int local_recursive(int n, int k) { return n <= 0 ? k : local_recursive(n - 1, k * 3 + n) ^ n; }
int calls_one(int a, int b) { return local_one(a) + local_one(b); }
int calls_five(int a, int b, int c) { return local_five(a, b, c, a - b, a ^ c) + local_five(c, a, b, 3, b); }
i64 calls_wide(i64 a, int b) { return local_wide(a, b) ^ local_wide(a + 1, b + 1); }
int calls_split(int a, i64 b, int c) { return local_split(a, b, c) + local_split(c, b + 1, a); }
int calls_stacked(int a, int b, i64 c, int d) { return local_stacked(a, b, c, d) - local_stacked(b, a, c + 9, d); }
int calls_narrow(int a, int b, int c) { return local_narrow(a, b, c) + local_narrow(b, c, a); }
int calls_unused(int a, int b) { return local_unused(a, b, b + 1) + local_unused(b, a, a - 1); }
int calls_members(int a, int b) { struct source_point v = {a, b}; return local_members(&v, b) + local_members(&v, a + 2); }
u64 calls_product(u64 a, u64 b) { return local_product(a, b) + local_product(b, a + 1); }
int calls_recursive(int a, int b) { return local_recursive(a & 7, b) + 1; }

int narrow_many(int a, int b, int c, int d, int e, int f, short y, unsigned char u, signed char s, _Bool t) {
    return a - b + c - d + e - f + y * 3 + u - s * 5 + t;
}
int narrow_written(int a, int b, int c, int d, int e, short y) { y += a; return y * b + e - c * d; }
int narrow_compared(int a, int b, int c, int d, unsigned short y, signed char z) { return y > a ? z + b : z * c - d; }
unsigned narrow_joined(int a, int b, int c, int d, unsigned char y, unsigned short z) { return (y << 8 | z) + a + b + c + d; }

i64 element(i64 *p, int i) { return p[i]; }
i64 element_sum(i64 *p, int i, int j) { return p[i] + p[j + 1]; }
void element_stored(i64 *p, int i, i64 v) { p[i] = v + p[i + 1]; }
i64 element_loop(i64 *p, int n) { i64 s = 0; for (int i = 0; i < n; i++) s += p[i]; return s; }

int remainder_int(int a) { return a % 10; }
i64 remainder_wide(i64 a) { return a % 3; }
i64 difference(i64 a, i64 b) { return a - b; }
i64 difference_scaled(i64 a, int b) { return a - b * 5; }
int multiples(int a) { return a * 3 + (a << 3) - a; }

#ifdef CHECKS
static i64 wide_callback(int a, i64 b) { return b * 5 - a; }
static int callback(int a, int b) { return a * 9 - b; }
static int callback_of_three(int a, int b, int c) { return a * 9 - b * 2 + c; }

static unsigned state = 1;
static unsigned next(void) { state = state * 1103515245u + 12345u; return state >> 16; }
static i64 value(void) {
    static const i64 values[] = {
        0, 1, -1, 2, 7, -9, 127, 128, 255, -128, 32767, 32768, 65535, 2147483647, -2147483648LL,
        4294967295LL, 4294967296LL, -4294967297LL, 0x123456789abcdefLL, INT64_MIN, INT64_MAX,
    };
    unsigned at = next() % 28;
    if (at < sizeof values / sizeof *values) return values[at];
    u64 bits = 0;
    for (int i = 0; i < 5; i++) bits = bits << 15 ^ (next() & 0x7fff);
    return (i64)bits;
}

static i64 cells[2][16];
// What `struct source_calls` is on this host and on the target, whose
// pointers are an ADDRESS wide.
static struct source_calls members = {callback, wide_callback};
static ADDRESS target_members[2];
#define EACH(name, body) \
    do { \
        int wrong = 0; \
        for (int round = 0; round < 4000 && !wrong; round++) { \
            i64 a = value(), b = value(), c = value(), d = value(); \
            int i = next() % 6, j = next() % 6; \
            for (int k = 0; k < 16; k++) cells[0][k] = cells[1][k] = value(); \
            i64 got = 0, want = 0; \
            body; \
            wrong = got != want || memcmp(cells[0], cells[1], sizeof cells[0]) != 0; \
            if (wrong) \
                printf("wrong %s %llx not %llx for %llx %llx %llx %llx %d %d\n", #name, got, want, a, b, c, d, i, j); \
        } \
        if (!wrong) printf("right %s\n", #name); \
        fflush(stdout); \
    } while (0);
#define SAME(name, ...) EACH(name, got = (i64)printed_##name(__VA_ARGS__); want = (i64)name(__VA_ARGS__))
#define SAME_CELLS(name, ...) \
    EACH(name, got = (i64)printed_##name((void *)cells[1], __VA_ARGS__); want = (i64)name(cells[0], __VA_ARGS__))
#define SAME_MEMBERS(name, ...) \
    EACH(name, got = (i64)printed_##name((void *)target_members, __VA_ARGS__); want = (i64)name(&members, __VA_ARGS__))
#define SAME_STORED(name, ...) EACH(name, printed_##name((void *)cells[1], __VA_ARGS__); name(cells[0], __VA_ARGS__))

static void compare(void) {
    target_members[0] = (ADDRESS)(uintptr_t)callback;
    target_members[1] = (ADDRESS)(uintptr_t)wide_callback;
#include "calls.h"
}

#ifdef __linux__
#include <ucontext.h>
// The stack of the checks is static, so that its addresses fit in 32 bits.
static char stack[1 << 20];
static ucontext_t outside, inside;
int main(void) {
    getcontext(&inside);
    inside.uc_stack.ss_sp = stack;
    inside.uc_stack.ss_size = sizeof stack;
    inside.uc_link = &outside;
    makecontext(&inside, compare, 0);
    swapcontext(&outside, &inside);
    return 0;
}
#else
int main(void) { compare(); return 0; }
#endif
#endif
