/* What an object leaves to its relocations: calls and addresses of its own and of others. */
#ifdef __APPLE__
#define COLD __attribute__((noinline, section("__TEXT,__cold,regular,pure_instructions")))
#else
#define COLD __attribute__((noinline, section(".text.cold")))
#endif

extern int outside(int);
extern int counter;
int table[4] = {1, 2, 3, 4};
static int hidden;
int (*const chosen)(int) = outside;
int *const third = &table[2];

__attribute__((noinline)) static int once(int x) { return x + 1; }
__attribute__((noinline)) static int twice(int x) {
    hidden += x;
    return x * 2;
}
int calls(int x) { return outside(x) + twice(x + 1); }
int reads(int i) { return counter + table[i] + hidden; }
int leaves(int x) { return outside(x + 3); }
int near(int x) { return once(x) + twice(x); }
COLD int far(int x) { return twice(x) + once(x + 2); }
