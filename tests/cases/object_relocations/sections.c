/* References of an object to the second function and the second datum of a section, which
   compilers give as the section and an offset. */
#define OTHER __attribute__((noinline, section(".text.other")))

static volatile int first, second;

OTHER static int once(int x) { return x + 1; }
OTHER static int twice(int x) {
    second += x;
    return x * 2;
}

static int (*volatile handlers[2])(int) = {once, twice};

int begins(int x) {
    first = x;
    return once(x) + 7;
}
int calls(int x) { return twice(x) + 1; }
int leaves(int x) { return twice(x + 3); }
int maybe(int x) {
    if (x > 9)
        return twice(x);
    return 5;
}
int (*address(void))(int) { return twice; }
int through(int x) { return handlers[1](x); }
void stores(int x) { second = x; }
