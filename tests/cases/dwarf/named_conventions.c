/* Functions and pointers declared to follow another convention than the platform's. */
#define OTHER __attribute__((ms_abi))
#define APART __attribute__((noinline))

struct pair { long a, b; };
struct table {
    long tag;
    int (OTHER *ordered)(int, int);
    struct pair (OTHER *turned)(struct pair);
};

APART OTHER int less(int a, int b) { return a - b; }
APART OTHER long stacked(long a, long b, long c, long d, long e, double f) {
    return a + b * c - d * e + (long)f;
}
APART OTHER struct pair swapped(struct pair p) {
    struct pair q = { p.b, p.a };
    return q;
}
APART OTHER int back(int x, int (*f)(int, int)) { return f(x + 1, 7) + 1; }

int direct(int x) { return less(x + 1, 7) + 1; }
long direct_stacked(long x) { return stacked(x, 1, x + 2, 3, 4, 5.5) + 1; }
long direct_pair(long x) {
    struct pair p = { x, 7 };
    return swapped(p).a * 3 + swapped(p).b;
}
int direct_back(int x, int (*f)(int, int)) { return back(x, f) + 1; }

int pointer(int x, int (OTHER *f)(int, int)) { return f(x + 1, 7) + 1; }
long pointer_stacked(long x, long (OTHER *f)(long, long, long, long, long, double)) {
    return f(x, 1, 2, 3, 4, 5.5) + 1;
}
int branch(int x, int (OTHER *f)(int, int)) {
    if (x > 9)
        return 3;
    return f(x + 1, 0) + 1;
}
int member(struct table *t, int x) { return t->ordered(x, 7) + 1; }
long member_pair(struct table *t, long x) {
    struct pair p = { x, 7 };
    return t->turned(p).a + 1;
}
int given(struct table *t) {
    t->ordered = less;
    t->turned = swapped;
    return member(t, 3);
}
