typedef long long intmax_t;
typedef __SIZE_TYPE__ size_t;

extern int printf(const char *, ...);

int long_long_then_int(long long wide, int after) {
    return printf("%lld then %d\n", wide, after);
}

int intmax_then_ints(intmax_t wide, int after, int last) {
    return printf("%jd then %d %d\n", wide, after, last);
}

int int_then_long_long(int first, long long wide, int after) {
    return printf("%d %lld %d\n", first, wide, after);
}

int long_and_size(long value, size_t size, int after) {
    return printf("%ld %zu %d\n", value, size, after);
}

int wide_values_then_int(long long a, intmax_t b, long long c, long long d, int last) {
    return printf("%lld %jd %lld %lld %d\n", a, b, c, d, last);
}
