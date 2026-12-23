/* Integer functions decompiled and run against themselves; driver.c makes their arguments. */
#include <stddef.h>
#include <stdint.h>

size_t strlen(const char *);
void *memcpy(void *, const void *, size_t);

int gcd(int a, int b) {
    while (b != 0) {
        int t = a % b;
        a = b;
        b = t;
    }
    return a < 0 ? -a : a;
}

long fib(int n) {
    long a = 0, b = 1;
    for (int i = 0; i < n; i++) {
        long t = a + b;
        a = b;
        b = t;
    }
    return a;
}

int popcount32(unsigned x) {
    int c = 0;
    while (x) {
        x &= x - 1;
        c++;
    }
    return c;
}

unsigned rotl32(unsigned x, int r) {
    r &= 31;
    return (x << r) | (x >> ((32 - r) & 31));
}

int clamp(int v, int lo, int hi) {
    if (v < lo) return lo;
    if (v > hi) return hi;
    return v;
}

int sign_of(long v) {
    if (v > 0) return 1;
    if (v < 0) return -1;
    return 0;
}

int sum_array(const int *a, int n) {
    int s = 0;
    for (int i = 0; i < n; i++) s += a[i];
    return s;
}

int max_array(const int *a, int n) {
    if (n <= 0) return 0;
    int m = a[0];
    for (int i = 1; i < n; i++)
        if (a[i] > m) m = a[i];
    return m;
}

int count_if_even(const int *a, int n) {
    int c = 0;
    for (int i = 0; i < n; i++)
        if ((a[i] & 1) == 0) c++;
    return c;
}

int index_of(const int *a, int n, int key) {
    for (int i = 0; i < n; i++)
        if (a[i] == key) return i;
    return -1;
}

int binary_search(const int *a, int n, int key) {
    int lo = 0, hi = n - 1;
    while (lo <= hi) {
        int mid = lo + (hi - lo) / 2;
        if (a[mid] == key) return mid;
        if (a[mid] < key) lo = mid + 1;
        else hi = mid - 1;
    }
    return -1;
}

void reverse_array(int *a, int n) {
    for (int i = 0, j = n - 1; i < j; i++, j--) {
        int t = a[i];
        a[i] = a[j];
        a[j] = t;
    }
}

void insertion_sort(int *a, int n) {
    for (int i = 1; i < n; i++) {
        int v = a[i];
        int j = i - 1;
        while (j >= 0 && a[j] > v) {
            a[j + 1] = a[j];
            j--;
        }
        a[j + 1] = v;
    }
}

void prefix_sum(long *out, const int *a, int n) {
    long s = 0;
    for (int i = 0; i < n; i++) {
        s += a[i];
        out[i] = s;
    }
}

size_t my_strlen(const char *s) {
    const char *p = s;
    while (*p) p++;
    return (size_t)(p - s);
}

int my_strcmp(const char *a, const char *b) {
    while (*a && *a == *b) {
        a++;
        b++;
    }
    return (unsigned char)*a - (unsigned char)*b;
}

void to_upper(char *s) {
    for (; *s; s++)
        if (*s >= 'a' && *s <= 'z') *s -= 32;
}

int count_char(const char *s, char c) {
    int n = 0;
    for (; *s; s++)
        if (*s == c) n++;
    return n;
}

int parse_int(const char *s) {
    int sign = 1, v = 0;
    while (*s == ' ') s++;
    if (*s == '-') {
        sign = -1;
        s++;
    } else if (*s == '+') {
        s++;
    }
    while (*s >= '0' && *s <= '9') {
        v = v * 10 + (*s - '0');
        s++;
    }
    return sign * v;
}

unsigned hash_fnv1a(const unsigned char *p, size_t n) {
    unsigned h = 2166136261u;
    for (size_t i = 0; i < n; i++) {
        h ^= p[i];
        h *= 16777619u;
    }
    return h;
}

unsigned crc32_bitwise(const unsigned char *p, size_t n) {
    unsigned crc = 0xffffffffu;
    for (size_t i = 0; i < n; i++) {
        crc ^= p[i];
        for (int k = 0; k < 8; k++)
            crc = (crc >> 1) ^ (0xedb88320u & -(crc & 1));
    }
    return ~crc;
}

void xor_buffer(unsigned char *p, size_t n, unsigned char key) {
    for (size_t i = 0; i < n; i++) p[i] ^= (unsigned char)(key + i);
}

int classify(int c) {
    switch (c) {
    case 0: return 10;
    case 1: return 20;
    case 2: return 35;
    case 3: return 47;
    case 4: return 51;
    case 5: return 68;
    case 6: return 70;
    case 7: return 89;
    default: return -1;
    }
}

int day_kind(int d) {
    switch (d) {
    case 0:
    case 6:
        return 2;
    case 1:
    case 2:
    case 3:
    case 4:
    case 5:
        return 1;
    default:
        return 0;
    }
}

struct point {
    int x;
    int y;
};

long manhattan(const struct point *a, const struct point *b) {
    long dx = (long)a->x - b->x;
    long dy = (long)a->y - b->y;
    if (dx < 0) dx = -dx;
    if (dy < 0) dy = -dy;
    return dx + dy;
}

struct rec {
    int id;
    short kind;
    unsigned char flags;
    long value;
};

long sum_records(const struct rec *r, int n, int kind) {
    long s = 0;
    for (int i = 0; i < n; i++)
        if (r[i].kind == kind && (r[i].flags & 1)) s += r[i].value;
    return s;
}

void init_record(struct rec *r, int id, int kind) {
    r->id = id;
    r->kind = (short)kind;
    r->flags = (unsigned char)(kind > 3 ? 1 : 0);
    r->value = (long)id * kind;
}

struct node {
    int value;
    struct node *next;
};

int list_sum(const struct node *n) {
    int s = 0;
    for (; n; n = n->next) s += n->value;
    return s;
}

int list_length(const struct node *n) {
    int c = 0;
    while (n) {
        c++;
        n = n->next;
    }
    return c;
}

long power_mod(long base, long exp, long mod) {
    if (mod <= 0) return 0;
    long r = 1 % mod;
    base %= mod;
    if (base < 0) base += mod;
    while (exp > 0) {
        if (exp & 1) r = (r * base) % mod;
        base = (base * base) % mod;
        exp >>= 1;
    }
    return r;
}

int is_prime(int n) {
    if (n < 2) return 0;
    if (n % 2 == 0) return n == 2;
    for (int d = 3; d <= n / d; d += 2)
        if (n % d == 0) return 0;
    return 1;
}

int collatz_steps(unsigned n) {
    int s = 0;
    while (n > 1 && s < 1000) {
        n = (n & 1) ? 3 * n + 1 : n / 2;
        s++;
    }
    return s;
}

int ackermann_small(int m, int n) {
    if (m <= 0) return n + 1;
    if (n <= 0) return ackermann_small(m - 1, 1);
    return ackermann_small(m - 1, ackermann_small(m, n - 1));
}

int digits_sum(long v) {
    if (v < 0) v = -v;
    int s = 0;
    do {
        s += (int)(v % 10);
        v /= 10;
    } while (v);
    return s;
}

unsigned char saturate_u8(int v) {
    return v < 0 ? 0 : v > 255 ? 255 : (unsigned char)v;
}

#ifdef __SIZEOF_INT128__
long mul_hi_signed(long a, long b) {
    return (long)(((__int128)a * b) >> 64);
}
#endif

unsigned bswap32_manual(unsigned x) {
    return (x >> 24) | ((x >> 8) & 0xff00u) | ((x << 8) & 0xff0000u) | (x << 24);
}

int matrix_trace(const int *m, int n) {
    int t = 0;
    for (int i = 0; i < n; i++) t += m[i * n + i];
    return t;
}

void matmul2(int *c, const int *a, const int *b) {
    for (int i = 0; i < 2; i++)
        for (int j = 0; j < 2; j++) {
            int s = 0;
            for (int k = 0; k < 2; k++) s += a[i * 2 + k] * b[k * 2 + j];
            c[i * 2 + j] = s;
        }
}

int copy_until(char *dst, const char *src, char stop, int cap) {
    int i = 0;
    while (i < cap - 1 && src[i] && src[i] != stop) {
        dst[i] = src[i];
        i++;
    }
    if (cap > 0) dst[i] = 0;
    return i;
}

int uses_libc(char *dst, const char *src, int n) {
    size_t len = strlen(src);
    if ((int)len >= n) len = (size_t)n - 1;
    memcpy(dst, src, len);
    dst[len] = 0;
    return (int)len;
}

int checked_add(int a, int b, int *out) {
    long r = (long)a + b;
    if (r > 2147483647L || r < -2147483647L - 1) return 0;
    *out = (int)r;
    return 1;
}
