struct pair { int a; short b; };
struct rgb { unsigned char r, g, b; };
struct half { short lo, hi; };
struct quad { int v[4]; };
struct wide { long long x; int y; };
struct big { int v[6]; };
struct v2 { float x, y; };
struct v4 { float x, y, z, w; };
struct d3 { double a, b, c; };
union bits { float f; unsigned u; };
struct head { unsigned short length; unsigned char key; } __attribute__((packed));
struct late { unsigned char low; unsigned int high; } __attribute__((packed));
union when { long long full; struct late late; };

int pair_sum(struct pair p, int k) { return p.a * 3 + p.b - k; }
struct rgb brighten(struct rgb c, int by) {
    struct rgb out = { (unsigned char)(c.r + by), (unsigned char)(c.g ^ by), (unsigned char)(c.b - by) };
    return out;
}
struct half swap(struct half h) {
    struct half out = { h.hi, (short)(h.lo + 1) };
    return out;
}
int split_sum(int a, int b, struct quad q) { return a - b + q.v[0] * q.v[1] - q.v[2] + q.v[3] * 5; }
long long wide_split(int a, struct wide w) { return w.x * a + w.y; }
struct big make(int x) {
    struct big out = { { x, x * 2 - 1, x * 3 - 2, x * 4 - 3, x * 5 - 4, x * 6 - 5 } };
    return out;
}
float dot(struct v2 p, struct v2 q) { return p.x * q.x + p.y * q.y; }
struct v2 scale(struct v2 p, float k) {
    struct v2 out = { p.x * k, p.y - k };
    return out;
}
struct v4 lerp(struct v4 a, struct v4 b, float t) {
    struct v4 out = { a.x + (b.x - a.x) * t, a.y + (b.y - a.y) * t, a.z + (b.z - a.z) * t,
                      a.w + (b.w - a.w) * t };
    return out;
}
double sum3(struct d3 d) { return d.a - d.b * 2.0 + d.c; }
struct d3 cross(struct d3 u, struct d3 v) {
    struct d3 out = { u.b * v.c - u.c * v.b, u.c * v.a - u.a * v.c, u.a * v.b - u.b * v.a };
    return out;
}
double spill(struct d3 a, struct d3 b, struct d3 c, float f) {
    return a.a + b.b * c.c - a.c + b.a * f + c.a;
}
float backfill(float a, double b, struct v2 c, float d) { return a * c.x - (float)b + c.y * d; }
unsigned int as_bits(union bits b, int shift) { return b.u >> shift; }
union bits flip(union bits b) {
    union bits out;
    out.u = b.u ^ 0x80000000u;
    return out;
}
double call_all(int x, float y) {
    struct pair p = { x, (short)(x * 7) };
    struct rgb c = { (unsigned char)x, (unsigned char)(x + 1), (unsigned char)(x + 2) };
    struct half h = { (short)x, (short)-x };
    struct quad q = { { x, x + 1, x - 2, x * 3 } };
    struct wide w = { (long long)x << 33, x - 9 };
    struct v2 v = { y, y * 2.0f };
    struct v4 a = { y, 1.0f, -y, 2.5f }, b = { 4.0f, y, y + 1.0f, -3.0f };
    struct d3 d = { y, x, 0.5 }, e = { 1.0, -2.0, y };
    union bits u = { y };
    struct rgb bright = brighten(c, x);
    struct half swapped = swap(h);
    struct big made = make(x);
    struct v2 scaled = scale(v, y);
    struct v4 mixed = lerp(a, b, 0.25f);
    struct d3 crossed = cross(d, e);
    union bits flipped = flip(u);
    return pair_sum(p, x) + bright.r + bright.g * 3 + bright.b + swapped.lo * 2 + swapped.hi +
           split_sum(x, 4, q) + (double)wide_split(3, w) + made.v[0] + made.v[5] * 2 +
           dot(v, scaled) + mixed.x + mixed.y * 2 + mixed.z * 3 + mixed.w * 4 + sum3(crossed) +
           spill(d, e, crossed, y) + backfill(y, x, v, 0.5f) + as_bits(u, x & 7) +
           flipped.f;
}
double relay(struct v2 v, struct pair p, struct d3 d) {
    struct v2 s = scale(v, 3.0f);
    return dot(v, s) + pair_sum(p, 1) + sum3(d) + s.y;
}
double use_all(int x, float y) {
    struct v2 v = { y, -y };
    struct pair p = { x, (short)x };
    struct d3 d = { x, y, 2.0 };
    return relay(v, p, d);
}
struct head shorter(struct head h, int by) {
    struct head out = { (unsigned short)(h.length - by), (unsigned char)(h.key + 1) };
    return out;
}
struct late postpone(struct late l, int by) {
    struct late out = { (unsigned char)(l.low + 1), l.high * by };
    return out;
}
unsigned int later(int a, union when w) { return w.late.high + w.late.low * a; }
unsigned int use_packed(int x) {
    struct head h = { (unsigned short)(x * 3), (unsigned char)x };
    struct head less = shorter(h, 5);
    struct late l = { (unsigned char)x, x * 77777u };
    union when w = { 0 };
    w.late = postpone(l, x + 1);
    return less.length * 7 + less.key + later(x, w);
}
