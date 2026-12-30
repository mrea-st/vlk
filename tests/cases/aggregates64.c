struct words { long long a, b; };
struct doubles { double x, y; };
struct floats { float x, y; };
struct word_double { long long a; double y; };
struct double_word { double x; long long b; };
struct int_float { int i; float f; };
struct byte_float { char c; float f; };
struct small { unsigned char a; short b; int c; long long d; };
struct inner { int a; };
struct nested { struct inner p; float q; };
struct list { float v[2]; };
struct three { float a, b, c; };
struct four { double a, b, c, d; };
struct large { long long a, b, c; double d; };
union number { double d; long long l; };
struct head { unsigned short length; unsigned char key; } __attribute__((packed));
struct late { unsigned char low; unsigned int high; } __attribute__((packed));
union when { long long full; struct late late; };
struct full { unsigned char a; unsigned int b; unsigned short c; unsigned char d; } __attribute__((packed));

long long triple(long long x) { return x * 3; }
struct words pair(long long a, long long b) { struct words r = { triple(a), b }; return r; }
struct words kept(long long a, long long b) { struct words r = { a, b + 1 }; return r; }
struct words swap(struct words p) { struct words r = { p.b, p.a }; return r; }
struct words relay(long long x) { return pair(x + 1, x); }
struct words choose(int c, long long x) { if (c > 3) return pair(x, 7); struct words r = { c, x }; return r; }
struct doubles mix(int a, double b, long long c, float d) { struct doubles r = { a + b, c * (double)d }; return r; }
struct floats halves(float a) { struct floats r = { a, a + 1 }; return r; }
struct word_double count(long long a, double b) { struct word_double r = { a + 1, b * 2 }; return r; }
struct double_word amount(double a, long long b) { struct double_word r = { a * 2, b + 1 }; return r; }
struct int_float whole(int a) { struct int_float r = { a, a + 1.0f }; return r; }
struct byte_float letter(int a, float b) { struct byte_float r = { (char)a, b * 2 }; return r; }
struct small narrow(int a, long long b) { struct small r = { (unsigned char)a, (short)(a + 1), a + 2, b }; return r; }
struct nested inside(int a) { struct nested r; r.p.a = a; r.q = a + 0.5f; return r; }
struct list both(float a) { struct list r = { { a, a * 3 } }; return r; }
struct three steps(float a) { struct three r = { a, a + 1, a + 2 }; return r; }
struct four spread(double a) { struct four r = { a, a + 1, a + 2, a + 3 }; return r; }
struct large memory(long long a, double d) { struct large r = { a, a + 1, a + 2, d }; return r; }
union number either(double d) { union number r; r.d = d; return r; }
struct words last(long long a, long long b, long long c, long long d, long long e, long long f, long long g, long long h, struct words s, int k) { struct words r = { a + b + c + d + e + f + g + h + k, s.a - s.b }; return r; }
struct head shorter(struct head h, int by) { struct head out = { (unsigned short)(h.length - by), (unsigned char)(h.key + 1) }; return out; }
struct late postpone(struct late l, int by) { struct late out = { (unsigned char)(l.low + 1), l.high * by }; return out; }
unsigned int later(int a, union when w) { return w.late.high + w.late.low * a; }
struct full refill(struct full f, int by) { struct full out = { (unsigned char)(f.a + by), f.b * by, (unsigned short)(f.c - by), f.d }; return out; }

long long use_pair(long long x) { struct words r = pair(x, 5); return r.a * 7 + r.b; }
long long use_kept(long long x) { struct words r = kept(x, 5); return r.a * 7 + r.b; }
long long use_swap(long long x) { struct words p = { x, 3 }; struct words r = swap(p); return r.a * 7 + r.b; }
long long use_relay(long long x) { struct words r = relay(x); return r.a - r.b; }
long long use_choose(long long x) { struct words r = choose((int)x, x + 5); return r.a * 7 + r.b; }
double use_mix(long long x) { struct doubles r = mix((int)x, 1.5, x + 1, 2.5f); return r.x * 100 + r.y; }
double use_halves(long long x) { struct floats r = halves((float)x); return r.x * 100 + r.y; }
double use_count(long long x) { struct word_double r = count(x, 1.5); return (double)r.a * 100 + r.y; }
double use_amount(long long x) { struct double_word r = amount(2.5, x); return r.x * 100 + (double)r.b; }
double use_whole(long long x) { struct int_float r = whole((int)x); return r.i * 100 + r.f; }
double use_letter(long long x) { struct byte_float r = letter((int)x, 1.25f); return r.c * 100 + r.f; }
double use_narrow(long long x) { struct small r = narrow((int)x, 9); return (double)(r.a * 1000 + r.b * 100 + r.c * 10 + r.d); }
double use_inside(long long x) { struct nested r = inside((int)x); return r.p.a * 1000 + r.q; }
double use_both(long long x) { struct list r = both((float)x); return r.v[0] * 1000 + r.v[1]; }
double use_steps(long long x) { struct three r = steps((float)x); return r.a * 100 + r.b * 10 + r.c; }
double use_spread(long long x) { struct four r = spread((double)x); return r.a * 1000 + r.b * 100 + r.c * 10 + r.d; }
double use_memory(long long x) { struct large r = memory(x, 2.5); return (double)(r.a * 1000 + r.b * 100 + r.c * 10) + r.d; }
long long use_either(long long x) { union number r = either((double)x + 0.5); return r.l >> 3; }
long long use_last(long long x) { struct words s = { x, 77 }; struct words r = last(1, 2, 3, 4, 5, 6, 7, 8, s, 9); return r.a * 7 + r.b; }
long long use_shorter(long long x) { struct head h = { (unsigned short)(x * 300), (unsigned char)x }; struct head r = shorter(h, 5); return r.length * 7 + r.key; }
long long use_postpone(long long x) { struct late l = { (unsigned char)x, (unsigned int)(x * 77777) }; struct late r = postpone(l, 3); return r.high * 7LL + r.low; }
long long use_later(long long x) { union when w = { 0 }; w.late.low = (unsigned char)x; w.late.high = (unsigned int)(x * 99); return later((int)x, w); }
long long use_refill(long long x) { struct full f = { (unsigned char)x, (unsigned int)(x * 77777), (unsigned short)(x * 300), 9 }; struct full r = refill(f, 3); return r.b * 7LL + r.a * 5 + r.c - r.d; }
