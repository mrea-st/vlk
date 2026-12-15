struct halves { float lo, hi; };
struct triple { double a, b, c; };
float kept;

float fscale(float x, float y) { return x * y + 1.0f; }
double mixed(float a, double b, float c, int n) { return a * b - c + n; }
float backfill(float a, double b, float c, double d, float e) {
    return a - c * e + (float)(b / d);
}
double many(double a, double b, double c, double d, double e, double f, double g, double h,
            double i, int j, float k) {
    return a + b * c - d + e * f - g + h / i + j * k;
}
float pile(float a, float b, float c, float d, float e, float f, float g, float h, float i,
           float j, float k, float l, float m, float n, float o, float p, float q, int r) {
    return a - b + c * d - e + f - g * h + i - j + k * l - m + n - o * p + q / r;
}
double words(long long v, float f, int i, double d, long long w) {
    return (double)(v - w) * f + i * d;
}
float narrow(double d) { return (float)d; }
double widen(float x) { return (double)x * 2.0; }
int compare(double a, float b) { return (a < b) + 2 * (a <= b) + 4 * (a == b) + 8 * (a != b); }
struct halves split(double x) {
    struct halves h = { (float)x, (float)(x - (float)x) };
    return h;
}
struct triple spread(double y, float x) {
    struct triple t = { x * y, x + y, y - x };
    return t;
}
void keep(float x, float y) { kept = x * y + 1.0f; }
double call_all(double x, float y) {
    float f = (float)x;
    struct halves h = split(x);
    struct triple t = spread(x, y);
    keep(f, y);
    return h.lo + h.hi * 2.0f + t.a - t.b * t.c + kept +
           many(x, 1.0, y, 3.0, 4.0, 5.0, 6.0, 7.0, 8.0, 9, f) + mixed(f, x, y, 3) + fscale(f, y) + backfill(y, x, f, 2.0, 0.5f) +
           pile(f, y, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, f, 5) +
           words(7, y, 3, x, -2) + narrow(x) + widen(y) + compare(x, y);
}
float call_pile(float x) {
    return pile(x, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, x, 4) * 2.0f;
}
