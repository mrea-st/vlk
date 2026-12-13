double mix(double x, float y, int n) { return x * y + n - x / 3.0; }
float fmix(float a, float b) { return -a * b + a / b - 1.5f; }
int compare(double a, double b) {
    return (a < b) + 2 * (a <= b) + 4 * (a > b) + 8 * (a >= b) + 16 * (a == b) + 32 * (a != b);
}
int fcompare(float a, float b) {
    return (a < b) + 2 * (a <= b) + 4 * (a > b) + 8 * (a >= b) + 16 * (a == b) + 32 * (a != b);
}
double convert(long long v, unsigned u, unsigned long long w, int i) {
    return (double)v + (float)u + (double)w + (float)i + (float)v;
}
float narrow(double d) { return (float)d; }
double split(int a, int b, int c, int d, int e, int f, int g, double x) { return x + g; }
double call_split(double x) { return split(1, 2, 3, 4, 5, 6, 7, x) * 2; }
