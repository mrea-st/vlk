#include <stdarg.h>
#include <stddef.h>

#define EXPECT(condition) do { if (!(condition)) return __LINE__; } while (0)

#ifdef __APPLE__
int *__error(void);
#define errno (*__error())
#else
int *__errno_location(void);
#define errno (*__errno_location())
#endif

int abs(int);
int atoi(const char *);
long atol(const char *);
void *calloc(size_t, size_t);
void free(void *);
int isalpha(int);
int isdigit(int);
int isspace(int);
int isxdigit(int);
void *malloc(size_t);
void *memchr(const void *, int, size_t);
int memcmp(const void *, const void *, size_t);
void *memcpy(void *, const void *, size_t);
void *memmove(void *, const void *, size_t);
void *memset(void *, int, size_t);
void *realloc(void *, size_t);
int snprintf(char *, size_t, const char *, ...);
int sprintf(char *, const char *, ...);
int sscanf(const char *, const char *, ...);
char *stpcpy(char *, const char *);
int strcasecmp(const char *, const char *);
char *strcat(char *, const char *);
char *strchr(const char *, int);
int strcmp(const char *, const char *);
char *strcpy(char *, const char *);
size_t strcspn(const char *, const char *);
char *strdup(const char *);
size_t strlen(const char *);
int strncasecmp(const char *, const char *, size_t);
char *strncat(char *, const char *, size_t);
int strncmp(const char *, const char *, size_t);
char *strncpy(char *, const char *, size_t);
char *strndup(const char *, size_t);
size_t strnlen(const char *, size_t);
char *strpbrk(const char *, const char *);
char *strrchr(const char *, int);
size_t strspn(const char *, const char *);
char *strstr(const char *, const char *);
long strtol(const char *, char **, int);
long long strtoll(const char *, char **, int);
unsigned long strtoul(const char *, char **, int);
unsigned long long strtoull(const char *, char **, int);
int tolower(int);
int toupper(int);
int vsnprintf(char *, size_t, const char *, va_list);

int memory_functions(void) {
    char buffer[16] = "0123456789";
    EXPECT(memmove(buffer + 2, buffer, 4) == buffer + 2 && strcmp(buffer, "0101236789") == 0);
    EXPECT(memset(buffer, 'x', 3) == buffer && memcmp(buffer, "xxx123", 6) == 0);
    EXPECT(memcpy(buffer, "abc", 4) == buffer && memcmp(buffer, "abd", 3) < 0);
    EXPECT(memcmp("\xff", "\x01", 1) > 0 && memcmp("a", "b", 0) == 0);
    EXPECT(memchr(buffer, 'c', 3) == buffer + 2 && memchr(buffer, 'c', 2) == 0);
    EXPECT(memchr(buffer, 0, 9) == buffer + 3);
    return 0;
}

int search_functions(void) {
    const char *text = "one two one";
    EXPECT(strlen(text) == 11 && strlen("") == 0 && strnlen(text, 4) == 4 && strnlen(text, 99) == 11);
    EXPECT(strchr(text, 'o') == text && strrchr(text, 'o') == text + 8);
    EXPECT(strchr(text, 0) == text + 11 && strrchr(text, 0) == text + 11);
    EXPECT(strchr(text, 'x') == 0 && strrchr(text, 'x') == 0);
    EXPECT(strstr(text, "o o") == text + 6 && strstr(text, "one") == text);
    EXPECT(strstr(text, "") == text && strstr(text, "ones") == 0 && strstr("", "a") == 0);
    EXPECT(strcspn(text, " t") == 3 && strcspn(text, "") == 11 && strcspn(text, "x") == 11);
    EXPECT(strspn(text, "eno") == 3 && strspn(text, "") == 0 && strspn(text, " entwo") == 11);
    EXPECT(strpbrk(text, "wt") == text + 4 && strpbrk(text, "xyz") == 0);
    return 0;
}

int comparison_functions(void) {
    EXPECT(strcmp("abc", "abd") < 0 && strcmp("b", "abd") > 0 && strcmp("same", "same") == 0);
    EXPECT(strcmp("\x80", "\x7f") > 0 && strcmp("", "a") < 0);
    EXPECT(strncmp("abcx", "abcy", 3) == 0 && strncmp("abcx", "abcy", 4) < 0);
    EXPECT(strncmp("ab", "ab", (size_t)-1) == 0);
    EXPECT(strcasecmp("HeLLo", "hEllO") == 0 && strcasecmp("[", "a") < 0);
    EXPECT(strncasecmp("ABx", "aby", 2) == 0 && strncasecmp("ABx", "aby", 3) < 0);
    return 0;
}

int copy_functions(void) {
    char buffer[16];
    memset(buffer, '#', sizeof buffer);
    EXPECT(strcpy(buffer, "ab") == buffer && buffer[2] == 0 && buffer[3] == '#');
    EXPECT(strcat(buffer, "cd") == buffer && strcmp(buffer, "abcd") == 0);
    EXPECT(strncat(buffer, "efgh", 2) == buffer && strcmp(buffer, "abcdef") == 0);
    EXPECT(stpcpy(buffer, "xyz") == buffer + 3 && buffer[4] == 'e');
    EXPECT(strncpy(buffer, "q", 5) == buffer && memcmp(buffer, "q\0\0\0\0f", 6) == 0);
    EXPECT(strncpy(buffer, "long", 2) == buffer && memcmp(buffer, "lo\0", 3) == 0);
    return 0;
}

int character_functions(void) {
    EXPECT(toupper('a') == 'A' && toupper('A') == 'A' && toupper('{') == '{' && toupper(-1) == -1);
    EXPECT(tolower('Z') == 'z' && tolower('[') == '[' && tolower('0') == '0');
    EXPECT(isdigit('0') && isdigit('9') && !isdigit('/') && !isdigit(':') && !isdigit(-1));
    EXPECT(isalpha('z') && isalpha('A') && !isalpha('@') && !isalpha('['));
    EXPECT(isspace('\v') && isspace(' ') && !isspace('\b') && !isspace(0));
    EXPECT(isxdigit('f') && isxdigit('F') && !isxdigit('g') && !isxdigit('G'));
    EXPECT(abs(-5) == 5 && abs(7) == 7 && abs(0) == 0);
    return 0;
}

int allocation_functions(void) {
    char *text = malloc(4);
    EXPECT(text != 0);
    memcpy(text, "abc", 4);
    text = realloc(text, 100);
    EXPECT(text != 0 && strcmp(text, "abc") == 0);
    text[99] = 7;
    text = realloc(text, 2);
    EXPECT(text != 0 && text[0] == 'a' && text[1] == 'b');
    free(text);
    unsigned *numbers = calloc(3, sizeof *numbers);
    EXPECT(numbers != 0 && (numbers[0] | numbers[1] | numbers[2]) == 0);
    free(numbers);
    EXPECT(calloc((size_t)-1, 2) == 0);
    char *copy = strdup("copy"), *part = strndup("copy", 2);
    EXPECT(copy != 0 && part != 0 && strcmp(copy, "copy") == 0 && strcmp(part, "co") == 0);
    free(copy);
    free(part);
    free(0);
    return 0;
}

int integer_functions(void) {
    const char *text = " \t-0x1Fg";
    char *end;
    EXPECT(strtol(text, &end, 0) == -31 && end == text + 7);
    EXPECT(strtol(text, &end, 16) == -31 && end == text + 7);
    EXPECT(strtol(text, &end, 10) == 0 && end == text + 4);
    text = "0x";
    EXPECT(strtol(text, &end, 16) == 0 && end == text + 1);
    text = "+";
    EXPECT(strtol(text, &end, 10) == 0 && end == text);
    EXPECT(strtol("0778", &end, 0) == 63 && *end == '8');
    EXPECT(strtol("zZ!", &end, 36) == 35 * 36 + 35 && *end == '!');
    errno = 0;
    EXPECT(strtoll("9223372036854775807", 0, 10) == 0x7fffffffffffffffll && errno == 0);
    EXPECT(strtoll("9223372036854775808", 0, 10) == 0x7fffffffffffffffll && errno == 34);
    errno = 0;
    EXPECT(strtoll("-9223372036854775808", 0, 10) == -0x7fffffffffffffffll - 1 && errno == 0);
    EXPECT(strtoll("-9223372036854775809", 0, 10) == -0x7fffffffffffffffll - 1 && errno == 34);
    errno = 0;
    EXPECT(strtoull("18446744073709551615", 0, 10) == ~0ull && errno == 0);
    EXPECT(strtoull("18446744073709551616", 0, 10) == ~0ull && errno == 34);
    EXPECT(strtoull("-1", 0, 10) == ~0ull && strtoul("-2", 0, 10) == -2ul);
    EXPECT(atoi("  -42x") == -42 && atol("+17") == 17 && atoi("x") == 0);
    return 0;
}

int printed(const char *expected, const char *format, ...) {
    char text[64];
    va_list list;
    va_start(list, format);
    int length = vsnprintf(text, sizeof text, format, list);
    va_end(list);
    return length == (int)strlen(expected) && strcmp(text, expected) == 0;
}

int print_functions(void) {
    char text[8];
    EXPECT(printed("-5|+5| 5|005|5  ", "%d|%+d|% d|%03d|%-3d", -5, 5, 5, 5, 5));
    EXPECT(printed("-2147483648 4294967295", "%d %u", -2147483647 - 1, 4294967295u));
    EXPECT(printed("ff FF 0xff 0XFF 377 0377", "%x %X %#x %#X %o %#o", 255, 255, 255, 255, 255, 255));
    EXPECT(printed("0 0 |0|", "%#x %#o %.0d|%#.0o|", 0, 0, 0, 0));
    EXPECT(printed("00042|   00042|00042   |", "%.5d|%8.5d|%-8.5d|", 42, 42, 42));
    EXPECT(printed("-0042|  -42", "%05d|%5d", -42, -42));
    EXPECT(printed("-1 65535 -1 255", "%hd %hu %hhd %hhu", 65535, 65535, 255, 255));
    EXPECT(printed("-9223372036854775808 18446744073709551615", "%lld %llu",
                   -0x7fffffffffffffffll - 1, ~0ull));
    EXPECT(printed("1 4294967297 2", "%d %lld %d", 1, 4294967297ll, 2));
    EXPECT(printed("abc|ab |  abc|c|%", "%s|%-3.2s|%5s|%c|%%", "abc", "abc", "abc", 'c'));
    EXPECT(printed("   7|7   ", "%*d|%*d", 4, 7, -4, 7));
    EXPECT(printed("1 2 3 4 5 6 7 8 9 10", "%d %d %d %d %d %d %d %d %d %d", 1, 2, 3, 4, 5, 6, 7, 8, 9, 10));
    EXPECT(sprintf(text, "%s", "hello") == 5 && strcmp(text, "hello") == 0);
    EXPECT(snprintf(text, 4, "%s", "hello") == 5 && strcmp(text, "hel") == 0);
    EXPECT(snprintf(0, 0, "%d", 12345) == 5);
    return 0;
}

int scan_functions(void) {
    int first = 0, second = 0;
    unsigned value = 0;
    long long wide = 0;
    short narrow = 0;
    char word[8], pair[2];
    EXPECT(sscanf(" 12 -34", "%d%d", &first, &second) == 2 && first == 12 && second == -34);
    EXPECT(sscanf("1f,0x2A", "%x,%x", &value, &second) == 2 && value == 0x1f && second == 0x2a);
    EXPECT(sscanf("017 0x10 9", "%i %i %i", &first, &second, &value) == 3);
    EXPECT(first == 15 && second == 16 && value == 9);
    EXPECT(sscanf("12345", "%2d%*1d%d", &first, &second) == 2 && first == 12 && second == 45);
    EXPECT(sscanf("  word next", "%3s%2c", word, pair) == 2);
    EXPECT(strcmp(word, "wor") == 0 && pair[0] == 'd' && pair[1] == ' ');
    EXPECT(sscanf("-4294967297 70000", "%lld %hd", &wide, &narrow) == 2);
    EXPECT(wide == -4294967297ll && narrow == 4464);
    EXPECT(sscanf("", "%d", &first) == -1 && sscanf("x", "%d", &first) == 0);
    EXPECT(sscanf("5%x", "%d%%x", &first) == 1 && first == 5);
    EXPECT(sscanf("1 ", "%d %d", &first, &second) == 1);
    return 0;
}

typedef struct FILE FILE;
FILE *fopen(const char *, const char *);
int fclose(FILE *);
int fgetc(FILE *);
int fputs(const char *, FILE *);
int fseek(FILE *, long, int);
long ftell(FILE *);
void rewind(FILE *);

int file_functions(void) {
    FILE *file = fopen("created", "w+");
    EXPECT(file && fputs("0123456789", file) >= 0 && ftell(file) == 10);
    EXPECT(fseek(file, -3, 2) == 0 && ftell(file) == 7 && fgetc(file) == '7');
    EXPECT(fseek(file, 1, 1) == 0 && fgetc(file) == '9' && fgetc(file) == -1);
    rewind(file);
    EXPECT(ftell(file) == 0 && fgetc(file) == '0');
    EXPECT(fseek(file, 4, 0) == 0 && fputs("x", file) >= 0 && fseek(file, 0, 0) == 0);
    EXPECT(fseek(file, -1, 0) == -1 && errno == 22 && fclose(file) == 0);
    file = fopen("created", "a+");
    EXPECT(file && fputs("!", file) >= 0 && ftell(file) == 11);
    EXPECT(fseek(file, 4, 0) == 0 && fgetc(file) == 'x' && fgetc(file) == '5');
    EXPECT(fclose(file) == 0);
    return 0;
}

int pthread_create(unsigned long *, const void *, void *(*)(void *), void *);
int pthread_join(unsigned long, void **);
unsigned long pthread_self(void);

static unsigned long seen;
static void *count(void *limit) {
    int *total = limit;
    seen = pthread_self();
    for (int i = *total; i > 1; --i) *total += i - 1;
    return total;
}

int thread_functions(void) {
    unsigned long first = 0, second = 0;
    int one = 4, two = 10;
    void *returned = 0;
    EXPECT(pthread_create(&first, 0, count, &one) == 0);
    EXPECT(pthread_join(first, &returned) == 0 && returned == &one && one == 10);
    EXPECT(seen == first && seen != pthread_self());
    EXPECT(pthread_create(&second, 0, count, &two) == 0);
    EXPECT(pthread_join(second, 0) == 0 && two == 55 && seen == second);
    return 0;
}

double atof(const char *);
double strtod(const char *, char **);

static int reads(const char *text, double value, int length) {
    char *end;
    errno = 0;
    return strtod(text, &end) == value && end == text + length;
}

static int lists(char *out, const char *format, ...) {
    va_list list;
    va_start(list, format);
    int length = vsnprintf(out, 400, format, list);
    va_end(list);
    return length;
}

#define PRINTS(text, ...) \
    (snprintf(out, 400, __VA_ARGS__) == sizeof(text) - 1 && !strcmp(out, text) \
     && lists(out, __VA_ARGS__) == sizeof(text) - 1 && !strcmp(out, text))

int fraction_text_functions(void) {
    char out[400];
    volatile double zero = 0;
    EXPECT(PRINTS("2.500000 -0.1 3", "%f %.1f %.0f", 2.5, -.1, 2.5000001));
    EXPECT(PRINTS("0 2 2 0.12 0.38", "%.0f %.0f %.0f %.2f %.2f", .5, 1.5, 2.5, .125, .375));
    EXPECT(PRINTS("1.000000e+00 -2.50E-07 1e+100", "%e %.2E %.0e", 1., -2.5e-7, 1e100));
    EXPECT(PRINTS("0.0001 1e-05 100000 1e+06 1.5", "%g %g %g %g %g", 1e-4, 1e-5, 1e5, 1e6, 1.5));
    EXPECT(PRINTS("1.235E+04 0.00012346 0", "%.4G %.5g %g", 12345.678, .000123456, zero));
    EXPECT(PRINTS("1.00000 3. 3.e+00", "%#g %#.0f %#.0e", 1., 3., 3.));
    EXPECT(PRINTS("   +1.5|1.5    |-0001.5| 1.5", "%+7.1f|%-7.1f|%07.1f|% .1f", 1.5, 1.5, -1.5, 1.5));
    EXPECT(PRINTS("-0.0 inf  -INF", "%.1f %f %05F", -zero, 1 / zero, -1 / zero));
    EXPECT(PRINTS("7 0.5 x 8 1.5 2.5 9", "%d %g %c %lld %g %lg %d", 7, .5, 'x', 8LL, 1.5, 2.5, 9));
    EXPECT(PRINTS("179769313486231570814527423731704356798070567525844996598917476803157260780"
                  "028538760589558632766878171540458953514382464234321326889464182768467546703"
                  "537516986049910576551282076245490090389328944075868508455133942304583236903"
                  "222948165808559332123348274797826204144723168738177180919299881250404026184"
                  "124858368.0", "%.1f", 1.7976931348623157e308));
    EXPECT(PRINTS("0.1000000000000000055511151231257827021181583404541015625000", "%.58f", .1));
    EXPECT(lists(out, "%g %g %g %g %g %g %g %g %g %g", 1., 2., 3., 4., 5., 6., 7., 8., 9., 10.) == 20);
    EXPECT(!strcmp(out, "1 2 3 4 5 6 7 8 9 10"));
    return 0;
}

int fraction_functions(void) {
    EXPECT(atof("2.5") == 2.5 && atof(" -0.1x") == -0.1 && atof("x") == 0);
    EXPECT(reads("12", 12, 2) && reads("+.5.", .5, 3) && reads("7.", 7, 2));
    EXPECT(reads(".", 0, 0) && reads("-", 0, 0) && reads("  e5", 0, 0));
    EXPECT(reads("1e3", 1000, 3) && reads("1e", 1, 1) && reads("1e+", 1, 1));
    EXPECT(reads("25E-1,", 2.5, 5) && reads("0.1e1e1", 1, 5) && errno == 0);
    EXPECT(reads("123456789012345678901234567890", 1.2345678901234568e29, 30));
    EXPECT(reads("2.2250738585072011e-308", 2.2250738585072011e-308, 23) && errno == 34);
    EXPECT(reads("1e-400", 0, 6) && errno == 34);
    EXPECT(strtod("1e400", 0) == __builtin_inf() && errno == 34);
    EXPECT(1 / strtod("-0", 0) == -__builtin_inf());
    return 0;
}

char *strtok(char *, const char *);
char *strtok_r(char *, const char *, char **);
char *strsep(char **, const char *);
size_t strlcpy(char *, const char *, size_t);
size_t strlcat(char *, const char *, size_t);
char *strchrnul(const char *, int);
void *mempcpy(void *, const void *, size_t);
void explicit_bzero(void *, size_t);
int asprintf(char **, const char *, ...);
void *reallocarray(void *, size_t, size_t);

int text_functions(void) {
    char text[] = ",a,,bc;", *next = text, *kept, out[8];
    EXPECT(!strcmp(strtok(text, ",;"), "a") && !strcmp(strtok(0, ",;"), "bc"));
    EXPECT(!strtok(0, ",;") && !strtok(0, ",;"));
    strcpy(text, "x y");
    EXPECT(!strcmp(strtok_r(text, " ", &kept), "x") && !strcmp(strtok_r(0, " ", &kept), "y"));
    EXPECT(!strtok_r(0, " ", &kept));
    strcpy(text, "p::q");
    EXPECT(!strcmp(strsep(&next, ":"), "p") && !*strsep(&next, ":") && !strcmp(strsep(&next, ":"), "q"));
    EXPECT(!next && !strsep(&next, ":"));
    EXPECT(strlcpy(out, "0123456789", sizeof out) == 10 && !strcmp(out, "0123456"));
    EXPECT(strlcpy(out, "ab", sizeof out) == 2 && strlcat(out, "cdefghij", sizeof out) == 10);
    EXPECT(!strcmp(out, "abcdefg") && strlcpy(out, "x", 0) == 1 && *out == 'a');
    EXPECT(strlcat(out, "xy", 3) == 5 && !strcmp(out, "abcdefg"));
    EXPECT(*strchrnul(out, 'c') == 'c' && strchrnul(out, 'z') == out + 7);
    EXPECT(mempcpy(out, "zz", 2) == out + 2 && !strcmp(out, "zzcdefg"));
    explicit_bzero(out, 2);
    EXPECT(!out[0] && !out[1] && out[2] == 'c');
    EXPECT(asprintf(&next, "%s-%d", "n", 42) == 4 && !strcmp(next, "n-42"));
    next = reallocarray(next, 4, 8);
    EXPECT(next && !strcmp(next, "n-42") && !reallocarray(next, (size_t)-1, 16));
    free(next);
    return 0;
}

const unsigned short **__ctype_b_loc(void);
const int **__ctype_tolower_loc(void);
const int **__ctype_toupper_loc(void);
int isalpha(int), isdigit(int), isspace(int), isprint(int), iscntrl(int), ispunct(int), isalnum(int);
int isupper(int), islower(int), isxdigit(int), isgraph(int), isblank(int);
char *gettext(const char *);
char *ngettext(const char *, const char *, unsigned long);
int sigemptyset(void *), sigfillset(void *), sigaddset(void *, int), sigdelset(void *, int);
int sigismember(const void *, int);

static int bit(int place) {
    const short one = 1;
    return *(const char *)&one ? (place < 8 ? 256 << place : 1 << (place - 8)) : 1 << place;
}

int stored_functions(void) {
    static size_t (*const lengths[])(const char *) = {strlen, 0};
    size_t (*volatile length)(const char *) = lengths[0];
    EXPECT(length == strlen && length("four") == 4);
    return 0;
}

int locale_functions(void) {
    const unsigned short *classes = *__ctype_b_loc();
    for (int c = -1; c < 128; c += 3) {
        int held[] = {isupper(c), islower(c), isalpha(c), isdigit(c), isxdigit(c), isspace(c),
                      isprint(c), isgraph(c), isblank(c), iscntrl(c), ispunct(c), isalnum(c)};
        for (int place = 0; place < 12; place++)
            EXPECT(!(classes[c] & bit(place)) == !held[place]);
    }
    const int *lower = *__ctype_tolower_loc(), *upper = *__ctype_toupper_loc();
    EXPECT(lower['A'] == 'a' && lower['a'] == 'a' && lower['@'] == '@' && lower[-1] == -1);
    EXPECT(upper['z'] == 'Z' && upper['{'] == '{' && upper[200] == 200 && upper[-56] == 200);
    EXPECT(__ctype_b_loc() == __ctype_b_loc() && classes[-128] == 0 && classes[255] == 0);
    EXPECT(!strcmp(gettext("text"), "text"));
    EXPECT(*ngettext("one", "many", 1) == 'o' && *ngettext("one", "many", 0) == 'm');
    unsigned long long signals[16];
    EXPECT(!sigemptyset(signals) && !sigaddset(signals, 2) && !sigaddset(signals, 40));
    EXPECT(sigismember(signals, 2) == 1 && sigismember(signals, 40) == 1 && !sigismember(signals, 3));
    EXPECT(!sigdelset(signals, 2) && !sigismember(signals, 2));
    EXPECT(!sigfillset(signals) && sigismember(signals, 9) == 1);
    return 0;
}

typedef __WCHAR_TYPE__ wchar_t;
typedef unsigned wint_t;
size_t wcslen(const wchar_t *), mbstowcs(wchar_t *, const char *, size_t);
size_t mbrtowc(wchar_t *, const char *, size_t, void *), wcrtomb(char *, wchar_t, void *);
wchar_t *wcscpy(wchar_t *, const wchar_t *), *wcschr(const wchar_t *, wchar_t);
int wcscmp(const wchar_t *, const wchar_t *), wcwidth(wchar_t), mbsinit(const void *);
int iswalpha(wint_t), iswspace(wint_t);
wint_t towupper(wint_t), btowc(int);

int wide_functions(void) {
    wchar_t text[8], other[8];
    EXPECT(wcslen(L"four") == 4 && wcslen(L"") == 0);
    EXPECT(mbstowcs(text, "wide", 8) == 4 && !wcscmp(text, L"wide"));
    EXPECT(mbstowcs(text, "widest", 2) == 2 && text[1] == 'i' && text[2] == 'd');
    EXPECT(mbstowcs(0, "wide", 0) == 4 && mbstowcs(text, "\x80", 8) == (size_t)-1);
    EXPECT(wcscpy(other, L"abc") == other && wcscmp(other, L"abd") < 0 && wcscmp(L"b", other) > 0);
    EXPECT(wcschr(other, 'b') == other + 1 && wcschr(other, 0) == other + 3 && !wcschr(other, 'x'));
    wchar_t read = 0;
    char written[2] = {0, 7};
    EXPECT(mbrtowc(&read, "x", 1, 0) == 1 && read == 'x' && mbrtowc(&read, "", 1, 0) == 0);
    EXPECT(mbrtowc(&read, "x", 0, 0) == (size_t)-2 && mbrtowc(&read, "\xff", 1, 0) == (size_t)-1);
    EXPECT(wcrtomb(written, 'y', 0) == 1 && written[0] == 'y' && written[1] == 7);
    EXPECT(wcrtomb(written, 0x3b1, 0) == (size_t)-1 && mbsinit(0));
    EXPECT(wcwidth('a') == 1 && wcwidth(0) == 0 && wcwidth('\n') == -1);
    EXPECT(iswalpha('a') && !iswalpha('1') && iswspace(' ') && towupper('q') == 'Q');
    EXPECT(btowc('a') == 'a' && btowc(200) == (wint_t)-1);
    return 0;
}

char *strerror(int), *nl_langinfo(int), *textdomain(const char *);
long long strtoimax(const char *, char **, int);

int error_functions(void) {
    EXPECT(!strcmp(strerror(0), "Success") && !strcmp(strerror(2), "No such file or directory"));
    EXPECT(!strcmp(strerror(-1), "Unknown error -1") && !strcmp(strerror(4000), "Unknown error 4000"));
    EXPECT(!strcmp(nl_langinfo(14), "ANSI_X3.4-1968") && !strcmp(textdomain("name"), "name"));
    EXPECT(strtoimax("-7000000000", 0, 10) == -7000000000ll);
    return 0;
}

struct action { void (*handler)(int); unsigned long mask[128 / sizeof(long)]; int flags; void *restorer; };
int sigaction(int, const struct action *, struct action *), sigprocmask(int, const void *, void *);
void (*signal(int, void (*)(int)))(int);
static void ignored(int signal) { (void)signal; }

int signal_functions(void) {
    struct action new, old;
    memset(&new, 0, sizeof new);
    memset(&old, 255, sizeof old);
    new.handler = ignored;
    new.flags = 0x40000000;
    EXPECT(!sigemptyset(new.mask) && !sigaddset(new.mask, 3));
    EXPECT(!sigaction(2, &new, &old) && !old.handler && !old.flags && !sigismember(old.mask, 1));
    EXPECT(!sigaction(2, 0, &old) && old.handler == ignored && old.flags == 0x40000000);
    EXPECT(sigismember(old.mask, 3) == 1 && signal(2, 0) == ignored);
    unsigned long long set[16], held[16];
    EXPECT(!sigemptyset(set) && !sigaddset(set, 40) && !sigaddset(set, 9));
    EXPECT(!sigprocmask(0, set, held) && !sigismember(held, 40));
    EXPECT(!sigprocmask(1, 0, held) && sigismember(held, 40) && !sigismember(held, 9));
    EXPECT(!sigprocmask(1, set, 0) && !sigprocmask(2, 0, held) && !sigismember(held, 40));
    return 0;
}

void *sbrk(long);

int segment_functions(void) {
    char *start = sbrk(0);
    EXPECT(start != (char *)-1 && sbrk(5000) == start && start[4999] == 0);
    start[4999] = 3;
    EXPECT(sbrk(-1000) == start + 5000 && sbrk(0) == start + 4000);
    EXPECT(sbrk(1l << 30) == (void *)-1 && errno == 12 && sbrk(0) == start + 4000);
    return 0;
}
