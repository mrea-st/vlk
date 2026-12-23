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
