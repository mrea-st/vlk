int printf(const char *format, ...);
unsigned long strlen(const char *text);

extern int shared_counter;

static const char *const names[] = {"zero", "one", "two"};

int counter_plus(int delta) { return shared_counter + delta; }

unsigned long greet(const char *who) {
    printf("hello %s\n", who);
    return strlen(who);
}

const char *name_of(unsigned char index) { return names[index % 3]; }

int narrow_sum(signed char a, unsigned short b) { return a + b; }
