/* Memory of a size that the code computes, taken from the stack. */
#define TAKE(size) __builtin_alloca(size)

extern int fill(char *bytes, unsigned long size);
extern int nine(int, int, int, int, int, int, int, int, char *);

/* An array of variable length, filled and read by the function itself. */
unsigned reversed(const unsigned *values, unsigned count) {
  volatile unsigned copy[count + 1];
  unsigned sum = 0;
  for (unsigned i = 0; i < count; i++)
    copy[count - 1 - i] = values[i];
  for (unsigned i = 0; i < count; i++)
    sum = sum * 3 + copy[i];
  return sum;
}

/* Memory on one way only, and the same call after both. */
int either(char *given, unsigned long size) {
  char *bytes = size < 256 ? TAKE(size + 1) : given;
  bytes[0] = 1;
  return fill(bytes, size) + bytes[0];
}

/* A call that takes an argument on the stack, below the memory. */
int below(unsigned long size) {
  char *bytes = TAKE(size);
  return nine(1, 2, 3, 4, 5, 6, 7, 8, bytes);
}

/* Two sizes, and one that is given back before the function ends. */
int scoped(unsigned long first, unsigned long second) {
  int sum = 0;
  {
    char bytes[first + 1];
    sum += fill(bytes, first);
  }
  char *bytes = TAKE(second + 1);
  return sum + fill(bytes, second);
}

/* More alignment than the stack has. */
int aligned(unsigned long size) {
  _Alignas(64) char bytes[64];
  char *more = __builtin_alloca_with_align(size, 512);
  return fill(bytes, 64) + fill(more, size);
}
