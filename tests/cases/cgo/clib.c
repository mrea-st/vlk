#include "clib.h"

int64_t c_scale(int32_t count, int64_t base, double factor) {
  return (int64_t)(count * factor) + base;
}

uint32_t c_checksum(const unsigned char *data, size_t size) {
  uint32_t sum = 0;
  for (size_t i = 0; i < size; i++)
    sum = sum * 31 + data[i];
  return sum;
}

const char *c_greeting(int formal) {
  return formal ? "good day" : "hi";
}
