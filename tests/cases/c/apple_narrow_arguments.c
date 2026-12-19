#include <stdint.h>

int widen(signed char c, unsigned short s) { return c + s; }

int8_t clamp_byte(int8_t value, int8_t limit) { return value > limit ? limit : value; }

__attribute__((noinline)) int pass_down(uint8_t a, int16_t b) { return widen((signed char)a, (unsigned short)b) * 3; }

int scaled(int32_t a, uint8_t b, int8_t c, uint16_t d, int16_t e, uint8_t f, int8_t g, uint16_t h, uint8_t i, int8_t j) {
    return a + b * 2 + c * 3 + d * 4 + e * 5 + f * 6 + g * 7 + h * 8 + i * 9 + j * 10;
}
