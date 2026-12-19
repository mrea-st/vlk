#include <stdint.h>

/* The originals, and the printed C of each, called by the original
   prototypes: the caller widens narrow arguments to 32 bits and packs those
   on the stack by their own sizes, as Apple's arm64 ABI has it. */
#define PAIR(ret, name, params) \
    extern ret name params;     \
    extern ret printed_##name params;
PAIR(int, widen, (signed char, unsigned short))
PAIR(int8_t, clamp_byte, (int8_t, int8_t))
PAIR(int, pass_down, (uint8_t, int16_t))
PAIR(int, scaled, (int32_t, uint8_t, int8_t, uint16_t, int16_t, uint8_t, int8_t, uint16_t,
                   uint8_t, int8_t))

int main(void) {
    for (int x = -300; x <= 300; x += 7) {
        for (int y = -70000; y <= 70000; y += 4999) {
            if (widen(x, y) != printed_widen(x, y)) return 1;
            if (clamp_byte(x, y) != printed_clamp_byte(x, y)) return 2;
            if (pass_down(x, y) != printed_pass_down(x, y)) return 3;
            if (scaled(y, x, x + 1, y, y + 3, x - 2, -x, y * 3, x * 5, x + y)
                != printed_scaled(y, x, x + 1, y, y + 3, x - 2, -x, y * 3, x * 5, x + y))
                return 4;
        }
    }
    return 0;
}
