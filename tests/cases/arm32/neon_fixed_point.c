/* Advanced SIMD saturating shifts by an immediate on fixed-point data:
 * narrowing shifts with and without rounding to signed and unsigned lanes,
 * left shifts held at the lane limits, and the saturation flag read back
 * from the status register. */

#include <arm_neon.h>

void q31_to_q15(short *out, const int *a, int n) {
    for (int i = 0; i + 4 <= n; i += 4)
        vst1_s16(out + i, vqrshrn_n_s32(vld1q_s32(a + i), 16));
}

void pixels_to_bytes(unsigned char *out, const short *a, int n) {
    for (int i = 0; i + 8 <= n; i += 8)
        vst1_u8(out + i, vqrshrun_n_s16(vld1q_s16(a + i), 6));
}

void scaled_unsigned(unsigned short *out, const unsigned *a, int n) {
    for (int i = 0; i + 4 <= n; i += 4)
        vst1_u16(out + i, vqshrn_n_u32(vld1q_u32(a + i), 4));
}

void scaled_to_unsigned(unsigned short *out, const int *a, int n) {
    for (int i = 0; i + 4 <= n; i += 4)
        vst1_u16(out + i, vqshrun_n_s32(vld1q_s32(a + i), 12));
}

void rounded_unsigned(unsigned char *out, const unsigned short *a, int n) {
    for (int i = 0; i + 8 <= n; i += 8)
        vst1_u8(out + i, vqrshrn_n_u16(vld1q_u16(a + i), 3));
}

void gain(short *out, const short *a, int n) {
    for (int i = 0; i + 8 <= n; i += 8)
        vst1q_s16(out + i, vqshlq_n_s16(vld1q_s16(a + i), 3));
}

void unsigned_gain(unsigned char *out, const unsigned char *a, int n) {
    for (int i = 0; i + 8 <= n; i += 8)
        vst1_u8(out + i, vqshl_n_u8(vld1_u8(a + i), 2));
}

void positive_gain(unsigned *out, const int *a, int n) {
    for (int i = 0; i + 4 <= n; i += 4)
        vst1q_u32(out + i, vqshluq_n_s32(vld1q_s32(a + i), 5));
}

int narrowed(signed char *out, const short *a, int n) {
    __builtin_arm_set_fpscr(0);
    for (int i = 0; i + 8 <= n; i += 8)
        vst1_s8(out + i, vqshrn_n_s16(vld1q_s16(a + i), 2));
    return __builtin_arm_get_fpscr() >> 27 & 1;
}
