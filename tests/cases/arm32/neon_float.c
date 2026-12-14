/* Advanced SIMD floating-point intrinsics: fused multiply-adds, the
 * reciprocal and reciprocal square root estimates and their Newton-Raphson
 * steps, half-precision conversions, and the saturation flag read back from
 * the status register. */

#include <arm_neon.h>

void fused_multiply_add(float *out, const float *a, const float *b, int n) {
    for (int i = 0; i + 4 <= n; i += 4)
        vst1q_f32(out + i, vfmaq_f32(vld1q_f32(out + i), vld1q_f32(a + i), vld1q_f32(b + i)));
}

void fused_multiply_subtract(float *out, const float *a, const float *b, int n) {
    for (int i = 0; i + 2 <= n; i += 2)
        vst1_f32(out + i, vfms_f32(vld1_f32(out + i), vld1_f32(a + i), vld1_f32(b + i)));
}

void reciprocal(float *out, const float *a, int n) {
    for (int i = 0; i + 4 <= n; i += 4) {
        float32x4_t d = vld1q_f32(a + i);
        float32x4_t x = vrecpeq_f32(d);
        x = vmulq_f32(vrecpsq_f32(d, x), x);
        x = vmulq_f32(vrecpsq_f32(d, x), x);
        vst1q_f32(out + i, x);
    }
}

void reciprocal_square_root(float *out, const float *a, int n) {
    for (int i = 0; i + 4 <= n; i += 4) {
        float32x4_t d = vld1q_f32(a + i);
        float32x4_t x = vrsqrteq_f32(d);
        x = vmulq_f32(vrsqrtsq_f32(vmulq_f32(d, x), x), x);
        vst1q_f32(out + i, x);
    }
}

void unsigned_estimates(unsigned *out, const unsigned *a, int n) {
    for (int i = 0; i + 4 <= n; i += 4) {
        uint32x4_t x = vld1q_u32(a + i);
        vst1q_u32(out + i, veorq_u32(vrecpeq_u32(x), vrsqrteq_u32(x)));
    }
}

void to_halves(unsigned short *out, const float *a, int n) {
    for (int i = 0; i + 4 <= n; i += 4)
        vst1_u16(out + i, vreinterpret_u16_f16(vcvt_f16_f32(vld1q_f32(a + i))));
}

void from_halves(float *out, const unsigned short *a, int n) {
    for (int i = 0; i + 4 <= n; i += 4)
        vst1q_f32(out + i, vcvt_f32_f16(vreinterpret_f16_u16(vld1_u16(a + i))));
}

void scalar_halves(__fp16 *out, const float *a, float *back, int n) {
    for (int i = 0; i < n; i++) {
        out[i] = (__fp16)a[i];
        back[i] = (float)out[i];
    }
}

int saturated_sum(signed char *out, const signed char *a, const signed char *b, int n) {
    __builtin_arm_set_fpscr(0);
    for (int i = 0; i + 16 <= n; i += 16)
        vst1q_s8(out + i, vqaddq_s8(vld1q_s8(a + i), vld1q_s8(b + i)));
    return __builtin_arm_get_fpscr() >> 27 & 1;
}

int narrowed(short *out, const int *a, int n) {
    __builtin_arm_set_fpscr(0);
    for (int i = 0; i + 4 <= n; i += 4)
        vst1_s16(out + i, vqmovn_s32(vld1q_s32(a + i)));
    return __builtin_arm_get_fpscr();
}
