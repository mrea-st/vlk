/* Register access in a signal context: Linux on AArch64. */
#define _GNU_SOURCE
#include <stdint.h>
#include <string.h>
#include <asm/sigcontext.h>
#include <ucontext.h>

typedef ucontext_t vlk_context;

/* The starter fixes where the program lies, outside every binary. */
#define VLK_HOST_START 0ULL
#define VLK_HOST_END 0ULL

static uint64_t vlk_pc(vlk_context *context) { return context->uc_mcontext.pc; }
static uint64_t vlk_sp(vlk_context *context) { return context->uc_mcontext.sp; }
static uint64_t vlk_integer_argument(vlk_context *context, int index) {
    return context->uc_mcontext.regs[index];
}
static struct fpsimd_context *vlk_vectors(vlk_context *context) {
    struct _aarch64_ctx *record = (struct _aarch64_ctx *)context->uc_mcontext.__reserved;
    while (record->magic != 0 && record->magic != FPSIMD_MAGIC) {
        record = (struct _aarch64_ctx *)((char *)record + record->size);
    }
    return record->magic == FPSIMD_MAGIC ? (struct fpsimd_context *)record : 0;
}
static uint64_t vlk_float_argument(vlk_context *context, int index) {
    struct fpsimd_context *vectors = vlk_vectors(context);
    return vectors ? (uint64_t)vectors->vregs[index] : 0;
}
static const uint64_t *vlk_stack_arguments(vlk_context *context) {
    return (const uint64_t *)vlk_sp(context);
}
static void vlk_return(vlk_context *context, const uint64_t integers[2], const uint64_t floats[2]) {
    context->uc_mcontext.regs[0] = integers[0];
    context->uc_mcontext.regs[1] = integers[1];
    struct fpsimd_context *vectors = vlk_vectors(context);
    if (vectors) {
        vectors->vregs[0] = floats[0];
        vectors->vregs[1] = floats[1];
    }
    context->uc_mcontext.pc = context->uc_mcontext.regs[30];
}
