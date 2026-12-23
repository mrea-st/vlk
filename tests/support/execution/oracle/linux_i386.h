/* Register access in a signal context: 32-bit x86 code on Linux. */
#define _GNU_SOURCE
#include <stdint.h>
#include <string.h>
#include <ucontext.h>

typedef ucontext_t vlk_context;

/* The starter fixes where the program lies, outside every binary. */
#define VLK_HOST_START 0ULL
#define VLK_HOST_END 0ULL
/* In four gigabytes an address of the binary may well be one of the program's. */
#define VLK_OWN_MAPPINGS
/* Every argument is on the stack. */
#define VLK_STACK 16

static uint64_t vlk_pc(vlk_context *context) {
    return (uint32_t)context->uc_mcontext.gregs[REG_EIP];
}
static uint64_t vlk_sp(vlk_context *context) {
    return (uint32_t)context->uc_mcontext.gregs[REG_ESP];
}
/* The call pushed its return address over the first one. */
static const uint32_t *vlk_stack_arguments(vlk_context *context) {
    return (const uint32_t *)(uintptr_t)vlk_sp(context) + 1;
}
static uint64_t vlk_integer_argument(vlk_context *context, int index) {
    return vlk_stack_arguments(context)[index];
}
static uint64_t vlk_float_argument(vlk_context *context, int index) {
    (void)context;
    (void)index;
    return 0;
}
static void vlk_return(vlk_context *context, const uint64_t integers[2], const uint64_t floats[2]) {
    (void)floats;
    greg_t *registers = context->uc_mcontext.gregs;
    registers[REG_EAX] = (greg_t)integers[0];
    registers[REG_EDX] = (greg_t)integers[1];
    registers[REG_EIP] = *(greg_t *)(uintptr_t)vlk_sp(context);
    registers[REG_ESP] += 4;
}
/* Leaves the float or double of `bytes` bytes in `bits` as the one value on
   the x87 stack, which is empty at a call. */
static void vlk_return_float(vlk_context *context, uint32_t bytes, uint64_t bits) {
    float single;
    double wide;
    memcpy(&single, &bits, sizeof single);
    memcpy(&wide, &bits, sizeof wide);
    long double value = bytes == 4 ? (long double)single : (long double)wide;
    fpregset_t state = context->uc_mcontext.fpregs;
    memcpy(&state->_st[0], &value, 10);
    state->sw = (state->sw & ~0x3800UL) | 7 << 11;
    state->tag = 0xffff3fff;
}
/* A callee takes the address of the structure it returns off the stack. */
static void vlk_return_structure(vlk_context *context) {
    context->uc_mcontext.gregs[REG_ESP] += 4;
}
