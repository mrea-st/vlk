/* Register access in a signal context: Linux on x86-64. */
#define _GNU_SOURCE
#include <stdint.h>
#include <string.h>
#include <ucontext.h>

typedef ucontext_t vlk_context;

/* The starter fixes where the program lies, outside every binary. */
#define VLK_HOST_START 0ULL
#define VLK_HOST_END 0ULL

static uint64_t vlk_pc(vlk_context *context) { return context->uc_mcontext.gregs[REG_RIP]; }
static uint64_t vlk_sp(vlk_context *context) { return context->uc_mcontext.gregs[REG_RSP]; }
static uint64_t vlk_integer_argument(vlk_context *context, int index) {
    static const int registers[] = {REG_RDI, REG_RSI, REG_RDX, REG_RCX, REG_R8, REG_R9};
    return index < 6 ? (uint64_t)context->uc_mcontext.gregs[registers[index]] : 0;
}
static uint64_t vlk_float_argument(vlk_context *context, int index) {
    const uint32_t *lanes = context->uc_mcontext.fpregs->_xmm[index].element;
    return lanes[0] | (uint64_t)lanes[1] << 32;
}
/* The call pushed its return address over the first stack argument. */
static const uint64_t *vlk_stack_arguments(vlk_context *context) {
    return (const uint64_t *)vlk_sp(context) + 1;
}
static void vlk_set_float(vlk_context *context, int index, uint64_t value) {
    uint32_t *lanes = context->uc_mcontext.fpregs->_xmm[index].element;
    lanes[0] = (uint32_t)value;
    lanes[1] = (uint32_t)(value >> 32);
    lanes[2] = lanes[3] = 0;
}
static void vlk_return(vlk_context *context, const uint64_t integers[2], const uint64_t floats[2]) {
    greg_t *registers = context->uc_mcontext.gregs;
    registers[REG_RAX] = integers[0];
    registers[REG_RDX] = integers[1];
    vlk_set_float(context, 0, floats[0]);
    vlk_set_float(context, 1, floats[1]);
    registers[REG_RIP] = *(uint64_t *)registers[REG_RSP];
    registers[REG_RSP] += 8;
}
