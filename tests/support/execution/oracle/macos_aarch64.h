/* Register access in a signal context: macOS on AArch64. */
#include <stdint.h>
#include <string.h>
#include <sys/ucontext.h>

typedef ucontext_t vlk_context;

/* Where the system places a program, its libraries and what they allocate,
   at an offset that differs from one start to the next: below it nothing
   can be mapped, and above it what is free differs. */
#define VLK_HOST_START 0x100000000ULL
#define VLK_HOST_END 0x300000000ULL

static uint64_t vlk_pc(vlk_context *context) { return context->uc_mcontext->__ss.__pc; }
static uint64_t vlk_sp(vlk_context *context) { return context->uc_mcontext->__ss.__sp; }
static uint64_t vlk_integer_argument(vlk_context *context, int index) {
    return context->uc_mcontext->__ss.__x[index];
}
static uint64_t vlk_float_argument(vlk_context *context, int index) {
    return (uint64_t)context->uc_mcontext->__ns.__v[index];
}
/* Arguments past the registers, and every argument after the named ones of a
   variadic call, start at the stack pointer. */
static const uint64_t *vlk_stack_arguments(vlk_context *context) {
    return (const uint64_t *)vlk_sp(context);
}
static void vlk_return(vlk_context *context, const uint64_t integers[2], const uint64_t floats[2]) {
    context->uc_mcontext->__ss.__x[0] = integers[0];
    context->uc_mcontext->__ss.__x[1] = integers[1];
    context->uc_mcontext->__ns.__v[0] = floats[0];
    context->uc_mcontext->__ns.__v[1] = floats[1];
    context->uc_mcontext->__ss.__pc = context->uc_mcontext->__ss.__lr;
}
