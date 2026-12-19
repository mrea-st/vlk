/* Register access in a signal context: macOS on AArch64. */
#include <stdint.h>
#include <string.h>
#include <sys/ucontext.h>

typedef ucontext_t vlk_context;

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
