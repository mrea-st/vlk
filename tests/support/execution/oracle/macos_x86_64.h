/* Register access in a signal context: macOS on x86-64. */
#include <stdint.h>
#include <string.h>
#include <sys/ucontext.h>

typedef ucontext_t vlk_context;

/* Where the system places a program, its libraries and what they allocate,
   at an offset that differs from one start to the next: below it nothing
   can be mapped, and above it what is free differs. */
#define VLK_HOST_START 0x100000000ULL
#define VLK_HOST_END 0x300000000ULL

static uint64_t vlk_pc(vlk_context *context) { return context->uc_mcontext->__ss.__rip; }
static uint64_t vlk_sp(vlk_context *context) { return context->uc_mcontext->__ss.__rsp; }
static uint64_t vlk_integer_argument(vlk_context *context, int index) {
    const struct __darwin_x86_thread_state64 *state = &context->uc_mcontext->__ss;
    const uint64_t registers[] = {state->__rdi, state->__rsi, state->__rdx,
                                  state->__rcx, state->__r8, state->__r9};
    return index < 6 ? registers[index] : 0;
}
static uint64_t vlk_float_argument(vlk_context *context, int index) {
    uint64_t value;
    memcpy(&value, (&context->uc_mcontext->__fs.__fpu_xmm0)[index].__xmm_reg, 8);
    return value;
}
static const uint64_t *vlk_stack_arguments(vlk_context *context) {
    return (const uint64_t *)vlk_sp(context) + 1;
}
static void vlk_return(vlk_context *context, const uint64_t integers[2], const uint64_t floats[2]) {
    struct __darwin_x86_thread_state64 *state = &context->uc_mcontext->__ss;
    state->__rax = integers[0];
    state->__rdx = integers[1];
    for (int index = 0; index < 2; index++) {
        char *lanes = (&context->uc_mcontext->__fs.__fpu_xmm0)[index].__xmm_reg;
        memset(lanes, 0, 16);
        memcpy(lanes, &floats[index], 8);
    }
    state->__rip = *(uint64_t *)state->__rsp;
    state->__rsp += 8;
}
