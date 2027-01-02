/* Runs AArch64 instruction sequences for the lifter's differential test, on a Mac.
 *
 * Standard input holds records of a 32-bit code length, the code and a State.
 * For each record the code runs from that state (x18, x28, x29, x30 and sp
 * excepted, which the harness keeps), and standard output receives the same
 * state after it, then a byte: zero, or the signal the code raised.
 *
 * A length with its top bit set adds the contents of the buffer at BUFFER
 * after the state, which the code may read and write, and the output gives
 * them back after the state too. */

#include <libkern/OSCacheControl.h>
#include <pthread.h>
#include <setjmp.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/mman.h>

typedef struct {
    uint64_t registers[28];
    uint64_t flags;
    uint64_t padding;
    uint64_t vectors[16];
    uint64_t control;
    uint64_t status;
} State;

void vlk_enter(State *state, void *code);

__asm__(".globl _vlk_enter\n_vlk_enter:\n"
        "stp x29, x30, [sp, #-96]!\n"
        "stp x19, x20, [sp, #16]\nstp x21, x22, [sp, #32]\nstp x23, x24, [sp, #48]\n"
        "stp x25, x26, [sp, #64]\nstp x27, x28, [sp, #80]\n"
        "mov x28, x0\nmov x30, x1\n"
        "ldp q0, q1, [x28, #240]\nldp q2, q3, [x28, #272]\n"
        "ldp q4, q5, [x28, #304]\nldp q6, q7, [x28, #336]\n"
        "ldp x0, x1, [x28, #368]\nmsr fpcr, x0\nmsr fpsr, x1\n"
        "ldr x0, [x28, #224]\nmsr nzcv, x0\n"
        "ldp x0, x1, [x28]\nldp x2, x3, [x28, #16]\nldp x4, x5, [x28, #32]\n"
        "ldp x6, x7, [x28, #48]\nldp x8, x9, [x28, #64]\nldp x10, x11, [x28, #80]\n"
        "ldp x12, x13, [x28, #96]\nldp x14, x15, [x28, #112]\nldp x16, x17, [x28, #128]\n"
        "ldp x19, x20, [x28, #152]\nldp x21, x22, [x28, #168]\nldp x23, x24, [x28, #184]\n"
        "ldp x25, x26, [x28, #200]\nldr x27, [x28, #216]\n"
        "blr x30\n"
        "stp q0, q1, [x28, #240]\nstp q2, q3, [x28, #272]\n"
        "stp q4, q5, [x28, #304]\nstp q6, q7, [x28, #336]\n"
        "stp x0, x1, [x28]\nstp x2, x3, [x28, #16]\nstp x4, x5, [x28, #32]\n"
        "stp x6, x7, [x28, #48]\nstp x8, x9, [x28, #64]\nstp x10, x11, [x28, #80]\n"
        "stp x12, x13, [x28, #96]\nstp x14, x15, [x28, #112]\nstp x16, x17, [x28, #128]\n"
        "stp x19, x20, [x28, #152]\nstp x21, x22, [x28, #168]\nstp x23, x24, [x28, #184]\n"
        "stp x25, x26, [x28, #200]\nstr x27, [x28, #216]\n"
        "mrs x0, nzcv\nstr x0, [x28, #224]\n"
        "mrs x0, fpcr\nmrs x1, fpsr\nstp x0, x1, [x28, #368]\n"
        "msr fpcr, xzr\n"
        "ldp x19, x20, [sp, #16]\nldp x21, x22, [sp, #32]\nldp x23, x24, [sp, #48]\n"
        "ldp x25, x26, [sp, #64]\nldp x27, x28, [sp, #80]\n"
        "ldp x29, x30, [sp], #96\n"
        "ret\n");

#define BUFFER ((unsigned char *)0x500000000000)
#define BUFFER_SIZE 8192
#define WITH_MEMORY 0x80000000u
#define RET 0xd65f03c0u

static sigjmp_buf recovery;

static void on_fault(int signal) {
    __asm__ volatile("msr fpcr, xzr");
    siglongjmp(recovery, signal);
}

int main(void) {
    const size_t size = 1 << 14;
    unsigned char *page = mmap(NULL, size, PROT_READ | PROT_WRITE | PROT_EXEC,
                               MAP_PRIVATE | MAP_ANON | MAP_JIT, -1, 0);
    if (page == MAP_FAILED || mmap(BUFFER, BUFFER_SIZE, PROT_READ | PROT_WRITE,
                                   MAP_PRIVATE | MAP_ANON | MAP_FIXED, -1, 0) == MAP_FAILED) {
        perror("mmap");
        return 1;
    }
    int faults[] = {SIGILL, SIGFPE, SIGSEGV, SIGBUS, SIGTRAP};
    for (size_t i = 0; i < sizeof faults / sizeof *faults; i++) {
        struct sigaction action;
        memset(&action, 0, sizeof action);
        action.sa_handler = on_fault;
        sigemptyset(&action.sa_mask);
        sigaction(faults[i], &action, NULL);
    }
    static unsigned char code[1 << 14];
    const uint32_t ret = RET;
    uint32_t length;
    while (fread(&length, sizeof length, 1, stdin) == 1) {
        int memory = (length & WITH_MEMORY) != 0;
        length &= ~WITH_MEMORY;
        State state;
        if (length + sizeof ret > size || fread(code, 1, length, stdin) != length ||
            fread(&state, sizeof state, 1, stdin) != 1 ||
            (memory && fread(BUFFER, 1, BUFFER_SIZE, stdin) != BUFFER_SIZE)) {
            return 1;
        }
        memcpy(code + length, &ret, sizeof ret);
        pthread_jit_write_protect_np(0);
        memcpy(page, code, length + sizeof ret);
        pthread_jit_write_protect_np(1);
        sys_icache_invalidate(page, length + sizeof ret);
        unsigned char status = (unsigned char)sigsetjmp(recovery, 1);
        if (status == 0) {
            vlk_enter(&state, page);
        }
        fwrite(&state, sizeof state, 1, stdout);
        if (memory) {
            fwrite(BUFFER, 1, BUFFER_SIZE, stdout);
        }
        fwrite(&status, 1, 1, stdout);
        fflush(stdout);
    }
    return 0;
}
