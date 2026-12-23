/* Runs x86-64 instruction sequences on a processor with AVX-512 for the
 * lifter's differential test.
 *
 * Standard input holds records of a 32-bit code length, the code, sixteen
 * 64-bit registers in encoding order, the flags, zmm0 to zmm31 as eight
 * 64-bit slots each, lowest first, k0 to k7, and the memory at BUFFER. For
 * each record the code runs from that state (rsp and r15 excepted, which the harness keeps), and
 * standard output receives the same state after it, then a byte: zero, or
 * the signal the code raised. */

#include <setjmp.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/mman.h>

typedef struct {
    uint64_t registers[16];
    uint64_t flags;
    uint64_t vectors[32][8];
    uint64_t masks[8];
    uint64_t memory[24];
} State;

#define BUFFER ((void *)0x600000000000)

void vlk_enter(State *state, void *code);

__asm__(".intel_syntax noprefix\n"
        ".globl vlk_enter\nvlk_enter:\n"
        "push rbx\npush rbp\npush r12\npush r13\npush r14\npush r15\n"
        "mov r15, rdi\n"
        "push rsi\n"
        "push qword ptr [r15 + 128]\npopfq\n"
        "vmovdqu64 zmm0, [r15 + 136]\n"
        "vmovdqu64 zmm1, [r15 + 200]\n"
        "vmovdqu64 zmm2, [r15 + 264]\n"
        "vmovdqu64 zmm3, [r15 + 328]\n"
        "vmovdqu64 zmm4, [r15 + 392]\n"
        "vmovdqu64 zmm5, [r15 + 456]\n"
        "vmovdqu64 zmm6, [r15 + 520]\n"
        "vmovdqu64 zmm7, [r15 + 584]\n"
        "vmovdqu64 zmm8, [r15 + 648]\n"
        "vmovdqu64 zmm9, [r15 + 712]\n"
        "vmovdqu64 zmm10, [r15 + 776]\n"
        "vmovdqu64 zmm11, [r15 + 840]\n"
        "vmovdqu64 zmm12, [r15 + 904]\n"
        "vmovdqu64 zmm13, [r15 + 968]\n"
        "vmovdqu64 zmm14, [r15 + 1032]\n"
        "vmovdqu64 zmm15, [r15 + 1096]\n"
        "vmovdqu64 zmm16, [r15 + 1160]\n"
        "vmovdqu64 zmm17, [r15 + 1224]\n"
        "vmovdqu64 zmm18, [r15 + 1288]\n"
        "vmovdqu64 zmm19, [r15 + 1352]\n"
        "vmovdqu64 zmm20, [r15 + 1416]\n"
        "vmovdqu64 zmm21, [r15 + 1480]\n"
        "vmovdqu64 zmm22, [r15 + 1544]\n"
        "vmovdqu64 zmm23, [r15 + 1608]\n"
        "vmovdqu64 zmm24, [r15 + 1672]\n"
        "vmovdqu64 zmm25, [r15 + 1736]\n"
        "vmovdqu64 zmm26, [r15 + 1800]\n"
        "vmovdqu64 zmm27, [r15 + 1864]\n"
        "vmovdqu64 zmm28, [r15 + 1928]\n"
        "vmovdqu64 zmm29, [r15 + 1992]\n"
        "vmovdqu64 zmm30, [r15 + 2056]\n"
        "vmovdqu64 zmm31, [r15 + 2120]\n"
        "kmovq k0, [r15 + 2184]\n"
        "kmovq k1, [r15 + 2192]\n"
        "kmovq k2, [r15 + 2200]\n"
        "kmovq k3, [r15 + 2208]\n"
        "kmovq k4, [r15 + 2216]\n"
        "kmovq k5, [r15 + 2224]\n"
        "kmovq k6, [r15 + 2232]\n"
        "kmovq k7, [r15 + 2240]\n"
        "mov rax, [r15 + 0]\nmov rcx, [r15 + 8]\nmov rdx, [r15 + 16]\n"
        "mov rbx, [r15 + 24]\nmov rbp, [r15 + 40]\nmov rsi, [r15 + 48]\n"
        "mov rdi, [r15 + 56]\nmov r8, [r15 + 64]\nmov r9, [r15 + 72]\n"
        "mov r10, [r15 + 80]\nmov r11, [r15 + 88]\nmov r12, [r15 + 96]\n"
        "mov r13, [r15 + 104]\nmov r14, [r15 + 112]\n"
        "call qword ptr [rsp]\n"
        "mov [r15 + 0], rax\nmov [r15 + 8], rcx\nmov [r15 + 16], rdx\n"
        "mov [r15 + 24], rbx\nmov [r15 + 40], rbp\nmov [r15 + 48], rsi\n"
        "mov [r15 + 56], rdi\nmov [r15 + 64], r8\nmov [r15 + 72], r9\n"
        "mov [r15 + 80], r10\nmov [r15 + 88], r11\nmov [r15 + 96], r12\n"
        "mov [r15 + 104], r13\nmov [r15 + 112], r14\n"
        "pushfq\npop qword ptr [r15 + 128]\n"
        "cld\n"
        "vmovdqu64 [r15 + 136], zmm0\n"
        "vmovdqu64 [r15 + 200], zmm1\n"
        "vmovdqu64 [r15 + 264], zmm2\n"
        "vmovdqu64 [r15 + 328], zmm3\n"
        "vmovdqu64 [r15 + 392], zmm4\n"
        "vmovdqu64 [r15 + 456], zmm5\n"
        "vmovdqu64 [r15 + 520], zmm6\n"
        "vmovdqu64 [r15 + 584], zmm7\n"
        "vmovdqu64 [r15 + 648], zmm8\n"
        "vmovdqu64 [r15 + 712], zmm9\n"
        "vmovdqu64 [r15 + 776], zmm10\n"
        "vmovdqu64 [r15 + 840], zmm11\n"
        "vmovdqu64 [r15 + 904], zmm12\n"
        "vmovdqu64 [r15 + 968], zmm13\n"
        "vmovdqu64 [r15 + 1032], zmm14\n"
        "vmovdqu64 [r15 + 1096], zmm15\n"
        "vmovdqu64 [r15 + 1160], zmm16\n"
        "vmovdqu64 [r15 + 1224], zmm17\n"
        "vmovdqu64 [r15 + 1288], zmm18\n"
        "vmovdqu64 [r15 + 1352], zmm19\n"
        "vmovdqu64 [r15 + 1416], zmm20\n"
        "vmovdqu64 [r15 + 1480], zmm21\n"
        "vmovdqu64 [r15 + 1544], zmm22\n"
        "vmovdqu64 [r15 + 1608], zmm23\n"
        "vmovdqu64 [r15 + 1672], zmm24\n"
        "vmovdqu64 [r15 + 1736], zmm25\n"
        "vmovdqu64 [r15 + 1800], zmm26\n"
        "vmovdqu64 [r15 + 1864], zmm27\n"
        "vmovdqu64 [r15 + 1928], zmm28\n"
        "vmovdqu64 [r15 + 1992], zmm29\n"
        "vmovdqu64 [r15 + 2056], zmm30\n"
        "vmovdqu64 [r15 + 2120], zmm31\n"
        "kmovq [r15 + 2184], k0\n"
        "kmovq [r15 + 2192], k1\n"
        "kmovq [r15 + 2200], k2\n"
        "kmovq [r15 + 2208], k3\n"
        "kmovq [r15 + 2216], k4\n"
        "kmovq [r15 + 2224], k5\n"
        "kmovq [r15 + 2232], k6\n"
        "kmovq [r15 + 2240], k7\n"
        "vzeroupper\n"
        "add rsp, 8\n"
        "pop r15\npop r14\npop r13\npop r12\npop rbp\npop rbx\n"
        "ret\n"
        ".att_syntax\n");

static sigjmp_buf recovery;

static void on_fault(int signal) { siglongjmp(recovery, signal); }

int main(void) {
    const size_t size = 1 << 16;
    unsigned char *page = mmap(NULL, size, PROT_READ | PROT_WRITE | PROT_EXEC,
                               MAP_PRIVATE | MAP_ANON, -1, 0);
    if (page == MAP_FAILED) {
        perror("mmap");
        return 1;
    }
    if (mmap(BUFFER, size, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON | MAP_FIXED, -1,
             0) != BUFFER) {
        perror("mmap buffer");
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
    uint32_t length;
    while (fread(&length, sizeof length, 1, stdin) == 1) {
        State state;
        if (length + 1 > size || fread(page, 1, length, stdin) != length ||
            fread(&state, sizeof state, 1, stdin) != 1) {
            return 1;
        }
        page[length] = 0xc3;
        volatile State result = state;
        unsigned char status = (unsigned char)sigsetjmp(recovery, 1);
        if (status == 0) {
            State running = state;
            memcpy(BUFFER, state.memory, sizeof state.memory);
            vlk_enter(&running, page);
            memcpy(running.memory, BUFFER, sizeof running.memory);
            result = running;
        }
        State out = result;
        fwrite(&out, sizeof out, 1, stdout);
        fwrite(&status, 1, 1, stdout);
    }
    return 0;
}
