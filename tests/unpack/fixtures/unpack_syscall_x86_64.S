// Makes its packed page writable through the C library's syscall function.
.text
.globl _start
.type _start,@function
_start:
    andq $-16, %rsp
    movl $10, %edi
    leaq target(%rip), %rsi
    andq $-4096, %rsi
    movl $4096, %edx
    movl $7, %ecx
    call syscall@PLT
    testl %eax, %eax
    jne 2f
    leaq target(%rip), %rsi
    movl $6, %ecx
1:
    xorb $0x5a, (%rsi)
    incq %rsi
    decl %ecx
    jnz 1b
    jmp target
2:
    ud2
.size _start, .-_start

.balign 4096
.globl target
.type target,@function
target:
    .byte 0xb8^0x5a, 42^0x5a, 0x5a, 0x5a, 0x5a, 0xc3^0x5a
.size target, .-target
