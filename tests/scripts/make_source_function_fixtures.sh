#!/bin/sh
set -eu
out=tests/data/source_functions
mkdir -p "$out" target
for arch in x86_64 aarch64 riscv64 mips64 powerpc64 i386 arm32 riscv32 mips32 mips32be powerpc; do
    case "$arch" in
        x86_64) emulation=elf_x86_64 flags="--target=x86_64-linux-gnu" ;;
        aarch64) emulation=aarch64elf flags="--target=aarch64-linux-gnu" ;;
        riscv64) emulation=elf64lriscv flags="--target=riscv64-linux-gnu -march=rv64gc" ;;
        mips64) emulation=elf64ltsmip flags="--target=mips64el-linux-gnuabi64 -march=mips64r2" ;;
        powerpc64) emulation=elf64lppc flags="--target=powerpc64le-linux-gnu" ;;
        i386) emulation=elf_i386 flags="--target=i686-linux-gnu" ;;
        # The Cortex-A15 divides in one instruction, not in a runtime function.
        arm32) emulation=armelf_linux_eabi flags="--target=armv7-linux-gnueabihf -mcpu=cortex-a15" ;;
        riscv32) emulation=elf32lriscv flags="--target=riscv32-linux-gnu -march=rv32gc -mabi=ilp32d" ;;
        mips32) emulation=elf32ltsmip flags="--target=mipsel-linux-gnu -march=mips32r2" ;;
        mips32be) emulation=elf32btsmip flags="--target=mips-linux-gnu -march=mips32r2" ;;
        powerpc) emulation=elf32ppclinux flags="--target=powerpc-linux-gnu" ;;
    esac
    for level in 0 2; do
        object="target/source_functions.$arch.O$level.o"
        # shellcheck disable=SC2086
        clang $flags -O"$level" -fno-inline -fno-stack-protector \
            -fPIC -c tests/cases/source_functions/functions.c -o "$object"
        ld.lld -m "$emulation" -shared -o "$out/$arch.O$level.so" "$object"
    done
done
clang --version | head -1 > "$out/clang.txt"
