#!/bin/sh
# Objects whose relocations no linker has applied.
set -eu
cd "$(dirname "$0")/../.."
OUT=tests/fixtures/object_relocations
mkdir -p "$OUT"
build() {
    name=$1 target=$2
    shift 2
    clang "--target=$target" "$@" -ffreestanding -c "tests/cases/object_relocations/${name%%.*}.c" -o "$OUT/$name.o"
}
build sections.x86_64 x86_64-linux-gnu -O2
build sections.i386 i386-linux-gnu -O2
build sections.aarch64 aarch64-linux-gnu -O2
build sections.arm armv7a-linux-gnueabihf -O2
build sections.thumb thumbv7m-none-eabi -O2
build sections.riscv32 riscv32-linux-gnu -O2
build sections.riscv64 riscv64-linux-gnu -O2
build sections.mips mips-linux-gnu -O2
build sections.mips.absolute mips-linux-gnu -O2 -fno-pic -mno-abicalls
build sections.mips64el mips64el-linux-gnuabi64 -O2
build sections.powerpc powerpc-linux-gnu -O2
build sections.powerpc64le powerpc64le-linux-gnu -O2
build references.armv7.arm armv7-apple-ios9 -marm -O1
build references.armv7.thumb armv7-apple-ios9 -mthumb -O1
build references.armv7k armv7k-apple-watchos3 -mthumb -O1
clang --version | head -1 > "$OUT/toolchain.txt"
