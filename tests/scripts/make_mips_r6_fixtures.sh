#!/bin/sh
set -eu
ROOT=$(CDPATH= cd -- "$(dirname -- "$0")/../.." && pwd)
# Release 6 code for MIPS32 and MIPS64, in both byte orders.
build() {
    target=$1 flags=$2 emulation=$3 out=$4
    mkdir -p "$out"
    for source in "$ROOT"/tests/cases/c/*.c; do
        name=$(basename "$source" .c)
        case "$name" in pe64 | shared_pointers | crt_windows | type_library*) continue ;; esac
        for optimization in O0 O2; do
            base="$out/$name.$optimization"
            clang "--target=$target" $flags "-$optimization" -g -fno-inline "-ffile-prefix-map=$ROOT=." -c "$source" -o "$base.o"
            ld.lld -m "$emulation" --entry=0 --unresolved-symbols=ignore-all -o "$base.elf" "$base.o"
            rm "$base.o"
        done
        llvm-strip --strip-debug "$out/$name.O2.elf" -o "$out/$name.O2.nodebug.elf"
    done
    for name in calls memory; do
        clang "--target=$target" $flags -O2 -fno-inline "-ffile-prefix-map=$ROOT=." -c "$ROOT/tests/cases/c/$name.c" -o "$out/$name.O2.o"
    done
    clang "--target=$target" $flags -O2 -fPIC -fno-inline -c "$ROOT/tests/cases/riscv64/imports.c" -o "$out/imports.o"
    ld.lld -m "$emulation" -shared -o "$out/imports.O2.stripped.so" "$out/imports.o"
    llvm-strip --strip-all "$out/imports.O2.stripped.so"
    rm "$out/imports.o"
    if grep -rl "$ROOT" "$out"; then
        echo "a local path is left in the fixtures" >&2
        exit 1
    fi
}
FLAGS32="-march=mips32r6 -mhard-float"
FLAGS64="-march=mips64r6 -mabi=64 -mhard-float"
build mipsisa32r6el-linux-gnu "$FLAGS32" elf32ltsmip "$ROOT/tests/fixtures/mips32r6"
build mipsisa32r6-linux-gnu "$FLAGS32" elf32btsmip "$ROOT/tests/fixtures/mips32r6be"
build mipsisa64r6el-linux-gnuabi64 "$FLAGS64" elf64ltsmip "$ROOT/tests/fixtures/mips64r6"
build mipsisa64r6-linux-gnuabi64 "$FLAGS64" elf64btsmip "$ROOT/tests/fixtures/mips64r6be"
clang --version | head -1 > "$ROOT/tests/fixtures/mips32r6/toolchain.txt"
ld.lld --version | head -1 >> "$ROOT/tests/fixtures/mips32r6/toolchain.txt"
