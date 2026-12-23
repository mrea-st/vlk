#!/bin/sh
# Build tests/cases/c for each further target into tests/fixtures/DIRECTORY,
# or only for the directories named: make_target_fixtures.sh [DIRECTORY...]
set -eu
cd "$(dirname "$0")/../.."
. tests/scripts/case_sources.sh
wanted=" $* "

wants() {
    case "$wanted" in
    "  " | *" $1 "*) true ;;
    *) false ;;
    esac
}

compile() {
    clang $target -fno-inline "-ffile-prefix-map=$PWD=." "$@"
}

finish() {
    if grep -rl "$PWD" "$out"; then
        echo "a local path is left in the fixtures" >&2
        exit 1
    fi
    {
        clang --version | head -1
        "$1" --version | head -1
    } > "$out/toolchain.txt"
}

# DIRECTORY EMULATION OBJECTS FLAGS: linked images with debug information at
# -O0 and -O2, the second also without it; OBJECTS as relocatable files; and
# a stripped library that calls into others.
elf() {
    wants "$1" || return 0
    out=tests/fixtures/$1 emulation=$2 objects=$3 target=$4
    mkdir -p "$out"
    for source in $(portable_cases); do
        base="$out/$(basename "$source" .c)"
        for level in O0 O2; do
            compile "-$level" -g -c "$source" -o "$base.o"
            ld.lld -m "$emulation" --entry=0 --unresolved-symbols=ignore-all -o "$base.$level.elf" "$base.o"
            rm "$base.o"
        done
        llvm-strip --strip-debug "$base.O2.elf" -o "$base.O2.nodebug.elf"
    done
    for name in $objects; do
        compile -O2 -c "$PWD/tests/cases/c/$name.c" -o "$out/$name.O2.o"
    done
    compile -O2 -fPIC -c "$PWD/tests/cases/riscv64/imports.c" -o "$out/imports.o"
    ld.lld -m "$emulation" -shared -o "$out/imports.O2.stripped.so" "$out/imports.o"
    llvm-strip --strip-all "$out/imports.O2.stripped.so"
    rm "$out/imports.o"
    finish ld.lld
}

wasm() {
    wants wasm || return 0
    out=tests/fixtures/wasm target=--target=wasm32
    link="wasm-ld --no-entry --export-all --allow-undefined"
    mkdir -p "$out"
    for source in $(portable_cases); do
        base="$out/$(basename "$source" .c)"
        for level in O0 O2; do
            compile "-$level" -g -c "$source" -o "$base.o"
            $link -o "$base.$level.wasm" "$base.o"
            rm "$base.o"
        done
        compile -O2 -c "$source" -o "$base.o"
        $link --strip-all -o "$base.O2.stripped.wasm" "$base.o"
        rm "$base.o"
    done
    finish wasm-ld
}

# -mmadd4 names the upstream default, which Debian's clang turns off.
mips32="-march=mips32r2 -mhard-float -mmadd4"
mips64="-march=mips64r2 -mabi=64 -mhard-float -mmadd4"
mips32r6="-march=mips32r6 -mhard-float"
mips64r6="-march=mips64r6 -mabi=64 -mhard-float"
elf mips32 elf32ltsmip "calls memory" "--target=mipsel-linux-gnu $mips32"
elf mips32be elf32btsmip "calls memory" "--target=mips-linux-gnu $mips32"
elf mips64 elf64ltsmip "calls memory" "--target=mips64el-linux-gnuabi64 $mips64"
elf mips64be elf64btsmip "calls memory" "--target=mips64-linux-gnuabi64 $mips64"
elf mips32r6 elf32ltsmip "calls memory" "--target=mipsisa32r6el-linux-gnu $mips32r6"
elf mips32r6be elf32btsmip "calls memory" "--target=mipsisa32r6-linux-gnu $mips32r6"
elf mips64r6 elf64ltsmip "calls memory" "--target=mipsisa64r6el-linux-gnuabi64 $mips64r6"
elf mips64r6be elf64btsmip "calls memory" "--target=mipsisa64r6-linux-gnuabi64 $mips64r6"
elf i386 elf_i386 "calls memory" "--target=i686-linux-gnu"
elf powerpc elf32ppc "calls memory" "--target=powerpc-linux-gnu -mhard-float"
elf powerpc64 elf64lppc "calls memory" "--target=powerpc64le-linux-gnu"
elf riscv32 elf32lriscv calls "--target=riscv32-linux-gnu -march=rv32gc -mabi=ilp32d"
elf riscv64 elf64lriscv calls "--target=riscv64-linux-gnu -march=rv64gc"
wasm
