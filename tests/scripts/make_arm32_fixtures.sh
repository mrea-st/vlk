#!/bin/sh
set -eu
ROOT=$(CDPATH= cd -- "$(dirname -- "$0")/../.." && pwd)
OUT="$ROOT/tests/fixtures/arm32"
mkdir -p "$OUT"
for source in "$ROOT"/tests/cases/c/*.c; do
    name=$(basename "$source" .c)
    case "$name" in pe64 | shared_pointers | crt_windows | frame_bounds | instruction_addresses | type_library*) continue ;; esac
    for mode in arm thumb; do
        # Debian's clang defaults to VFPv3-D16 without NEON; name the upstream default.
        target=armv7a-linux-gnueabihf fpu=-mfpu=neon
        [ "$mode" = arm ] || { target=thumbv7m-none-eabi; fpu=; }
        for optimization in O0 O2; do
            base="$OUT/$name.$mode.$optimization"
            clang "--target=$target" $fpu "-$optimization" -g -fno-inline "-ffile-prefix-map=$ROOT=." -c "$source" -o "$base.o"
            ld.lld -m armelf --entry=0 --unresolved-symbols=ignore-all -o "$base.elf" "$base.o"
            rm "$base.o"
        done
    done
done
# Loops the compiler vectorizes, in A32 and T32. Fast-math lets the float loops use Advanced
# SIMD too, whose arithmetic flushes subnormals to zero.
vectors() {
    for source in "$ROOT"/tests/cases/arm32/*.c; do
        name=$(basename "$source" .c)
        # The intrinsics files need no C library. Those of neon_float need VFPv4, and its edge
        # values IEEE arithmetic.
        intrinsics="-ffreestanding -ffile-prefix-map=$(clang -print-resource-dir)=clang"
        case "$name" in
        neon_float) flags="-mfpu=neon-vfpv4 $intrinsics" ;;
        neon_*) flags="-mfpu=neon $intrinsics" ;;
        *) flags="-mfpu=neon -ffast-math" ;;
        esac
        for mode in arm thumb; do
            base="$2/$name.$mode.O2"
            thumb=
            [ "$mode" = arm ] || thumb=-mthumb
            clang "--target=arm$1v7a-linux-gnueabihf" $thumb $flags -O2 -g -fno-inline "-ffile-prefix-map=$ROOT=." -c "$source" -o "$base.o"
            ld.lld -m "armelf$3" $4 --entry=0 --unresolved-symbols=ignore-all -o "$base.elf" "$base.o"
            rm "$base.o"
        done
    done
}
vectors "" "$OUT" "" ""
mkdir -p "$ROOT/tests/raw_fixtures"
for mode in arm thumb; do
    llvm-strip --strip-debug "$OUT/l0_arith.$mode.O2.elf" -o "$ROOT/tests/raw_fixtures/l0_arith.$mode.O2.nodebug.elf"
    llvm-strip --strip-all "$OUT/calls.$mode.O2.elf" -o "$ROOT/tests/raw_fixtures/calls.$mode.O2.stripped.elf"
    # Without the exception index only the code shows where functions start.
    llvm-objcopy --strip-all --remove-section .ARM.exidx "$OUT/vectors.$mode.O2.elf" "$ROOT/tests/raw_fixtures/vectors.$mode.O2.bare.elf"
done
# An M-profile image whose vector table opens its code, with and without its symbols.
firmware="$ROOT/tests/raw_fixtures/firmware.cortex-m.O2"
clang --target=thumbv7m-none-eabi -O2 -mno-movt -fno-inline -ffreestanding -c "$ROOT/tests/cases/cortex_m/firmware.c" -o "$firmware.o"
ld.lld -n -T "$ROOT/tests/cases/cortex_m/firmware.ld" --entry=reset_handler -o "$firmware.elf" "$firmware.o"
rm "$firmware.o"
llvm-objcopy --remove-section .comment "$firmware.elf"
llvm-objcopy --strip-all --remove-section .ARM.exidx "$firmware.elf" "$firmware.stripped.elf"
# Windows on ARM and 32-bit iOS run Thumb code. The Mach-O link needs a linker that still
# takes -arch armv7, such as the one in the macOS command line tools.
for optimization in O0 O2; do
    base="$OUT/calls.windows.$optimization"
    clang --target=thumbv7-windows-msvc "-$optimization" -fno-inline -c "$ROOT/tests/cases/c/calls.c" -o "$base.obj"
    exports=$(llvm-nm --defined-only "$base.obj" | awk '$2 == "T" { printf " /export:%s", $3 }')
    # shellcheck disable=SC2086
    lld-link /nologo /machine:arm /dll /noentry /force:unresolved $exports "/out:$base.dll" "$base.obj" >/dev/null
    if [ "$optimization" = O2 ]; then
        # Without exports only the exception directory names the functions; each bare image
        # sits beside an exported one from the same object.
        raw="$ROOT/tests/raw_fixtures/calls.windows"
        cp "$base.dll" "$raw.O2.dll"
        lld-link /nologo /machine:arm /dll /noentry /force:unresolved "/out:$raw.O2.bare.dll" "$base.obj" >/dev/null
        clang --target=aarch64-windows-msvc -O2 -fno-inline -c "$ROOT/tests/cases/c/calls.c" -o "$base.arm64.obj"
        # shellcheck disable=SC2086
        lld-link /nologo /machine:arm64 /dll /noentry /force:unresolved $exports "/out:$raw.arm64.O2.dll" "$base.arm64.obj" >/dev/null
        lld-link /nologo /machine:arm64 /dll /noentry /force:unresolved "/out:$raw.arm64.O2.bare.dll" "$base.arm64.obj" >/dev/null
        rm -f "$base.arm64.obj" "$raw.O2.bare.lib" "$raw.arm64.O2.lib" "$raw.arm64.O2.bare.lib"
    fi
    rm -f "$base.obj" "$base.lib"
    if command -v ld >/dev/null && ld -v 2>&1 | grep -q PROGRAM:ld; then
        base="$OUT/calls.ios.$optimization"
        clang --target=armv7-apple-ios9 "-$optimization" -fno-inline -c "$ROOT/tests/cases/c/calls.c" -o "$base.o"
        ld -arch armv7 -static -e _call_sum9 -o "$base.macho" "$base.o"
        rm "$base.o"
    fi
done
clang --version | head -1 > "$OUT/toolchain.txt"
ld.lld --version | head -1 >> "$OUT/toolchain.txt"
# The same with big-endian data. ARMv7 keeps instructions little-endian (BE8), which the linker
# arranges.
BIG="$ROOT/tests/fixtures/arm32be"
mkdir -p "$BIG"
for source in "$ROOT"/tests/cases/c/*.c; do
    name=$(basename "$source" .c)
    case "$name" in pe64 | shared_pointers | crt_windows | frame_bounds | instruction_addresses | type_library*) continue ;; esac
    for mode in arm thumb; do
        target=armebv7a-linux-gnueabihf fpu=-mfpu=neon
        [ "$mode" = arm ] || { target=thumbebv7m-none-eabi; fpu=; }
        for optimization in O0 O2; do
            base="$BIG/$name.$mode.$optimization"
            clang "--target=$target" $fpu "-$optimization" -g -fno-inline "-ffile-prefix-map=$ROOT=." -c "$source" -o "$base.o"
            ld.lld -m armelfb --be8 --entry=0 --unresolved-symbols=ignore-all -o "$base.elf" "$base.o"
            rm "$base.o"
        done
    done
done
vectors eb "$BIG" b --be8
for mode in arm thumb; do
    llvm-strip --strip-all "$BIG/calls.$mode.O2.elf" -o "$ROOT/tests/raw_fixtures/calls.$mode.O2.be.stripped.elf"
    llvm-objcopy --strip-all --remove-section .ARM.exidx "$BIG/vectors.$mode.O2.elf" "$ROOT/tests/raw_fixtures/vectors.$mode.O2.be.bare.elf"
done
if grep -rl "$ROOT" "$OUT" "$BIG"; then
    echo "a local path is left in the fixtures" >&2
    exit 1
fi
clang --version | head -1 > "$BIG/toolchain.txt"
ld.lld --version | head -1 >> "$BIG/toolchain.txt"
