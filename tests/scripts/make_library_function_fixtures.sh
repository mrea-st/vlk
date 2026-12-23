#!/bin/sh
# Build tests/cases/NAME/functions.c, copies of C library functions, into
# tests/data/NAME for NAME inline_functions or string_functions:
# make_library_function_fixtures.sh NAME [clang|gcc]...
set -eu
cd "$(dirname "$0")/../.."
name=$1
shift
[ "$#" -ne 0 ] || set -- clang gcc
case "$name" in
inline_functions) entry=fill13 ;;
string_functions) entry=length ;;
*) echo 'Expected inline_functions or string_functions.' >&2; exit 2 ;;
esac
out=tests/data/$name
mkdir -p "$out" target
object=target/$name.o
for compiler in "$@"; do
    for arch in x86_64 aarch64; do
        case "$arch" in
        x86_64) emulation=elf_x86_64 ;;
        aarch64) emulation=aarch64elf ;;
        esac
        case "$compiler" in
        clang) compile="clang --target=$arch-linux-gnu -fdebug-compilation-dir=." ;;
        gcc) compile=$arch-linux-gnu-gcc ;;
        *) echo 'Expected clang or gcc.' >&2; exit 2 ;;
        esac
        for level in 2 3; do
            for suffix in '' .debug; do
                debug=
                [ -z "$suffix" ] || debug=-gdwarf-4
                $compile "-O$level" -fno-builtin -fno-stack-protector $debug \
                    "-ffile-prefix-map=$PWD=." -c "tests/cases/$name/functions.c" -o "$object"
                ld.lld -m "$emulation" "--entry=$entry" \
                    -o "$out/$arch.$compiler.O$level$suffix.elf" "$object"
            done
        done
    done
    case "$compiler" in
    clang) clang --version | head -1 ;;
    gcc) for arch in x86_64 aarch64; do "$arch-linux-gnu-gcc" --version | head -1; done ;;
    esac > "$out/$compiler.txt"
done
