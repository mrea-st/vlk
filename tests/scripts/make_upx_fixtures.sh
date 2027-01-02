#!/usr/bin/env bash
set -euo pipefail
out=${1:?output directory required}
mkdir -p "$out"
source_dir=$(cd "$(dirname "$0")/../data" && pwd)
for arch in x86_64 i386 aarch64 arm; do
    case "$arch" in
        x86_64) target=x86_64-linux-gnu;;
        i386) target=i686-linux-gnu;;
        aarch64) target=aarch64-linux-gnu;;
        arm) target=armv7-linux-gnueabi;;
    esac
    clang -target "$target" -c "$source_dir/upx_branch_tail.S" -o "$out/tail.o"
    clang -target "$target" -O1 -fno-stack-protector -fno-builtin -fno-pic -fno-pie \
        -nostdlib -static -fuse-ld=lld -Wl,-e,start -Wl,--build-id=none \
        "$source_dir/upx.c" "$out/tail.o" -o "$out/$arch.elf"
    for method in nrv2b nrv2d nrv2e lzma; do
        UPX= upx -qq --force-overwrite --"$method" -o "$out/$arch.$method.elf" "$out/$arch.elf"
        UPX= upx -qq -d --force-overwrite -o "$out/reference.elf" "$out/$arch.$method.elf"
        cmp "$out/$arch.elf" "$out/reference.elf"
    done
done
rm "$out/reference.elf" "$out/tail.o"
cat > "$out/sample.def" <<'DEF'
LIBRARY sample.dll
EXPORTS
alpha
beta @7 NONAME
DEF
for arch in x86_64 i386; do
    case "$arch" in x86_64) machine=x64; target=x86_64;; i386) machine=x86; target=i686;; esac
    lld-link /lib /def:"$out/sample.def" /machine:"$machine" /out:"$out/sample.lib"
    printf 'LIBRARY helper.dll\nEXPORTS\ncombine\n' > "$out/helper.def"
    lld-link /lib /def:"$out/helper.def" /machine:"$machine" /out:"$out/helper.lib"
    clang -target "$target-pc-windows-msvc" -O1 -fno-stack-protector -fno-builtin \
        -c "$source_dir/upx_pe.c" -o "$out/program.obj"
    lld-link /nodefaultlib /entry:entry /subsystem:console /export:add3 /Brepro \
        /out:"$out/$arch.exe" "$out/program.obj" "$out/sample.lib" "$out/helper.lib"
    for method in nrv2b nrv2d nrv2e lzma; do
        for filter in 0 26 46 49; do
            UPX= upx -qq --force-overwrite --strip-relocs=0 --filter="0x$filter" --"$method" \
                -o "$out/$arch.$method.filter$filter.exe" "$out/$arch.exe"
            UPX= upx -qq -d --force-overwrite -o "$out/reference.exe" "$out/$arch.$method.filter$filter.exe"
            cp "$out/reference.exe" "$out/$arch.reference.exe"
        done
    done
done

for filter in 11 12 13 14 15 16 24 25; do
    UPX= upx -qq --force-overwrite --strip-relocs=0 --filter="0x$filter" --nrv2b \
        -o "$out/i386.nrv2b.filter$filter.exe" "$out/i386.exe"
done

# A relocation of 16 bits, which the built-in decoder leaves to upx. Its entry, which is the
# first of the table, gets the type 1 in place of 3.
cp "$out/i386.exe" "$out/program.exe"
entry=$(($(wc -c < "$out/program.exe") - 512 + 9))
type=$(od -An -tu1 -j"$entry" -N1 "$out/program.exe")
printf "\\$(printf %03o $((type - 32)))" |
    dd of="$out/program.exe" bs=1 seek="$entry" conv=notrunc status=none
UPX= upx -qq --force-overwrite --strip-relocs=0 --nrv2b -o "$out/i386.half.exe" "$out/program.exe"
rm "$out/program.exe"

# Every other machine, a position-independent program with notes, and a library. The last two
# have more bytes after the file.
common=(-O1 -fno-stack-protector -fno-builtin -nostdlib -fuse-ld=lld)
for arch in powerpc powerpc64 powerpc64le mips mipsel riscv64 armeb; do
    clang -target "$arch-linux-gnu" "${common[@]}" -fno-pic -fno-pie -static -Wl,-e,start \
        -Wl,--build-id=none "$source_dir/upx_library.c" -o "$out/$arch.elf"
done
clang -target x86_64-linux-gnu "${common[@]}" -fPIE -pie -Wl,-e,start -Wl,--build-id=sha1 \
    "$source_dir/upx_library.c" -o "$out/pie.elf"
clang -target i686-linux-gnu "${common[@]}" -fPIC -shared -Wl,-init=start -Wl,--build-id=sha1 \
    "$source_dir/upx.c" -o "$out/library.elf"
for name in pie library; do printf 'what follows the file' >> "$out/$name.elf"; done
for name in powerpc powerpc64 powerpc64le mips mipsel riscv64 armeb pie library; do
    for method in nrv2e lzma; do
        UPX= upx -qq --force-overwrite --"$method" -o "$out/$name.$method.elf" "$out/$name.elf"
    done
done

# Windows libraries with resources, thread-local data, a load configuration and more bytes after
# the file. Their import names are in a section of their own.
picture() { printf '\050\0\0\0\001\0\0\0\002\0\0\0\001\0\040\0%024d\0\0\0\0\0\0\0\0' "$1"; }
icon() {
    printf '\0\0\001\0\002\0\001\001\0\0\001\0\040\0\060\0\0\0\046\0\0\0'
    printf '\001\001\0\0\001\0\040\0\060\0\0\0\126\0\0\0'
    picture "$1"
    picture "$2"
}
icon 1 2 > "$out/first.ico"
icon 3 4 > "$out/second.ico"
cat > "$out/library.rc" <<'RC'
1 ICON "first.ico"
2 ICON "second.ico"
1 VERSIONINFO
FILEVERSION 1,2,3,4
BEGIN
    BLOCK "StringFileInfo" { BLOCK "040904b0" { VALUE "ProductName", "sample" } }
END
STRINGTABLE { 1 "the first string of the table" }
named RCDATA { "data of a resource that has a name, and is packed with the program" }
RC
llvm-rc /fo "$out/library.res" "$out/library.rc"
for arch in x86_64 i386; do
    case "$arch" in x86_64) machine=x64; target=x86_64;; i386) machine=x86; target=i686;; esac
    lld-link /lib /def:"$out/sample.def" /machine:"$machine" /out:"$out/sample.lib"
    clang -target "$target-pc-windows-msvc" -O1 -fno-stack-protector -fno-builtin \
        -c "$source_dir/upx_library.c" -o "$out/program.obj"
    lld-link /nodefaultlib /dll /entry:entry /export:all /export:mix /export:outside=sample.alpha \
        /Brepro /merge:.idata=.idata /out:"$out/library.$arch.dll" \
        "$out/program.obj" "$out/sample.lib" "$out/library.res"
    printf 'what follows the file' >> "$out/library.$arch.dll"
    for icons in 1 2; do
        UPX= upx -qq --force-overwrite --nrv2e --compress-icons="$icons" --compress-exports=0 \
            -o "$out/library.$arch.icons$icons.dll" "$out/library.$arch.dll"
        UPX= upx -qq -d --force-overwrite -o "$out/library.$arch.reference.dll" \
            "$out/library.$arch.icons$icons.dll"
    done
    rm "$out/library.$arch.dll" "$out/library.$arch.lib"
done
rm "$out/first.ico" "$out/second.ico" "$out/library.rc" "$out/library.res"
rm "$out/helper.def" "$out/helper.lib" "$out/sample.def" "$out/sample.lib" "$out/program.obj" "$out/reference.exe"
for file in "$out/"*.exp "$out/"x86_64.lib "$out/"i386.lib; do
    if [ -f "$file" ]; then rm "$file"; fi
done
