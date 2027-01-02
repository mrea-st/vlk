# Raw bytes, archives and packed executables

vlk recognizes ELF, PE, Mach-O and WebAssembly files by their headers. This page covers code
without a recognized header, static libraries and ZIP files, dyld shared caches and kernel
collections, and UPX-packed executables. Other packed Linux ELF and Windows PE files can be
unpacked by bounded emulation; see [running loaded code](EMULATION.md).

## Headerless code

Specify the instruction set and load address explicitly:

```sh
vlk -D --raw-arch x86_64 --load-address 0x7000 code.bin 0x7000
```

`--raw-arch` accepts `x86_64`, `i386`, `aarch64`, `arm32` (A32), `thumb` (T32), `riscv32`
(RV32GC), `riscv64` (RV64GC), `mips32` and `mips64` (release 2), `powerpc` (32-bit PowerPC) and
`powerpc64` (64-bit PowerPC). MIPS release 6 code is read from ELF files only, whose header names
the release. The file must have no recognized object header. Its bytes occupy one readable,
executable region named `raw`, starting at `--load-address`. Repeat `--entry ADDRESS` to supply
function entries; without entries, the load address is the entry. Prologue discovery also runs.
ARM entries with bit zero set select Thumb. ARM, AArch64, RISC-V, MIPS and PowerPC load addresses
must be instruction-aligned, and a 32-bit mapping must fit the 32-bit address space.

The default byte order is little endian; `--raw-byte-order big` is accepted for `mips32`,
`mips64`, `powerpc` and `powerpc64`. 32-bit PowerPC code is always read big-endian.
Calling conventions are System V on x86-64, cdecl on i386, AAPCS64 on AArch64, AAPCS32 on
ARM32 and Thumb, ILP32D on RV32, LP64D on RV64, o32 on MIPS32, n64 on MIPS64, the System V ABI
on 32-bit PowerPC and the ELF v2 ABI on 64-bit PowerPC. No operating system or import table is
inferred, so relocations and external code and data must already be resolved in the image.

Scripts use the same options through `vlk.open`:

```js
const b = vlk.open("code.bin", {
  raw: {arch: "x86_64", base: "0x7000"}
});
b.getFunction("0x7000").decompile();
```

`raw.entries` is an optional array of addresses, and `raw.byteOrder` defaults to `"little"`.
Use strings for addresses beyond JavaScript's exact integer range. Strings, search,
cross-references, memory reads and emulation use the region's virtual addresses. Emulation
stops with a memory error on writes to the raw region, so use the emulated heap or stack for
mutable buffers. Function annotations save the raw mapping in the project file, so the project
reopens without repeating the options; an explicit mapping that differs from the project's
fails.

MCP clients can run the JavaScript example with `vlk_run_script`. `vlk_emulate` also accepts a
`raw` object alongside `path`, `start` and `options`.

## Static libraries and ZIP files

A static library (`.a`, or a COFF `.lib`) or a ZIP file (an APK, IPA, AAR or JAR) holds several
files. vlk analyzes one member at a time, as if it were the input:

```sh
vlk --functions app.apk --member lib/arm64-v8a/libnative.so
vlk -D libz.a deflate --member deflate.o
```

Without `--member`, an archive holding exactly one ELF, PE/COFF or Mach-O member opens it;
otherwise the error lists those members. Member names are the archive's own: ZIP names carry
their directories. ZIP members may be stored or deflated; ZIP64 archives, encrypted members and
members larger than 512 MiB are refused. Thin static libraries, which keep their members in
other files, hold nothing vlk can open.

File offsets that vlk reports are offsets in the member. Annotations go to
`<archive>.<member>.vlk.json`, with `/` in the member name written as `%2F`, so each member keeps
its own; the analysis cache key includes the member. The binary summary names the member, and
scripts pass `{member: "..."}` to `vlk.open` and read `b.container`.

## dyld shared caches

A dyld shared cache holds the system libraries of macOS and iOS as one file and its subcaches
(`.01`, `.02`, ..., `.symbols`), which must sit beside it. Open the main file and pick an image by
its install path:

```sh
vlk --functions dyld_shared_cache_arm64e --member /usr/lib/libz.1.dylib
```

Without `--member`, the error lists the images. vlk rebuilds the image as a standalone Mach-O at
its cache addresses: its segments, its pointers with the cache's slide information applied, and
its symbols, exports and function starts. When the cache keeps local symbols, in the main file or
in the `.symbols` subcache, they replace the image's placeholders; the binary summary says when it
keeps none. Calls into other images, directly or through the cache's branch islands, and pointers
to them are named from those images' exports, and a call takes the library prototype of its name.
Selector and string literals the image reads from the cache's shared areas are kept, so
Objective-C methods and `CFSTR` constants are named. File offsets are offsets in the rebuilt
image. Annotations and the analysis cache follow the member, as for archives.

## Objective-C programs

The methods of 64-bit Mach-O programs are named by their class and selector, and take and return
the types their metadata declares. A message prints as a call of `objc_msgSend` with its receiver,
its selector and its arguments, also where the code sends it through a selector stub:

```c
double v1 = ((double (*)(uint64_t, uint64_t))objc_msgSend)(a0, g_100008200 /* @selector(weight) */);
```

- The number of arguments follows from the selector and, after a format, from its conversions.
- What the message returns is what the code reads after it. Structures and floats have the types
  that the program's own methods with that selector declare, where these agree.
- A selector is only a name: each call has a function type of its own.

## Kernel collections

A kernel collection (`MH_FILESET`, the format of macOS and iOS kernelcaches) holds the kernel and
its extensions in one Mach-O. vlk loads it whole, with every entry's sections, symbols and
function starts, and the function listing shows each function's entry. `--member` with an
entry's identifier keeps listings, searches and names looked up to that entry:

```sh
vlk --functions kernelcache --member com.apple.kernel
```

Calls between entries are followed as in any image.

## Image4 files

An Image4 file (IM4P, or an IMG4 that holds one), the form kernelcaches and other firmware come
in, is opened by its payload, as if that were the input. The payload may be stored, or compressed
with LZSS or LZFSE. An encrypted payload and one larger than 1 GiB are refused.

## UPX recovery

Opening a recognized UPX ELF or PE file first uses vlk's built-in decoder; the input executable
is never run. The decoder supports:

- methods NRV2B, NRV2D, NRV2E and LZMA;
- ELF for x86-64, i386, AArch64, RISC-V 64, and ARM32, MIPS32 and PowerPC in both byte orders
  (32-bit PowerPC only big-endian), and PE for x86-64 and i386;
- programs at a fixed address, position-independent programs and shared libraries;
- every branch filter that UPX applies to these files; those of x86 are limited to 16 MiB of code.

ELF recovery restores the original file byte for byte. It requires ordered load segments with the
headers in the first one. PE recovery restores the headers, sections, imports, exports, resources
and base relocations, and gives the same bytes as `upx -d` of UPX 5.3. These differ from the
original file in what UPX does not keep: the checksum, the debug directory, the import hints and the
separate import lookup table. Bytes after the end of either kind of file are kept.

Files that the decoder does not know, such as ELF files whose packing format is not version 14, are
refused unless the file is opened with `--upx`, or with `upx: true` from a script or MCP. Then
`upx -d` from PATH reads the file, which is untrusted input to it. It runs on Linux and macOS with a
five-second CPU limit, a ten-second elapsed limit, core dumps disabled and a 512 MiB memory limit,
which `sh` and, for the memory on macOS, `ps` keep.

An ELF file has the size of the original both where its packed data starts and in the header at its
end. Either may be erased or changed; without the end header its checksums are not verified.

A Windows program whose packing header was erased or changed is recovered by running its own
unpacking code in the emulator: open it with [`--unpack`](EMULATION.md#unpacking-linux-elf-and-windows-pe-files).

Input and recovered files are limited to 128 MiB. Malformed sizes, truncated blocks and checksum
mismatches return errors, and no partial file is returned. The output must parse as the same
executable format with an entry point before normal loading begins.

Detection uses identification markers and known ELF and PE header structures, so it survives
replaced `UPX!` markers and renamed PE sections, but not changed format fields. Other packers
are not decoded. The CLI reports the packer, the release version when present, and the decoder
on standard error. Scripts expose the same information in `b.packing`, which is null for
ordinary inputs.

Save the recovered executable while analyzing it:

```sh
vlk -D --save-unpacked recovered.exe packed.exe add3
```

```js
const b = vlk.open("packed.exe");
b.saveUnpacked("recovered.exe");
b.getFunction("add3").decompile();
```

Saving requires a successful recovery and a destination that does not exist. The saved bytes are
the complete decoder output before analysis relocations.

The fixtures in `tests/data/upx` cover every listed format, method and filter. Their recovered
bytes are compared with the original files for ELF, and with the output of `upx -d` for PE. Rebuild
them with `bash tests/scripts/make_upx_fixtures.sh OUTPUT_DIRECTORY`. Further packing tests need UPX
on PATH and check the CLI, JavaScript, MCP, saved files and compiled printed C.
