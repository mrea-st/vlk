#!/usr/bin/env python3
"""Lists the functions that the libraries of Windows export, from the import libraries of
mingw-w64. Run in the reference environment; see docs/TESTING.md."""

from pathlib import Path
import re
import subprocess

OUTPUT = Path(__file__).resolve().parent.parent / "crates/prototypes/src/prototypes/windows-exports.txt"
# Those programs look functions up in, the most common first.
LIBRARIES = """kernel32 ntdll user32 advapi32 ws2_32 wininet winhttp shell32 urlmon shlwapi psapi
iphlpapi dnsapi netapi32 mpr wtsapi32 userenv secur32 crypt32 bcrypt ncrypt ole32 oleaut32 gdi32
rpcrt4 dbghelp version winmm msvcrt ucrtbase""".split()


def exports(library):
    names = set()
    for target in ("x86_64", "i686"):
        archive = Path(f"/usr/{target}-w64-mingw32/lib/lib{library}.a")
        symbols = subprocess.run(["llvm-nm", "--defined-only", archive],
                                 check=True, capture_output=True, text=True).stdout
        for symbol in re.findall(r"\b__imp_(\S+)", symbols):
            if target == "i686":
                symbol = symbol.removeprefix("_").removeprefix("@")
            names.add(re.sub(r"@\d+$", "", symbol))
    # Without decorated C++ names and those the parts of the C library have for each other.
    return sorted(name for name in names if re.fullmatch(r"(?!_o_)\w+", name, re.ASCII))


def main():
    lists = ["\n".join([f"{library}.dll", *exports(library)]) for library in LIBRARIES]
    OUTPUT.write_text("\n\n".join(lists) + "\n")


if __name__ == "__main__":
    main()
