<div align="center">

<img width="160" height="160" alt="vlk" src="https://github.com/user-attachments/assets/31a1c0c1-3ca4-4d9f-8d88-917cc43bd49e" />

# vlk

Turn machine code back into C that compiles.

[![CI](https://github.com/mrea-st/vlk/actions/workflows/ci.yml/badge.svg)](https://github.com/mrea-st/vlk/actions/workflows/ci.yml)
[![crates.io](https://img.shields.io/crates/v/vlk.svg)](https://crates.io/crates/vlk)
[![OpenSSF Scorecard](https://api.scorecard.dev/projects/github.com/mrea-st/vlk/badge)](https://scorecard.dev/viewer/?uri=github.com/mrea-st/vlk)
[![License: MIT](https://img.shields.io/badge/license-MIT-blue.svg)](LICENSE)

</div>

vlk is a decompiler. It reads executables and object files and prints C meant to compute the same
results as their machine code. Use it from the command line, from scripts, or let an LLM agent use it
over MCP.

## Why vlk

- **Readable C that compiles.** Types, loops and names are recovered, and the output builds as it is.
- **Carefully checked.** Results are tested against real processors, and rewrites are checked with an
  SMT solver.
- **Fast and light.** Whole programs decompile in seconds, without much memory.
- **Many targets.** x86, ARM, RISC-V, MIPS, PowerPC and WebAssembly, in ELF, PE and Mach-O files.
- **Easy to automate.** JSON output, a JavaScript API, and an MCP server for agents.

## Example

Optimized x86-64 code:

```asm
sum_until_zero:
    test esi,esi
    jle short 201239h
    mov ecx,esi
    xor edx,edx
    xor esi,esi
    xor eax,eax
    nop dword ptr [rax]
201220h:
    mov r8d,[rdi+rsi*4]
    test r8d,r8d
    je short 201238h
    cmovle r8d,edx
    add eax,r8d
    inc rsi
    cmp rcx,rsi
    jne short 201220h
201238h:
    ret
201239h:
    xor eax,eax
    ret
```

What vlk prints for it, with the names and types from its debug information:

```c
int sum_until_zero(const int *p, int n) {
    if (n <= 0) {
        return 0;
    }
    int32_t v3 = 0;
    for (int64_t v2 = 0; (uint32_t)n != v2; v2++) {
        int32_t v4 = p[v2];
        if (v4 == 0) {
            break;
        }
        v3 += (uint32_t)(v4 <= 0 ? 0 : v4);
    }
    return v3;
}
```

## Installation

vlk needs Rust 1.95 or later and a C compiler, and outside Windows `make` too.

```bash
cargo install vlk
```

The build optimizes the whole program at link time, which takes a few minutes. To build from the
repository instead:

```bash
git clone https://github.com/mrea-st/vlk
cd vlk
git checkout v0.4.2    # latest release; omit to build the development branch
cargo build --release --locked
```

The executable is then `target/release/vlk`.

## Usage

```bash
vlk --functions path/to/binary          # list functions
vlk --decompile path/to/binary main     # decompile one function
vlk --decompile path/to/binary          # decompile all functions
vlk --disasm    path/to/binary 0x1000   # disassemble
vlk --xrefs     path/to/binary main     # references to main
vlk --strings   path/to/binary          # strings with references
vlk --classes   path/to/binary          # C++ classes as JSON
```

`vlk --help` lists every operation and option; the [command-line guide](docs/USAGE.md) explains them.

### From an agent

`vlk --mcp` serves MCP over standard input and output. `vlk --mcp-install CONFIG` adds it to the JSON
configuration of an MCP client and keeps the rest of the file. To add it by hand:

```json
{
  "mcpServers": {
    "vlk": { "command": "/path/to/vlk", "args": ["--mcp"] }
  }
}
```

The agent reads the API with `vlk_read_api`, then runs short scripts with `vlk_run_script` that
return only what it needs.

### From a script

```js
const b = vlk.open("/path/to/binary");
b.functions({ named: true }).slice(0, 5).map(f => ({ addr: f.addr, name: f.name }));
```

`vlk --run script.js` runs a file like this one. See the [scripting API](src/script/api/index.md).

## Supported input

| Instruction set | ELF | PE | Mach-O |
| --- | :---: | :---: | :---: |
| x86-64 | ✓ | ✓ | ✓ |
| AArch64 | ✓ | ✓ | ✓ |
| x86-32 | ✓ | ✓ | |
| ARM32 (A32/T32; ELF in either byte order) | ✓ | ✓ | ✓ |
| MIPS32 (either byte order) | ✓ | | |
| MIPS64 (n64; either byte order) | ✓ | | |
| PowerPC (32-bit, big-endian) | ✓ | | |
| PowerPC64 (ELF v2; little-endian) | ✓ | | |
| RISC-V RV64GC (little-endian) | ✓ | | |
| RISC-V RV32GC (little-endian) | ✓ | | |

WebAssembly modules (wasm32) are read too. So are headerless code, members of static libraries and ZIP
files such as APKs, images of dyld shared caches, kernel collections and UPX-packed files; see
[input](docs/INPUT.md). [Instruction sets](docs/INSTRUCTION_SETS.md) says what is left out for each.

## Documentation

The [documentation](docs/README.md) covers each feature. Good places to start:

- [Command-line guide](docs/USAGE.md)
- [Scripting API](src/script/api/index.md)
- [Input](docs/INPUT.md)
- [Architecture](docs/ARCHITECTURE.md)

## Contributing

Bug reports and pull requests are welcome; see [CONTRIBUTING.md](CONTRIBUTING.md). Report
vulnerabilities as [SECURITY.md](SECURITY.md) describes.

## License

vlk is licensed under MIT; see [LICENSE](LICENSE). The bundled library signatures contain
normalized machine code of the libraries they identify and keep those libraries' licenses; see
[library signature licenses](docs/LIBRARY_SIGNATURES.md#licenses).
