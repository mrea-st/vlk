# Command-line guide

Every command names one operation, then the input file, then the operation's arguments:
`vlk <OPERATION> [OPTIONS] INPUT [FUNCTION]`. A function is a name or a virtual address.
`vlk --help` lists every option.

## Operations

| Operation | Result |
| --- | --- |
| `-f`, `--functions` | Discovered functions |
| `-s`, `--sections` | Sections |
| `-D`, `--decompile` | Pseudo-C for the named functions, or for all functions when none is named |
| `-d`, `--disasm` | Disassembly of one function |
| `-i`, `--ir` | Optimized IR of one function |
| `-c`, `--card` | Function card as JSON |
| `--summary` | Compact function summary as JSON |
| `--xrefs`, `--callers`, `--callees`, `--path` | References and call graph queries as JSON |
| `--strings`, `--constants` | Strings with references, and uses of a constant in code, as JSON |
| `--search`, `--read-memory`, `--detect-constants` | [Memory queries](MEMORY.md) |
| `--classes` | [C++ classes](CPP_CLASSES.md) as JSON |
| `--iocs` | [Indicators](IOCS.md) |
| `--similar` | [Similar functions](SIMILARITY.md) |
| `--compare` | [Comparison with a second binary](COMPARISON.md) |
| `--emulate` | [Execution](EMULATION.md) of a function or address |
| `--explore`, `--solve`, `--opaque` | [Symbolic execution](SYMBOLIC.md) |
| `-I`, `--identify`, `-b`, `--build-signatures` | [Library signatures](LIBRARY_SIGNATURES.md) |
| `--annotate`, `--annotation`, `--annotations`, `--unannotate`, `--export-project`, `--import-project`, `--origins` | Persistent annotations |
| `-r`, `--run` | Run a JavaScript file against the script API |
| `-m`, `--mcp` | Serve the script API over MCP on standard input and output |
| `--mcp-install` | Add vlk to an MCP client's JSON configuration, keeping an existing entry |
| `--serve` | Serve the script API as newline-delimited JSON |
| `--api-docs` | List the API topics, or print one topic |

## Output

Disassembly comments name recognized string literals, function and import targets,
data symbols and decoded strings. `vlk --disasm --json` prints instruction records with
`addr`, `instruction` and `comment` fields; `f.disasm()` in scripts returns the same records.

`-D --addresses` appends instruction addresses to statements, and `-D --json` prints
pseudo-C with a line-to-address map. See [instruction addresses](INSTRUCTION_ADDRESSES.md).

To compile the C yourself, use GCC or Clang with the flags its tests use:

```sh
cc -c -fwrapv -fno-strict-aliasing -ffp-contract=off output.c
```

Machine integers wrap, any pointer may reach any object, and each float operation rounds on its
own. C promises none of this, so without the flags an optimizing compiler may change results.

## Threads

Whole-binary work uses the available CPU cores. Set `VLK_THREADS=1` to run with one
worker, or another positive integer to limit workers; any other value is an error.
Results remain in function order.

## Input selection

Universal Mach-O files open the slice for this machine; pick another with `--arch x86_64`
(or `arm64`, `arm64e`). On Linux, the binary loader uses a read-only mapped snapshot of the
file; if mapping fails, it reads the file.

Static libraries and ZIP files (such as Android and iOS packages) open one member, named with
`--member`, and dyld shared caches one image, named by its install path. For a kernel collection,
`--member` keeps listings to one entry. These, headerless code and packed executables are described
in [input](INPUT.md).

## Saved analysis and annotations

Opening a binary saves analysis in `<binary>.vlk-cache`. Move it with `--cache PATH` or `VLK_CACHE`,
or disable it with `--cache off` (`VLK_CACHE=off`). The file is trusted as vlk's own: delete one
that came with a sample, or open the sample with `--cache off`. See [saved
analysis](ANALYSIS_CACHE.md).

Names, types and comments set with `--annotate` are stored in a project file,
`<binary>.vlk.json` by default; `--project PATH` selects another file. Each slice of a universal
Mach-O file has its own, `<binary>.vlk.arm64.json` for one. A comment is printed above the line
that comes from its instruction. The `binary` topic of `vlk --api-docs` describes the annotation
targets.

## Scripts and the JSON server

`vlk --run script.js` runs a JavaScript file against the [script API](../src/script/api/index.md).

`vlk --serve` reads newline-delimited JSON requests. Each request contains `id`, `code`,
and optionally `timeout_ms`; each reply contains the same `id`, a JSON `result` or an
`error` with `message` and `stack`, and a `log` array. Results are not truncated.
JavaScript globals, opened binaries and symbolic states persist for the life of the
process; dispose symbolic states when they are no longer needed. Each log contains only
that request's output, and an error or timeout does not end the session. Only where a
request runs on for more than a minute after its time, or the analysis runs out of memory,
does the next one start a new session.

```sh
printf '%s\n' '{"id":1,"code":"console.log(\"hello\"); ({answer:42})"}' | vlk --serve
```

`vlk --api-docs` lists the embedded API topics, and `vlk --api-docs emulation` prints one.
