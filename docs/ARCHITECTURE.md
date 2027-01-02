# Architecture

This page describes how vlk turns a binary into C, stage by stage, and which module is
responsible for each stage.

```
binary
  │  loader    parse the file format, map sections, apply relocations, find functions and names
  ▼
Image          sections, functions, symbols, imports, debug information
  │  lift      decode instructions into IR statements, split into basic blocks
  ▼
FunctionIr     basic blocks of statements and expressions
  │  analysis  arguments and return values, jump tables, calling conventions
  │  passes    simplification, copy propagation, dead code elimination, stack frame recovery
  │  ssa       SSA form, constant propagation, splitting variables
  │  typing    integer widths and signedness, structures, debug-information types
  ▼
optimized FunctionIr
  │  render    structuring (if / loops / switch), naming, types, C output
  ▼
C · disassembly · IR · function summary (JSON)
```

## Crates

The repository is a Cargo workspace. Each crate depends only on the crates listed before it.

| Crate | Modules | Contents |
| --- | --- | --- |
| `vlk-base` | `addr`, `error`, `deadline`, `timing`, `parallel`, `target` | addresses, errors, time limits, instruction sets and file formats |
| `vlk-arch` | `arch` | register numbers and names of each instruction set |
| `vlk-types` | `types` | C types, calling conventions, ABI layouts |
| `vlk-ir` | `ir` | the intermediate representation and its semantics |
| `vlk-loader` | `loader`, `tables` | file formats, debug information, the `Image` |
| `vlk-program` | `program` | an `Image` together with the results cached while analysing it |
| `vlk-prototypes` | `prototypes` | prototypes of library functions and system calls |
| `vlk-analysis` | `observer`, `conventions`, `lift`, `ssa`, `types`, `passes`, `analysis` | lifting, analyses and optimization passes; each module uses only those listed before it |
| `vlk-render` | `render` | structuring and C output |
| `vlk-smt` | `smt` | translation of the IR to bit-vector formulas |
| `vlk-validate` | `validate` | equivalence checks of the rewrites, built only with the feature `validate` |
| `vlk-eval` | `eval`, `emulation`, `symbolic`, `unpack` | interpretation, emulation and symbolic evaluation |
| `vlk-sigs` | `sigs` | signatures of library functions |
| `vlk` | `service`, `xrefs`, `script`, `mcp`, `serve`, the command line, … | the public library and the `vlk` binary; re-exports the modules above |
| `vlk-wasm` | | the interface for WebAssembly hosts, with [a page](../crates/wasm/README.md) that decompiles in the browser |

## Loader

Code: [crates/loader/src/loader/](../crates/loader/src/loader/).

The loader reads ELF (including ELF32), PE / COFF (including PE32), Mach-O and WebAssembly files
and builds an `Image`: the sections, the functions with their names and sizes, data symbols, and
imports.

- A WebAssembly module ([wasm.rs](../crates/loader/src/loader/wasm.rs)) has no address space
  beyond its linear memory, so the image gives each part one. The linear memory keeps the
  addresses a 32-bit pointer names: the active data segments lie at their offsets, and the rest
  of the initial memory reads as zeros. Code lies past those 4 GiB at its offset in the file,
  each function starting at its entry in the code section; the imported functions and the
  globals have addresses of their own. Functions are named by the name section, else the
  exports; imported functions by their import. The module keeps the function types, which
  give each function its prototype.

- Relocatable object files (`.o`, `.obj`) are laid out the way a linker would and their
  relocations are applied, so calls and data references point at real addresses.
- Functions are found from the symbol table and exports, debug information (DWARF, CodeView /
  PDB), the Go function table, unwind tables (which also give exact function sizes), and finally
  the calls and code patterns found while lifting.
- Language metadata gives better names: Rust and C++ symbol demangling, Go type descriptors,
  Objective-C class and method lists, Swift type descriptors (which name each type's metadata
  accessor), and Windows exception (SEH) tables. The exception handlers of 32-bit ARM Windows
  code are not read.
- Debug information also provides the names and types of parameters, local variables and
  structure fields.

## Lifting

Code: [crates/analysis/src/lift/](../crates/analysis/src/lift/).

The lifters for x86-32, x86-64, AArch64, ARM32, 32- and 64-bit RISC-V, 32- and 64-bit MIPS, 32- and
64-bit PowerPC and WebAssembly translate each instruction into IR statements. Supported instructions
are translated exactly, including flags, partial register writes, vector (SIMD) operations and
atomic operations. Instructions that read machine state C cannot express (for example `cpuid` or
`rdtsc`) are printed as compiler intrinsics such as `__rdtsc()`. An instruction vlk cannot translate
is printed as `unsupported`.

A lifter translates one instruction at a time into the block being built, and keeps little state
from one instruction to the next. The block ([lift/machine.rs](../crates/analysis/src/lift/machine.rs))
holds the statements so far and the pending condition flags. The block builder
([lift/build.rs](../crates/analysis/src/lift/build.rs)) does the work that spans instructions: it
completes each call from its callee's summary ([lift/calls.rs](../crates/analysis/src/lift/calls.rs)),
follows constants in registers and frame slots ([lift/constants.rs](../crates/analysis/src/lift/constants.rs)),
carries flags between blocks ([lift/carry.rs](../crates/analysis/src/lift/carry.rs)), and records
each statement's instruction address. Differences between instruction sets in that work, such as
which registers a function saves, are given as data. What loading a file needs from an
instruction set, such as where functions start in code without symbols, is in
[lift/scan.rs](../crates/analysis/src/lift/scan.rs).

What the lifter needs of other functions, such as the registers a call of an import passes, it
asks through the trait in [lift/program.rs](../crates/analysis/src/lift/program.rs), which the
analysis implements. [analysis/lifts.rs](../crates/analysis/src/analysis/lifts.rs) then completes
the calls that pass structures, pairs of words or software floats.

In images without symbols, RISC-V, MIPS and PowerPC functions start at call targets and after
returns, jumps and traps. [Instruction sets](INSTRUCTION_SETS.md) describes the calling conventions
and what is left out for each.

The instruction semantics are checked against the real processor
([crates/analysis/src/lift/hardware/](../crates/analysis/src/lift/hardware/)): the same
instruction runs on the processor and through the IR interpreter with many inputs, and the
results must match. ARM32, x86-32, RISC-V, MIPS and PowerPC results are compared with Linux execution in
containers; see [TESTING.md](TESTING.md).

## Intermediate representation

Code: [crates/ir/src/ir/](../crates/ir/src/ir/).

A function is a list of basic blocks. A block holds statements (assignments, loads, stores,
calls, branches, returns) over expressions (registers, constants, arithmetic, comparisons, loads,
conversions). Calls record the calling convention and, when known, the callee's declared
parameters.

[crates/eval/src/eval.rs](../crates/eval/src/eval.rs) interprets the IR. Tests use it to check
that every transformation keeps the behaviour of the function, and that the printed C computes
the same results.

## Analysis

Code: [crates/analysis/src/analysis/](../crates/analysis/src/analysis/).

- **Function summaries**: which registers and stack slots a function reads as arguments, what it
  returns, and whether it returns at all. Summaries are computed over the call graph so that
  callers see accurate callees.
- **Jump tables**: indirect jumps through a table become `switch` statements.
- **Indirect calls**: recovered C++ vtable information narrows the targets of virtual calls.
- **Typing**: integer widths and signedness, pointers, recovered structures and the types from
  debug information.

The C API type library loads compiler-checked declarations and layouts from the system headers of
each platform on demand: Mach-O, PE/COFF (with DLL-qualified imports) and ELF each have their own
target layouts.

### What one function's C depends on

Decompiling one function computes what its C depends on, each part on first use, and keeps it for
later requests on the same binary: summaries by address in
[crates/program/src/program.rs](../crates/program/src/program.rs), analyses by address in
[src/service.rs](../src/service.rs).

- Its own lift and analysis.
- The summary of each function it calls. A summary comes from that function's lift, which reads
  the summaries of its own callees, so this covers every function reached through direct calls
  ([summary.rs](../crates/analysis/src/analysis/summary.rs)). Which parameters take pointers or
  strings is read only by the analysis of a caller, and is found with the summary.
- The analyses of at most eight neighbors it shares structure layouts and parameter types with:
  callees it passes pointers to and, when it takes pointer parameters, its callers
  ([batch.rs](../src/service/batch.rs)). A request of several functions keeps the analyses in
  one temporary file until their functions render ([spill.rs](../src/service/spill.rs)).
- For a call through a slot of a C++ virtual table, the summaries of the functions that slot
  holds, in address order, until a fifth one that returns is found: a call with more than four
  candidates names none ([indirect.rs](../crates/analysis/src/analysis/indirect.rs)).
- Whether callers read a result register
  ([results.rs](../crates/analysis/src/analysis/results.rs)): the bodies of the function's
  callers, lifted without callee summaries and read once for all that later questions ask of
  them ([body_shown.rs](../crates/analysis/src/analysis/body_shown.rs)), and where a caller returns the result as it got it,
  that caller's callers; for the registers past the first, through at most two such returns.
  Outside Go, the summary of a function asked about those registers, unless already computed, is
  computed only once a caller is found reading one. The registers past the first are asked about
  only for the callees of the function rendered, not for those of its neighbors.

Some facts come from the whole program and are computed once per binary:

- The structure layouts the functions share
  ([shared_structures.rs](../crates/analysis/src/analysis/shared_structures.rs)), unified along
  the pointer flow between all of them, so that a structure prints alike in every request. The
  first request that needs them analyzes every function of the binary, which takes far longer than
  the request itself; the process keeps the result, and the analysis cache saves it for later ones.
- The functions, their boundaries and names, found when the binary is opened, and the distinct
  names given to functions that share one.
- The direct calls and jumps by target, from one scan of the code, which give each function's
  callers.
- The C++ classes and virtual tables.
- On MIPS, the functions whose callers read the float return register after the call: the first
  summary that asks lifts every function once. Calls through the global offset table are missing
  from the index of direct calls, so the callers cannot be taken from it.

A function printed alone is printed as it is among all the functions of the binary, which
[tests/single_request.rs](../tests/single_request.rs) checks. Each call passes its arguments as
the callee's definition declares its parameters, so the callees are analyzed too, whether they
are printed or not. Its declarations and the casts of its calls depend on more than the function
itself, so these are printed with it, and kept while the binary is open:

- the functions it calls;
- for a function without a definition, the others that call it;
- the others that name the same data, and the functions those pass its address to.

An index of what each function names, made with the shared structures, finds them.

## Optimization passes

Code: [crates/analysis/src/passes/](../crates/analysis/src/passes/), [crates/analysis/src/ssa/](../crates/analysis/src/ssa/).

The passes simplify the IR without changing what it computes:

- constant folding and algebraic simplification, common subexpression elimination, copy
  propagation and dead code elimination;
- recovering divisions and remainders that compilers turned into multiplications by a constant
  (only when the replacement is exact for every input);
- removing the stack frame setup, and turning stack slots whose address never escapes into
  ordinary variables;
- SSA construction for constant propagation and for splitting a register into separate variables.

Memory accesses are only reordered or removed when the analysis proves no other access can
observe the difference; atomic operations keep their ordering.

## Rendering C

Code: [crates/render/src/render/](../crates/render/src/render/).

- **Structuring**: the control-flow graph becomes `if`, `while`, `do`/`while`, `for` and `switch`
  statements, with `break`, `continue` and early `return`. `goto` is used only where the graph
  cannot be structured.
- **Variables**: each value gets a name and the C type its uses need. Names come from debug
  information when present, otherwise from the role of the value (`i` for a loop counter,
  `result` for the returned value) or `vN`.
- **Copies**: a variable that only copies another is replaced by its source when that is safe and
  casts, lines and gotos do not increase.
- **Memory**: stack objects are declared as structures, unions or arrays; pointers get element
  types so accesses print as `p->field` or `p[i]`. Array bounds are only assumed when they are
  proven.
- **Calls**: callee prototypes come from debug information or a built-in table of common library
  functions; variadic functions use `va_start` / `va_arg`.
- **Float conversions**: a float converts to an integer with a cast where the bounds of its value
  show that it is never a NaN and always rounds into the integer type. Otherwise a helper gives the
  result the instruction defines for a NaN and for values outside the type, since the cast is
  undefined there ([crates/render/src/render/float_conversions.rs](../crates/render/src/render/float_conversions.rs)).
- **Unaligned accesses**: reading several bytes through `uint64_t *` tells a C compiler that the
  address is aligned, and it may then drop a mask such as `p & ~7`. Where a function accesses memory
  at an address with its low bits cleared, its other accesses from the same address go through
  `vlk_unaligned_u64` and the like, types aligned to a byte that may alias others
  ([crates/render/src/render/unaligned.rs](../crates/render/src/render/unaligned.rs)).
- **Output**: helper definitions and declarations the code needs are printed once, at the top of
  the file, so the output compiles on its own.

## Executing lifted code

Code: [crates/eval/src/eval/](../crates/eval/src/eval/).

- [crates/eval/src/eval/emulation/runner.rs](../crates/eval/src/eval/emulation/runner.rs) executes lifted code.
  Memory comes from the loaded sections plus zero-filled areas
  ([crates/eval/src/eval/emulation/memory.rs](../crates/eval/src/eval/emulation/memory.rs)). Imported C
  library calls are selected by symbol name in
  [hooks.rs](../crates/eval/src/eval/emulation/runner/hooks.rs). Standard streams
  are in [stdio.rs](../crates/eval/src/eval/stdio.rs), the names of system calls in
  [syscalls.rs](../crates/prototypes/src/prototypes/syscalls.rs), C++ streams and strings in
  [cxx.rs](../crates/eval/src/eval/cxx.rs), and the Windows process in
  [runner/windows/](../crates/eval/src/eval/emulation/runner/windows/).
- [crates/eval/src/eval/symbolic/state.rs](../crates/eval/src/eval/symbolic/state.rs) evaluates the IR
  symbolically with the bit-vector translation in [crates/smt/src/smt.rs](../crates/smt/src/smt.rs),
  which the equivalence checks also use, and an external solver process.
- [emulation.rs](../crates/eval/src/eval/emulation.rs) and
  [symbolic.rs](../crates/eval/src/eval/symbolic.rs) are the public interfaces to these
  two engines; their limits are listed in [EMULATION.md](EMULATION.md) and [SYMBOLIC.md](SYMBOLIC.md).

These features use emulation:

- [crates/eval/src/unpack.rs](../crates/eval/src/unpack.rs) runs a packed program from its entry
  point until it reaches bytes written during the run, then analyzes the resulting image.
- [src/string_decoding.rs](../src/string_decoding.rs) runs decoder calls with known buffers,
  lengths and keys and records the resulting strings.
- [src/api_hashes.rs](../src/api_hashes.rs) runs the hash routines used in export-name lookups
  and compares the results with export names.
- [src/iocs.rs](../src/iocs.rs) extracts URLs, addresses, paths and similar values from static and
  recovered strings.

## Outer layers

- [src/service.rs](../src/service.rs) opens binaries and caches the analysis of each function. The
  CLI, the scripting API and the MCP server all go through it.
- [src/main.rs](../src/main.rs) is the command line; [src/script/](../src/script/) runs JavaScript
  against the scripting API; [src/mcp.rs](../src/mcp.rs) is the MCP server that exposes that API to
  agents; [src/serve.rs](../src/serve.rs) serves the same API as newline-delimited JSON.
  Both run the analysis in a second process, which [src/relay.rs](../src/relay.rs) starts again
  when it ends or takes far longer than a request may.
- [src/xrefs.rs](../src/xrefs.rs) indexes cross references and the call graph, and provides string
  and constant queries and function summaries.
- [src/memory.rs](../src/memory.rs) searches bytes and reads typed values from sections;
  [crates/loader/src/tables.rs](../crates/loader/src/tables.rs) recognizes standard constant tables.
- [crates/sigs/src/sigs/bytes.rs](../crates/sigs/src/sigs/bytes.rs) matches byte signatures to
  identify stripped library functions.
- [src/compare.rs](../src/compare.rs) matches functions between program versions;
  [src/similar.rs](../src/similar.rs) ranks similar functions, and supplies what
  [src/compare/pairing.rs](../src/compare/pairing.rs) compares.
- [src/project/](../src/project/) keeps names, types and comments bound to a binary as JSON and
  applies them to analysis and output.

## How correctness is checked

See [TESTING.md](TESTING.md). In short: instruction semantics are compared with the processor,
every pass is checked with the IR interpreter, and the printed C is compiled and run against the
IR. Every function of every test binary must compile.
