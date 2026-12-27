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
| `vlk-types` | `types` | C types, calling conventions, ABI layouts |
| `vlk-arch` | `arch` | register numbers and names of each instruction set |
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

## Loader ([crates/loader/src/loader/](../crates/loader/src/loader/))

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

## Lifting ([crates/analysis/src/lift/](../crates/analysis/src/lift/))

The lifters for x86-32, x86-64, AArch64, ARM32, 32- and 64-bit RISC-V, 32- and 64-bit MIPS, 32- and
64-bit PowerPC and WebAssembly translate each instruction into IR statements. Supported instructions
are translated exactly, including flags, partial register writes, vector (SIMD) operations and
atomic operations. Instructions that read machine state C cannot express (for example `cpuid` or
`rdtsc`) are printed as compiler intrinsics such as `__rdtsc()`. An instruction vlk cannot translate
is printed as `unsupported`. arm64e pointer-authentication instructions are lifted as if
authentication succeeds: signing and authentication keep the address. `pacga` computes a code from a
key C cannot read, so it is printed as a call of `vlk_pacga`, which the output defines with the
instruction when compiled for `AArch64` and leaves to the environment elsewhere.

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

### Instruction set notes

- **x86-32** handles ELF and PE, four-byte stack slots, and integer and floating-point arguments
  under cdecl, stdcall, fastcall, thiscall and the convention that passes the first three words of a
  local function in eax, edx and ecx; a call with an unknown argument count is printed without
  arguments, under a comment that says so. x87 code computes in the 80-bit format, and its values
  print as `long double` where a `float` or `double` would not give the same result; such code stops
  the compiler where `long double` is another type. A function declared to return a `float` or
  `double` returns the value rounded to it. Arithmetic is exact where the control word keeps all 64
  bits of the significand, as on Linux and macOS and in Windows programs whose start code resets the
  unit. Where it keeps those of a double, as in Windows programs whose runtime asks for that and on
  FreeBSD, it prints as arithmetic on doubles, which overflows and underflows earlier than the
  80-bit exponents do. Other Windows files do not tell, and their x87 arithmetic is marked
  unsupported, as it is after a function sets the precision itself or loads values wider than a
  double in a program that keeps a double's bits.
- **ARM32** handles A32 and T32, conditional execution, and AAPCS register and stack arguments:
  declared 64-bit values in register pairs, and declared floats in core registers under the base
  standard or in s0 to s15 and d0 to d7 under its VFP variant. Declared structures and unions
  travel as the words their storage holds: in r0 to r3, split between r3 and the stack, or under
  the VFP variant as homogeneous float aggregates in consecutive VFP registers. Results of up to
  four bytes return in r0, homogeneous ones in VFP registers, and others in memory at an address
  passed in r0. Calls to functions whose declarations the file holds pass and receive such values
  whole. Without a declaration, a function returns floats or doubles in VFP registers where
  every return leaves values there, and either it does not read them again or its callers
  read them after the call, as a structure
  such as `vlk_results_double_double` when there are more than one; how callers read the words of a
  register pair follows the byte order, which places the high word first on big-endian
  targets. Function address bits, `bx` / `blx`, and `$a` / `$t` / `$d` mapping symbols select code
  modes and data. A conditional instruction that only computes registers keeps its block, and
  each register it writes receives a choice between the new value and its own, so that
  compares into a value and conditional moves read as expressions. Where one of them accesses
  memory, sets the flags or branches, a branch skips the instructions under that condition
  instead: one branch for such a run within an IT block, and one for each instruction in A32.
  The floating-point status register's condition and saturation flags are register
  variables: a function that reads them starts from the register's value, read with
  inline assembly as other reads and writes of the register are. VFP arithmetic is taken to
  run with the register's defaults; after a write in the same block, VCVTR rounds as the
  written value says, and other arithmetic that the written rounding, flushing or NaN handling
  would change is unsupported. Some SIMD and system instructions are unsupported.
- **RISC-V** handles RV64GC (the base integer instructions with the M, A, F, D and C extensions)
  and the bit manipulation extensions Zba, Zbb and Zbs in ELF executables, shared objects, relocatable objects and raw code. Calls follow the LP64D
  convention: integers in `a0` to `a7`, floats in `fa0` to `fa7`, further arguments on the stack.
  `auipc` and `jalr` pairs resolve to the address they name, linkage stubs carry the names of their
  imports, and `gp` reads as the address of `__global_pointer$`. Accesses to control and status
  registers are printed as inline assembly. Float arithmetic whose instruction names a rounding
  other than to nearest, ties to even, calls a helper that sets the mode and restores it, or that
  is inline assembly for ties away from zero, which C has no mode for. Other extensions, such as
  vectors, do not decode. Division by zero is left undefined as in C. Go's own calling convention is
  not modeled, and no library signatures are bundled. RV32GC shares the decoder and lifter. Registers hold 32-bit values, and calls follow
  ILP32D: a 64-bit integer takes two registers in a row, or the last register and the first stack
  word, and is aligned to eight bytes on the stack.
- **MIPS** handles MIPS32 release 2 integer and floating-point instructions in little- and
  big-endian ELF executables, shared objects, relocatable objects and raw code, and release 6 in ELF
  files whose header names it. A branch and its delay slot are lifted together, the slot first. The
  two halves of an unaligned word access become one load or store. Calls follow the o32 convention:
  four integer arguments in `a0` to `a3`, the rest on the stack past the sixteen bytes kept for
  those four, and 64-bit values in two registers or stack words. Float arguments go in `f12` and
  `f14` while every argument before them is a float, otherwise in general registers or on the stack,
  where a float is printed as its bits; the result is in `f0`. In position-independent code, calls
  and jump tables through the global offset table are resolved to the functions or imports its
  entries name; for an object file, the loader builds that table from the relocations and lays the
  object out from 0x10000. The float control register is taken to hold its default, rounding to
  nearest, and reads or writes of it are printed as inline assembly. Other coprocessors'
  instructions are printed as `unsupported`, a trap on a zero divisor beside its division is left out, and additions that trap
  on overflow are treated as wrapping. MIPS64
  shares the decoder and lifter. Word operations sign-extend their results to 64 bits, and the float
  registers are 64 bits wide. Calls follow n64: eight arguments in `a0` to `a7` or, for a float, in
  `f12` to `f19` at the same position, the rest on the stack in doubleword slots, and results in
  `v0`, with a second word in `v1`, or `f0`. An object file's table holds doubleword entries, and gp
  is set to the table's start.
- **PowerPC** handles 32-bit big-endian code in ELF executables, shared objects, relocatable objects
  and raw code. Each of the 32 condition register bits is a separate register, so the record forms,
  compares and condition register logic are lifted bit by bit; `mfcr` followed by a mask of single
  bits becomes a read of those bits. A float register holds a double, and single-precision
  operations round to single. A store of a single (`stfs` and its other forms) is taken to store a
  value already rounded, as compilers have it: a double that is no single is printed rounded to
  nearest, where the processor drops the bits that do not fit.
  Calls follow the System V ABI: integers in `r3` to `r10`, floats in
  `f1` to `f8`, further arguments on the stack from 8 bytes above the stack pointer, and 64-bit
  integers in an aligned pair of registers, high word first. The stack frame link and the save of
  the link register are left out. In position-independent code, the global offset table address that
  a `bcl` and `mflr` pair computes is followed to the functions and data its entries name, and the
  call stubs the linker puts after the code carry the names of their imports. Division by zero and
  overflowing division are left undefined as in C.
- **64-bit PowerPC** handles little-endian code under the ELF v2 ABI in ELF executables, shared
  objects and relocatable objects, and raw code in either byte order; big-endian ELF files of
  the older ELF v1 ABI are rejected. The registers and condition bits are those of 32-bit
  PowerPC, widened to 64 bits. Each vector-scalar register is two doubleword registers: the
  float registers are the first doublewords of `vs0` to `vs31`, and `v0` to `v31` are `vs32` to
  `vs63`. The scalar float, conversion, move, load and store instructions of the vector-scalar
  set are lifted, as are the whole-register logical, merge, splat, permute, pack, shift,
  rotate, lane integer, double-precision and fused arithmetic and compare instructions. Calls give each argument a
  doubleword position: an integer goes in `r3` to `r10` by its position, a float in the next of
  `f1` to `f13`, and the rest on the stack from 96 bytes above the stack pointer; results are in
  `r3` and `r4` or `f1`. A call lands on a function's local entry, after the `addis r2, r12` and
  `addi r2, r2` pair of its global entry that sets up the TOC pointer in `r2`; the function
  starts at the global entry, and the TOC pointer that pair computes resolves TOC-relative
  addresses to the data and strings they name. `r2` keeps that value throughout, as callers
  restore it after calls, and the linker's call stubs, which load their target from the TOC,
  carry the names of their imports. The zero words a compiler leaves after a function are not
  code.
- **WebAssembly** ([wasm.rs](../crates/analysis/src/lift/wasm.rs)) lifts the core instruction
  set of 32-bit modules with multiple values, sign extension, saturating float-to-int
  conversion, bulk memory and mutable globals. Each local and each operand stack slot is a
  register; a first pass over the body gives every instruction its stack height and every
  branch its target, so the stack's values move as registers do, and a branch copies the values
  it carries to the slots its label expects. A function's body starts by copying its parameters
  to its locals; a call passes its arguments in the transfer registers `x0` to `x31` and takes
  its results from them, as the callee's type gives them, which also gives each function its
  parameter and return types. The global the toolchain keeps the C stack pointer in is the
  stack pointer register, and a value a constant away from it, or a local that only ever holds
  one, stays a whole address so that frame slots are found; other globals live in memory. An
  address is the 32-bit operand plus the instruction's offset, without wrapping. A function
  pointer is an index into the first table, as in C compiled for the module, and an indirect
  call calls through it. The trapping float-to-int conversions are lifted as the saturating
  ones, which agree wherever they do not trap; `memory.copy` and `memory.fill` become byte
  loops, and `memory.size`, `memory.grow` and the table instructions are printed as
  `unsupported`.

In images without symbols, RISC-V, MIPS and PowerPC functions start at call targets and after returns,
jumps and traps.

The instruction semantics are checked against the real processor
([crates/analysis/src/lift/hardware/](../crates/analysis/src/lift/hardware/)): the same
instruction runs on the processor and through the IR interpreter with many inputs, and the
results must match. ARM32, x86-32, RISC-V, MIPS and PowerPC results are compared with Linux execution in
containers; see [TESTING.md](TESTING.md).

## Intermediate representation ([crates/ir/src/ir/](../crates/ir/src/ir/))

A function is a list of basic blocks. A block holds statements (assignments, loads, stores,
calls, branches, returns) over expressions (registers, constants, arithmetic, comparisons, loads,
conversions). Calls record the calling convention and, when known, the callee's declared
parameters.

[crates/eval/src/eval.rs](../crates/eval/src/eval.rs) interprets the IR. Tests use it to check
that every transformation keeps the behaviour of the function, and that the printed C computes
the same results.

## Analysis ([crates/analysis/src/analysis/](../crates/analysis/src/analysis/))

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
are printed or not.

## Optimization passes ([crates/analysis/src/passes/](../crates/analysis/src/passes/), [crates/analysis/src/ssa/](../crates/analysis/src/ssa/))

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

## Rendering C ([crates/render/src/render/](../crates/render/src/render/))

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
- **Output**: helper definitions and declarations the code needs are printed once, at the top of
  the file, so the output compiles on its own.

## Executing lifted code ([crates/eval/src/eval/](../crates/eval/src/eval/))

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
- [src/xrefs.rs](../src/xrefs.rs) indexes cross references and the call graph, and provides string
  and constant queries and function summaries.
- [src/memory.rs](../src/memory.rs) searches bytes and reads typed values from sections;
  [crates/loader/src/tables.rs](../crates/loader/src/tables.rs) recognizes standard constant tables.
- [crates/sigs/src/sigs/bytes.rs](../crates/sigs/src/sigs/bytes.rs) matches byte signatures to
  identify stripped library functions.
- [src/compare.rs](../src/compare.rs) matches functions between program versions;
  [src/similar.rs](../src/similar.rs) ranks similar functions.
- [src/project/](../src/project/) keeps names, types and comments bound to a binary as JSON and
  applies them to analysis and output.

## How correctness is checked

See [TESTING.md](TESTING.md). In short: instruction semantics are compared with the processor,
every pass is checked with the IR interpreter, and the printed C is compiled and run against the
IR. Every function of every test binary must compile.
