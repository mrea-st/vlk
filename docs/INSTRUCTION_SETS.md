# Instruction sets

What vlk reads of each instruction set, the calling conventions it follows, and what it leaves
out. The file formats of each are in the table of the [README](../README.md#supported-input), and
how instructions are lifted is described in [Architecture](ARCHITECTURE.md#lifting).

An instruction vlk cannot translate is printed as `unsupported`. One that reads machine state C
cannot express, such as `cpuid`, is printed as a compiler intrinsic.

## x86-32

- **Calls:** cdecl, stdcall, fastcall, thiscall, and the convention that passes the first three
  words of a local function in eax, edx and ecx, with integer and floating-point arguments. A call
  with an unknown argument count is printed without arguments, under a comment that says so.
- **x87:** values are computed in the 80-bit format and print as `long double` where a `float` or
  `double` would not give the same result; such code stops the compiler where `long double` is
  another type. A function declared to return a `float` or `double` returns the value rounded to it.
- **x87 precision:** it depends on the control word.
  - All 64 bits of the significand, as on Linux and macOS and in Windows programs whose start code
    resets the unit: the arithmetic is exact.
  - Those of a double, as on FreeBSD and in Windows programs whose runtime asks for that: it prints
    as arithmetic on doubles, which overflows and underflows earlier than the 80-bit exponents do.
  - Other Windows files do not tell, and their x87 arithmetic is marked unsupported. So is
    arithmetic after a function sets the precision itself, and in a program that keeps a double's
    bits after it loads wider values.

## x86-32 and x86-64

- **System instructions:** accesses of control, debug, segment and model-specific registers, ports,
  descriptor tables and caches are printed as inline assembly, in their order.
- **SSE rounding:** arithmetic rounds by the mode the function loads into MXCSR, followed through
  memory. Where the mode cannot be known, the arithmetic is marked unsupported.
- **x87 functions:** `fsin`, `fpatan`, `fyl2x` and their relatives give results that differ between
  processors in their last digits, so they are printed as calls of functions such as `vlk_fsin`,
  which run the instruction.
- **Estimates:** `rcpps`, `rsqrtps` and their relatives give results that differ between processors,
  so they are printed as calls of functions such as `vlk_rcpps`, which the output defines with the
  instruction when compiled for x86 and leaves to the environment elsewhere.
- **Multimedia registers:** they share the storage of the x87 stack, and their instructions are
  lifted where the stack is known to be empty before the first of them.
- **Software interrupts and hypervisor calls:** the instruction is printed, with a note that the
  registers it takes and gives back are not known.
- **Not supported:** the instructions that save and restore the whole state of the unit (`fxsave`,
  `xsave`, `fnstenv`), transactional memory, `enter` with a nesting level, and on x86-32 loads of fs
  and gs.

## AArch64

- **arm64e:** pointer-authentication instructions are lifted as if authentication succeeds: signing
  and authentication keep the address, and the check compilers add after an authentication, which
  traps when it failed, is left out. `pacga` computes a code from a key C cannot read, so it is
  printed as a call of `vlk_pacga`, which the output defines with the instruction when compiled for
  AArch64 and leaves to the environment elsewhere.
- **System instructions:** cache and translation maintenance, barriers, accesses of system registers
  and the unprivileged loads and stores are printed as inline assembly, in their order.
- **Not supported:** SVE, SME, SM3, SM4 and memory tagging.

## ARM32

- **Code:** A32 and T32. Bit 0 of function addresses, `bx` and `blx`, and the `$a`, `$t` and `$d`
  mapping symbols select code modes and data.
- **Conditional execution:** an instruction that only computes registers keeps its block, and each
  register it writes receives a choice between the new value and its own, so that conditional moves
  read as expressions. Where one accesses memory, sets the flags or branches, a branch skips the
  instructions under that condition: one branch for a run of them within an IT block, and one for
  each instruction in A32.
- **Calls:** AAPCS. Declared 64-bit values travel in register pairs, and declared floats in core
  registers under the base standard or in s0 to s15 and d0 to d7 under its VFP variant.
- **Structures and unions:** declared ones travel as the words their storage holds: in r0 to r3,
  split between r3 and the stack, or under the VFP variant as homogeneous float aggregates in
  consecutive VFP registers. Results of up to four bytes return in r0, homogeneous ones in VFP
  registers, and others in memory at an address passed in r0. Calls of functions whose declarations
  the file holds pass and receive such values whole.
- **Results without a declaration:** a function returns floats or doubles in VFP registers where
  every return leaves values there, and either it does not read them again or its callers read them
  after the call. More than one are a structure such as `vlk_results_double_double`. How callers read
  the words of a register pair follows the byte order: on big-endian targets the high word is first.
- **Floating-point status:** the condition and saturation flags are register variables. A function
  that reads them starts from the register's value, read with inline assembly as other reads and
  writes of the register are. VFP arithmetic is taken to run with the register's defaults. After a
  write in the same block, VCVTR rounds as the written value says, and other arithmetic that the
  written rounding, flushing or NaN handling would change is unsupported.
- **System instructions:** reads and writes of special registers, `cps` and coprocessor accesses are
  printed as inline assembly, in their order. The flags of a status register that the function sets
  itself come from its variables. A write that may replace registers, such as one of `msp` or of the
  processor mode, is unsupported where the function reads such a register afterwards.
- **Calls into the system:** `svc`, `hvc` and `smc` are printed as inline assembly, beside a note
  that the registers they take and give back are not known.
- **Exclusive accesses:** the loops around `ldrex` and `strex` become atomic operations, and those
  that fit none are printed as inline assembly.
- **Not supported:** some SIMD instructions, returns from exceptions, and changes of the byte order.

## RISC-V

- **Code:** RV64GC (the base integer instructions with the M, A, F, D and C extensions) and the bit
  manipulation extensions Zba, Zbb and Zbs. RV32GC shares the decoder and lifter.
- **Addresses:** `auipc` and `jalr` pairs resolve to the address they name, linkage stubs carry the
  names of their imports, and `gp` reads as the address of `__global_pointer$`.
- **Calls, 64-bit:** LP64D: integers in `a0` to `a7`, floats in `fa0` to `fa7`, further arguments on
  the stack.
- **Calls, 32-bit:** ILP32D: a 64-bit integer takes two registers in a row, or the last register and
  the first stack word, and is aligned to eight bytes on the stack.
- **Rounding:** float arithmetic whose instruction names a rounding other than to nearest, ties to
  even, calls a helper that sets the mode and restores it. For ties away from zero, which C has no
  mode for, the helper is inline assembly.
- **Control and status registers:** accesses are printed as inline assembly.
- **Division:** division by zero is undefined in the printed C, as it is in C.
- **Not supported:** other extensions, such as vectors, do not decode. Go's own calling convention is
  not modeled, and no library signatures are bundled.

## MIPS

- **Code:** MIPS32 release 2, integer and floating point, and release 6 in ELF files whose header
  names it. A branch and its delay slot are lifted together, the slot first, and the two halves of an
  unaligned word access become one load or store. MIPS64 shares the decoder and lifter: word
  operations sign-extend their results to 64 bits, and the float registers are 64 bits wide.
- **Calls, 32-bit:** o32: four integer arguments in `a0` to `a3`, the rest on the stack past the
  sixteen bytes kept for those four, and 64-bit values in two registers or stack words. Floats go in
  `f12` and `f14` while every argument before them is a float, otherwise in general registers or on
  the stack, where a float is printed as its bits. A float result is in `f0`.
- **Calls, 64-bit:** n64: eight arguments in `a0` to `a7` or, for a float, in `f12` to `f19` at the
  same position, and the rest on the stack in doubleword slots. Results are in `v0`, with a second
  word in `v1`, or in `f0`.
- **Position-independent code:** calls and jump tables through the global offset table are resolved
  to the functions or imports its entries name. For an object file, the loader builds that table from
  the relocations and lays the object out from 0x10000; on MIPS64 its entries are doublewords and gp
  is set to the table's start.
- **Float control register:** it is taken to hold its default, rounding to nearest, and reads or
  writes of it are printed as inline assembly.
- **Traps:** a trap on a zero divisor beside its division is left out, and additions that trap on
  overflow are treated as wrapping.
- **Not supported:** instructions of other coprocessors.

## PowerPC

32-bit, big-endian.

- **Condition register:** each of its 32 bits is a separate register, so the record forms, compares
  and condition register logic are lifted bit by bit. `mfcr` followed by a mask of single bits
  becomes a read of those bits.
- **Floats:** a float register holds a double, and single-precision operations round to single. A
  store of a single, such as `stfs`, is taken to store a value already rounded, as compilers have it:
  a double that is no single is printed rounded to nearest, where the processor drops the bits that
  do not fit.
- **Calls:** System V ABI: integers in `r3` to `r10`, floats in `f1` to `f8`, further arguments on
  the stack from 8 bytes above the stack pointer, and 64-bit integers in an aligned pair of
  registers, high word first. The stack frame link and the save of the link register are left out.
- **Position-independent code:** the global offset table address that a `bcl` and `mflr` pair
  computes is followed to the functions and data its entries name. The call stubs the linker puts
  after the code carry the names of their imports.
- **Division:** division by zero and overflowing division are undefined in the printed C.

## PowerPC64

The registers and condition bits are those of 32-bit PowerPC, widened to 64 bits.

- **Code:** little-endian ELF files under the ELF v2 ABI, and raw code in either byte order.
- **Vector-scalar registers:** each is two doubleword registers. The float registers are the first
  doublewords of `vs0` to `vs31`, and `v0` to `v31` are `vs32` to `vs63`. The scalar float,
  conversion, move, load and store instructions of the set are lifted, as are the whole-register
  logical, merge, splat, permute, pack, shift, rotate, lane integer, single- and double-precision and
  fused arithmetic, and compare instructions.
- **Vector instructions on elements:** sums, products and averages of other widths, saturating and
  carrying arithmetic, bit counts, AES, SHA-2, `vpmsumd`, and the loads and stores of elements in
  each order.
- **Calls:** each argument has a doubleword position: an integer goes in `r3` to `r10` by its
  position, a float in the next of `f1` to `f13`, and the rest on the stack from 96 bytes above the
  stack pointer. Results are in `r3` and `r4`, or in `f1`.
- **TOC pointer:** a function starts at its global entry, whose `addis r2, r12` and `addi r2, r2`
  pair sets up the TOC pointer in `r2`; a call lands on the local entry after it. The pointer that
  pair computes resolves TOC-relative addresses to the data and strings they name. `r2` keeps it
  throughout, as callers restore it after calls, and the linker's call stubs, which load their target
  from the TOC, carry the names of their imports.
- **Padding:** the zero words a compiler leaves after a function are not code.
- **Not supported:** big-endian ELF files of the older ELF v1 ABI are rejected. The float
  instructions of the older vector set, such as `vaddfp`, treat small numbers as a mode the code
  does not show, and decimal and 128-bit carrying arithmetic is not lifted.

## WebAssembly

[wasm.rs](../crates/analysis/src/lift/wasm.rs) lifts the core instruction set of 32-bit modules with
multiple values, sign extension, saturating float-to-int conversion, bulk memory, mutable globals and
128-bit vectors.

- **Locals and operand stack:** each local and each stack slot is a register. A first pass over the
  body gives every instruction its stack height and every branch its target, so the stack's values
  move as registers do, and a branch copies the values it carries to the slots its label expects.
- **Calls:** arguments and results travel in the transfer registers `x0` to `x31`, as the callee's
  type gives them, which also gives each function its parameter and return types. A function's body
  starts by copying its parameters to its locals.
- **Stack pointer:** the global the toolchain keeps the C stack pointer in is the stack pointer
  register. A value a constant away from it, or a local that only ever holds one, stays a whole
  address so that frame slots are found. Other globals live in memory.
- **Addresses:** an address is the 32-bit operand plus the instruction's offset, without wrapping. A
  function pointer is an index into the first table, as in C compiled for the module, and an indirect
  call calls through it.
- **Conversions and memory:** the trapping float-to-int conversions are lifted as the saturating
  ones, which agree wherever they do not trap. `memory.copy` and `memory.fill` become byte loops.
- **Vectors:** a vector is two 64-bit registers, and a function takes or returns one as two integers.
  The instructions on lanes are lifted as those of the other instruction sets are.
- **Not supported:** the relaxed vector instructions, whose result the engine chooses, vectors in
  globals, and the instructions on tables and on segments that are not in memory, such as
  `memory.init`.
