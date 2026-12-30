# SMT checks

vlk uses the Z3 SMT solver to check that its rewrites preserve meaning. There are two kinds of
check:

- **Rule checks**, described on this page, are unit tests. They apply the real Rust code of rewrite
  rules to chosen expressions and prove the result equal to the input for every value of the
  symbolic registers.
- **[Validation](VALIDATION.md)** is a separate, much slower test. It checks every rewrite the
  passes apply while decompiling the test binaries, inside the function where it happens.

A rule check's name up to its first `/` names the rule. A check fails when the rule leaves every one
of its cases as it was, since proving an expression equal to itself says nothing about the rule. A
case the rule must rewrite is marked so, and one it must leave alone is asserted to stay as it is.

## Running the checks

Z3 must be on `PATH`; without it, the tests print a skip message and pass. The checks of printed C
also need Clang, whose typed syntax tree [the C model](../crates/smt/src/smt/c.rs) reads. The
model is written from the C standard and shares no code with the renderer. None of this is needed
to run vlk.

The rule checks are unit tests in the workspace crates, mostly `vlk-smt`, `vlk-analysis`,
`vlk-render` and `vlk-eval`, so the unit suite runs them. Those of the whole-function check are in
`vlk-validate`, which is empty without the feature `validate`:

```sh
cargo test --profile release-test --workspace --lib -- --test-threads 3
```

The checks in `vlk-smt` alone, and the integer predicate checks, run with:

```sh
cargo test --profile release-test -p vlk-smt --lib -- --test-threads 3 --nocapture
cargo test --profile release-test -p vlk-analysis --lib passes::deobfuscation -- --test-threads 3
```

Checking every applied rewrite needs the `validate` feature and takes hours; see
[Checking every applied rewrite](VALIDATION.md).

## Which code the rule checks reach

The rule checks are not listed by hand. A run measures them:
[tests/scripts/rule_coverage.py](../tests/scripts/rule_coverage.py) builds the unit tests for
source-based coverage, runs each test alone, and takes as rule checks the tests that reach the
proof step. It writes, under `target/rule-coverage/`, each function of the workspace with the rule
checks that reached it, how many functions of each module some rule check reached, and the rule
checks that reach nothing but the SMT model and the tests. It needs `llvm-profdata` and
`llvm-cxxfilt` of the LLVM that rustc uses on `PATH`:

```sh
uv run --no-project python -I tests/scripts/rule_coverage.py
```

The Validate workflow runs it weekly and shows the counts per module in its summary. Reaching a
function is not proving it: a check covers the cases it builds, and the families below are the ones
whose checks are known to fall short.

## How the rule checks work

A rule check builds the input expression tree without the simplifying constructor, calls the real
Rust constructor or pass on it, and translates both trees to SMT. The expected output is therefore
computed by the implementation on every run. Register inputs stay symbolic.

A rewrite that keeps both the value and the inferred width of an expression preserves equality in
any enclosing scalar expression. A rewrite that changes the width does not, because comparisons
and signed operations take their meaning from the operand widths, so such rewrites are also
checked inside enclosing comparisons and signed operations through the actual pass.

Rewrites of statements rather than single expressions are checked by symbolic execution.
Straight-line tests execute assignments, including destination truncation, before and after eight
real optimization passes. A second executor handles acyclic branches, switches, traps and byte
stores, and compares return values, definedness and final memory. Tests of a private frame compare
only the return value and definedness, so writes to frame slots that do not escape may disappear.

The printed C is checked as well, because the renderer can introduce its own errors. For scalar
functions, the real renderer generates the C, and Clang parses it into a typed AST that includes
implicit integer promotions and casts. The test script symbolically executes that AST as bit
vectors, with validity conditions for signed overflow, shifts and division. The result must agree
with the IR, and the C must be defined wherever the IR is defined. A separate regression compiles
with UndefinedBehaviorSanitizer enabled and runs a masked sum, a negation, negative pointer
indexes, and quotient and remainder functions with a variable divisor.

The main entry points are the `rewrite_tests` and `program` modules of `vlk-smt`, the
`division::smt_tests` module, the SMT tests of the architecture
lowering, and `compiled_assignments_and_return_conversions_are_equivalent`. All of them collect
obligations in `Proofs`. An equality must be UNSAT. `Proofs::counterexample` states a deliberately
wrong equality and requires SAT; it is a negative control showing that the check can fail, though
not every check has one. An unexpected SAT or UNSAT result, or an exhausted solver limit, fails the
test and saves the SMT query under `target/`. Every test must submit at least one nontrivial
obligation, and an unsupported operation or AST node fails the test instead of being skipped.

## What the model covers

IR arithmetic uses 64-bit modular values, and narrow registers are zero-extended reads. Signed
shifts, division, remainder and comparisons use the real operand-width calculation. Shift counts
use their low six bits. A select evaluates only the chosen alternative. Division by zero is
undefined, and a rewrite may not discard an evaluation that could fault. That is the x86 behavior.
On AArch64, ARM, RISC-V and MIPS a zero divisor gives a value instead, and the pass validation
gives it to both sides of each rewrite: a quotient of zero on AArch64 and ARM and of all ones on
RISC-V, the dividend as the remainder on those three, and any value on MIPS.

Memory is a total byte array, holding a value's least significant byte first, or its most
significant byte first in the pass validation of big-endian code. It models the values loaded, not
page faults, volatile accesses, lifetimes or C pointer provenance. The rule checks do not model
calls, atomics, arbitrary control-flow graphs or ABI object transformations.

Authenticated pointer operations on arm64e are modeled as their value on successful
authentication: the lifter gives signing, authenticating and stripping the pointer unchanged, so
both sides of a rewrite see the same value. A failed authentication faults, which the model leaves
out as it leaves out other faults; the check that compilers add after an authentication, for
processors that do not fault, always passes. A generic authentication code (`pacga`) depends on a key the IR
does not hold; it is a machine instruction whose output both sides take as the same unknown value.

Single- and double-precision constant folding uses SMT floating-point operations with
round-to-nearest-even arithmetic, and the rounding an operation or a conversion names. A conversion
to an integer names its result for a NaN and for a rounded value below or above the integer type,
each zero or one end of the type; the folds are checked for each combination an instruction set
uses at and beside the ends of 8-, 16-, 32- and 64-bit types, and comparison flags are checked for
arbitrary bit patterns, including NaNs. Floating-point exception flags, dynamic rounding modes and
processor-specific NaN payloads are not modeled, so folds that would produce a NaN are not
performed.

Rounded arithmetic in the x87 80-bit format is an unknown function of its operands' bits. Loads,
integer conversions and comparisons in that format are exact and defined on bit-vectors, and the
rewrites that turn comparisons and conversions of widened values into operations on floats are
checked against those definitions.

The constants and expression shapes in the templates form a finite corpus. An accepted obligation
holds for all values of the symbolic registers, not for every constant, tree shape, surrounding
program or renderer context. Each query is limited to 50,000,000 Z3 resource units rather than a
wall-clock time, so a busy CPU does not shrink its proof budget. These checks do not verify every
rule in the repository; [Open gaps and review order](#open-gaps-and-review-order) lists what
remains.

## Checks by area

This section describes what the rule checks prove in each area of the decompiler, and what is left
to execution tests or not checked. "All four instruction sets" means i386, x86-64, AArch64 and
ARM32.

### Arithmetic, flags and division

Recovered flag predicates are compared with independent flag formulas. Condition flags packed for
control-flow joins are checked for addition and subtraction at 8, 16, 32 and 64 bits, including
x86 parity and adjust flags; the checks do not establish which paths reach a join.

ARM32 checks call the real lowering. ADC, SBC and RSC are checked for the 32-bit result and for
overflow, with all operands and the incoming carry symbolic. RRX is checked for its result, the
flag updates with and without the S suffix, and refusal when the incoming carry is unknown.
Shifted-immediate carry extraction and long multiplication with accumulation are also checked.
Negative controls omit the incoming carry, omit the truncation of the result, or invert each flag.
These templates use a destination distinct from every input register, so a destination that
aliases an input is not checked.

Rotations and byte reversals are compared, after the real lowering, with bit-vector rotation and
byte extraction. Variable rotation counts are split by their residue modulo the width, which
covers every 64-bit count.

Integer and vector constant folding covers lane arithmetic, comparisons, shifts, saturation,
counts, interleaving, widening, narrowing and saturating packs; cryptographic operations and wide
division remain open. Saturating lane models refuse widths above 32 bits rather than approximate
them. Lane averages and high products are modeled at every width, and are proved equal, for all
inputs, to the formulas the printed helpers compute: halves plus their carry for the average, and
the scalar high product for 64-bit lanes.

Division by a constant is recognized from the values that reach a statement: over the range of the
dividend they are one quotient, whose divisor follows from its slope. The checks use the real code:

- Whether a multiplication, an addition and a shift give the quotient for a whole range is decided
  from a few dividends. An integer proof over every dividend confirms each case accepted, for signed
  and unsigned values of 8 to 64 bits, nine divisors and several multipliers, addends and shifts;
  each case refused has a dividend that refutes it.
- Quotients and remainders of signed powers of two, in the forms compilers give them, are compared
  through the pass at 8 to 64 bits.
- Remainder recognition from a given quotient is checked for signed and unsigned 32- and 64-bit
  dividends.
- The reduction of a function's statements to one quotient has no rule check of its own; the
  validation of every applied rewrite covers it where it occurs.

Integer predicates are checked in `passes::deobfuscation`.

### Casts, widths and printed C

Integer cast removal is checked for signed and unsigned intermediate conversions at 8, 16, 32 and
64 bits: an assignment or outer cast may omit an intermediate cast at least as wide as the
destination. Cast removal on assignments excludes pointer conversions and unsigned byte
destinations, since the latter can be `_Bool`. Destinations of at most 32 bits on i386 and ARM32
keep their casts, because address locals may be declared as `uintptr_t`, which is wider on a
64-bit host. Recompiling the printed C checks integer returns on all four instruction sets.

An integer converted to a pointer keeps no outer cast to 64 bits, because C compilers define that
conversion as the one to a 64-bit integer, extending the value as its type says. Loads through sums
of signed and unsigned 32- and 64-bit parameters are translated from the printed C, reading memory
as a byte array, and must read what the IR reads.

Parameters of 32 or 64 bits used in wrapping addition, subtraction, multiplication or as the left
operand of a left shift are declared unsigned when no signed operation reads them. SMT checks
compare the unsigned operations with the machine result, and recompile tests exercise boundary
values. Return signedness is not inferred from callers.

Zero counts are printed with `__builtin_clzg` and `__builtin_ctzg`, whose second argument supplies
the result for zero. They are checked at 8, 16, 32 and 64 bits, including zero inputs and narrow
operands with high bits set.

### Mixed bitwise and arithmetic expressions

These checks exercise the real normalizer and replacement search at 8, 16, 32 and 64 bits. All 256
Boolean functions of three inputs are checked, and direct symbolic checks cover linear identities
over sums, XOR and OR, constant cancellation and scaling. They are bounded templates, not a proof
for every polynomial the implementation accepts. See [MBA.md](MBA.md) for the feature.

### Frames, stack and memory

Dead-store removal, spill forwarding and parameter spill folding are checked for final caller
memory at 8, 16, 32 and 64 bits on all four instruction sets, including stores that cross the
entry stack boundary. ABI spill checks cover the Windows x64 home space, Go's register spill area
on x86-64 and AArch64, and private slots under the C ABIs.

Word joining, nested frame offsets and frame alias subtraction have symbolic checks. Rounding the
stack pointer down moves the frame by a known amount only when the mask is no finer than the
entry alignment; otherwise the frame is unknown. Calls, ABI placement, the literals the lifter
itself reads from the image and general control flow remain open here.

Offsets in recovered frame objects and array layouts have symbolic address checks with symbolic
64-bit bases and indexes, and compiled array loops check the printed functions against the C
source. Structure size, field offsets and byte stores are checked by compiled C, since the SMT
model has no C object types. Interior array pointers are checked for preserved addresses,
including 64-bit wraparound and negative adjustments.

Repeated-byte fill intervals are checked on symbolic byte arrays for store widths of 1, 2, 4 and 8
bytes and each overlap. Constant-table selection is compared with SMT array reads for 1, 8, 16 and
32 entries; compiled tests cover loads of one to eight bytes and the fallback for writable memory
and section boundaries. Arbitrary address expressions, volatile accesses, faults and C object
provenance are not proved.

### Control flow and cleanup

Parameter recovery has an acyclic template that checks whether replacing an excluded entry
register changes the return value or memory; loops and calls are outside that proof.

Cleanup chains and handler layout are checked for returned values and memory on all four
instruction sets, and compiled C checks the order of cleanup calls and a resume through `longjmp`.
A nested forward exit may copy a skipped sequence of at most three statements to the paths that
run it, adding at most eight statements. General exception dispatch and calls remain outside
these checks.

### Indirect calls

Substitution of COM vtable loads and of C++ virtual targets is checked on the real renderer
preparation of the test binaries, with symbolic registers and memory. The method's ABI and
prototype compatibility are checked by compiled execution tests instead.

### Strings and library functions

Automatic string recovery checks the extraction of known bits into stored bytes for each byte
position. String effect checks prove affine state updates and byte comparison predicates, and
finite cases check every position of the first mismatch and of the terminator, and the acyclic
comparison code the compiler produces on both architectures. Arbitrary loops, vector scans,
memory validity and faults are not proved. Native x86-64 tests check string instructions, and the
printed C is compiled and compared with the assembly.

The symbolic libc model proves its Boolean predicates, ASCII case conversion, and integer overflow
detection for bases 10 and 16 at 16, 32 and 64 bits. Execution tests solve decimal arithmetic
relations on i386, x86-64 and AArch64 and replay the inputs through native libc on Linux.
Unsigned enumeration bounds, the symbolic random generator's state update and the element count of
file reads are also proved; stream state and memory effects are left to execution tests.

### Emulation

Emulated `printf` integer widths and the terminator room of UCRT `snprintf` are proved, and
execution tests compare the formatting with the host libc. Page rounding of Windows virtual memory
is proved, including overflow. The heap allocator and the state of the Windows API are not proved.

### Unpacking

UPX branch filters are proved to round-trip addresses at 24, 26 and 32 bits, and comparisons with
reference files check byte selection and filter boundaries. Bit-stream parsing and image
reconstruction are not proved.

## Regression counterexamples

Each case below failed against the implementation before it was corrected.

| Transformation | Counterexample | Required correction |
| --- | --- | --- |
| Arithmetic shift by zero | An 8-bit `x = 0x80`; `(x + x) sar 0` is zero, not `0x100`. | Retain the arithmetic shift's truncation. |
| Merge masks under signed arithmetic | `((x & 0xff) & 0xffff) sar 1`, with `x = 0x80`, is `0x40`, not `0xc0`. | Preserve the signed operation's operand width. |
| Propagate an assigned constant | Assign all ones at 8 bits, then read 64 bits: the value is `0xff`. | Record the truncated assigned constant. |
| Print masked signed addition | Signed 32-bit `0x40000000 + 0x40000001` overflows even under `& 0xff`. | Use unsigned arithmetic when signed overflow is not excluded. |
| Print unary negation | Negating `INT64_MIN` wraps to itself in the IR but overflows signed C. | Negate without a sign, then restore a signed 64-bit result where needed. |
| Discard a 64-bit extension's high merge | Extend `((1 << 32) & ~0xffffffff) \| 1` from eight bytes: it remains `0x100000001`. | Use the full source-width mask. |
| Cancel equal faulting expressions | `(42 / 0) - (42 / 0)` cannot become zero. | Retain potentially faulting evaluations. |
| AArch64 unsigned full-width extension | `UXTX(0x100000000)` is `0x100000000`, not zero. | Preserve all 64 input bits. |
| Print signed division and remainder | `INT32_MIN / -1` and `INT64_MIN % -1` must have the IR's wrapping results; signed C overflows. | Compute at a wider signed type and narrow the result. |
| Extend a narrow quotient | Sign-extending the eight-bit result of `-128 / -1` gives `-128`, not `128`. | Restore the narrow signed result after integer promotions. |
| Print zero counts | At eight bits, `clz(254)` is zero, not 24; `clz(0)` and `ctz(0)` return the width. | Truncate to the unsigned source type and use a builtin with an explicit zero result. |

## Open gaps and review order

These rewrites have no rule check. They are gaps in the model, not claims that the
transformations cannot be proved:

- Compound update masks: scalar assignments split into separate locals and do not exercise the
  compound-update helper.
- Frame-pointer replacement: the balanced-frame tests do not save and restore the frame pointer.
- Floating mask removal and implicit integer and floating-point conversions in the renderer: the C
  model handles integer C only.
- Byte-pointer folding, named memory access, promotion of saved parameters, stack-array offsets and
  ABI object access: these need a model of C objects, bounds, aliasing and the ABI beyond the byte
  array.
- Folding of structure scales and indexes: this needs independently checked layout facts.

In general, the finite acyclic templates
do not establish arbitrary loops, calls, atomics, volatile or faulting memory, caller safety,
general range facts, or structured control flow.

The table ranks the families with open or partial checks, with the ARM32 families, in the
order to review them. Families in one row have equal priority. The order reflects how directly an
error changes the result, not a measured defect rate.

| Priority and reason | Families |
| --- | --- |
| 1. Arithmetic, comparisons and flags: a wrong value or branch changes the result. | Integer and vector constant folding; Recover overwritten comparison operand; Carry arithmetic and flags |
| 2. Casts, extensions and demanded widths: signed interpretation and discarded bits affect C results. | Remove redundant low32 view; Specialize variables to32 and drop masks; Narrow variables of sign-extended words; Remove masks/extensions and replace singletons; Narrow to demanded low bits; Division/remainder casts; Omit integer/float conversion casts; Fit return/argument type; Narrow assignment spelling; Narrow printed locals |
| 3. Shifts: carry supplies a result bit and the outgoing carry. | Rotate through carry |
| 4. Division by constants: the form a function's statements are reduced to must be the value they compute. | Reduce statements to one quotient; Quotients of high and widening products; Remainders by multiplying back |
| 5. Address folding and memory: address arithmetic needs object, alias and frame facts. | Remove unsigned-load mask; Store-to-load forwarding; Fuse load/op/store; Forward spilled variables; Replace frame pointer; Scale pointer arithmetic and spell negative offsets; Select common type/casts; Fold byte pointer arithmetic; Replace raw load by named access; Promote saved parameters; Stack addresses to array offsets; ABI object access to local object; Fold structure scales/indexes; Read immutable literal bytes; Normalize word frame addresses and aliases; Known-bit extraction into stored bytes |
| 6. Other effects, control flow and floating expressions: finite scalar templates do not establish these contexts. | Identical-operand sub/xor/and/or; Recursive expression substitution; Remove single-use definition; Inline local copy; Inline into only reader; Share repeated expression; Fold SSA assignments and branches; Remove floating mask; Drop update masks; Substitute returned copy; Inline values into structured nodes; Pair calls and results; Runtime division remainder; Find redundant copies across blocks; Replace redundant structured copies; Drop unused argument-register result bindings; Permute x86 scratch registers for signature matching |
