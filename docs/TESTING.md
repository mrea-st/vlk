# Testing

This page lists the checks, how to run them, and how to regenerate the test binaries.

## Requirements

- Rust (stable) and a C compiler.
- `clang` for the checks that compile the printed C.
- [uv](https://docs.astral.sh/uv/) for the Python helper scripts.
- Docker for regenerating the test binaries and for running the tests in the reference Linux environment.

## Running the checks

From the repository root:

```bash
export UV_CACHE_DIR=target/uv-cache
cargo build --release
cargo test --workspace
cargo fmt --all --check
cargo clippy --workspace --all-targets --features validate -- -D warnings
```

- `cargo test --workspace` tests the `vlk` package and every crate under `crates/`; without
  `--workspace`, only the `vlk` package is tested. The `test` profile checks integer overflow and
  debug assertions that a release build leaves out. `cargo test --test suite raw_input::` runs the
  tests of one file, each a module of [suite.rs](../tests/suite.rs),
  and `cargo test -p vlk-analysis lift::mips32` the unit tests of one module.
- The tests run with the analysis cache off (`VLK_CACHE=off`, set in
  [.cargo/config.toml](../.cargo/config.toml)), so no run reads a cache an earlier
  one left beside a fixture.

## What the tests check

- **Instruction semantics.** Each lifted instruction is run on the processor and through the IR
  interpreter with many inputs, and the results must match. These tests need a host of the same
  architecture. The ARM32, x86-32, RISC-V and MIPS checks run in Docker containers and need a
  `clang` with the matching target; they print a skip message when that is unavailable.
- **Optimization passes.** Every function in the test binaries is interpreted before and after
  optimization, and the results must match. [tests/golden/semantics.txt](../tests/golden/semantics.txt)
  records how many runs were compared or left unfinished, and lists no mismatches.
- **Recompilation.** The printed C of each test function is compiled and run, and its register
  results, memory effects and calls are compared with the IR interpreter; a stub stands for each
  callee and returns what the interpreter gives that call. Every qualifying function must
  compile and behave as the IR does, and each comparison must run at least a set number of
  functions. How many qualified and ran, and why the others were left out, is written to
  `target/reports/recompile.txt` and `target/reports/recompile_memory.txt`.
- **Execution.** [execution.rs](../tests/execution.rs) runs the printed C of every function of the
  64-bit little-endian test binaries, and on x86-64 Linux of the i386 ELF ones as a 32-bit program,
  beside the IR interpreter on the function as lifted, before any optimization. Every call on both sides lands on an address nothing maps; the C side records it
  from the fault and returns the values the interpreter gives that call, so targets, arguments and
  string arguments are compared too, along with the result and the memory written. The loaded
  sections of the image are read on both sides, and a write to a read-only one traps. What a
  function and its callees take and return comes from their declarations, in debug information, a
  library prototype or a mangled name, and otherwise from what the machine code is seen to read and
  what callers are seen to use: printed code that leaves out a parameter, an argument or a result
  disagrees. Each function either agrees, disagrees, or is not comparable for one stated reason;
  printed C that does not compile fails the test. On
  x86-64 Linux each fixture has at least as many functions compared as
  `tests/execution_compared.tsv` records. The functions known to disagree are listed with their
  reasons, and a listed one that agrees fails the test until its line is removed. The fixtures run
  in four parts, each a test of its own; part N's report goes to `target/reports/execution_N.txt`,
  and `target/reports/correctness_N.tsv` gives one row per function, with the reason of one not
  compared, beside the rewrite validation's verdicts when `target/validate-verdicts.tsv` exists. A
  run of the compiled C is bounded by processor and wall time, and one past either is not compared.
  For binaries outside the repository, list them in `VLK_EXECUTION_BINARIES` and run the ignored
  test `printed_code_of_other_binaries_runs_as_their_machine_code_does`.
- **Every target against the source.** [targets.rs](../tests/targets.rs) writes the meaning of
  functions from several test sources in Rust and runs them on every build of those sources,
  32-bit, big-endian and WebAssembly ones included, with arguments placed as each calling
  convention places them. The code as lifted and as analyzed must give the source's results and
  write the source's bytes in the target's byte order. The printed C of the functions the
  recompilation comparisons leave out is compiled and run against the same results. A function a
  build compiled to a library routine the build leaves undefined, such as `memset` or a division
  helper, is not checked there.
- **Calling conventions.** [abi_probes.rs](../tests/abi_probes.rs) builds small sources for each
  target and checks what the printed C passes, returns and reads, by running it where this host
  can. Its `KNOWN` list, like the one in targets.rs, names the cases vlk gets wrong and why; a
  listed case that comes right fails the test until its line is removed.
- **GCC's optimized code.** [gcc_probes.rs](../tests/gcc_probes.rs) builds one source with GCC for
  i386, ARM, x86-64 and AArch64 at three levels, compiles the printed C for this host and compares
  the two on random values. A target without a compiler is skipped with a message. MIPS, PowerPC
  and RISC-V are checked with clang only.
- **Divisions by constants.** [divisions.rs](../tests/divisions.rs) builds quotients and remainders
  of 8 to 64 bits by some fifty constants with clang and GCC for every target, requires the printed
  C to divide by the constant of the source, and compares the two on values around the multiples.
- **Interfaces.** [interfaces.rs](../tests/interfaces.rs) runs a set of scripts through the
  script engine, the CLI's `--run`, the MCP server's `vlk_run_script` and `--serve`, and requires
  the same output and errors from each; it also requires each MCP analysis tool to return what
  the script it stands for returns, and to report an error exactly when that script's result is
  one. The other tests use the script engine and the CLI alone.
- **Running against the source.** The functions of
  [functions.c](../tests/cases/source_functions/functions.c), built for eleven targets with
  and without optimization, are decompiled, compiled again and run beside the source on the same
  arguments; results and written buffers must match. Of the 32-bit targets, two of them
  big-endian, only the functions of integers run, as addresses of the host do not fit them.
- **Compiling every function.** A check compiles the printed C of every function in every test
  binary together with the standard headers. It is split into four tests,
  `every_fixture_function_compiles_0` to `_3`, so that CI runs the parts on different jobs.
  Another prints some binaries as one program each; the errors that keep one from compiling are
  listed with their reasons, and any other, or a listed one that is gone, fails.
- **One function at a time.** [single_request.rs](../tests/single_request.rs) decompiles each
  function of two C++ and a C test binary, and a sample of those of a Go and two Rust test
  binaries, from a binary opened only for it, and compares the C with that of the same function
  decompiled together with all the others. The Validate workflow runs every Go and Rust function.
- **Golden output.** `tests/golden/fixtures/` holds the function list and the printed C of each
  test binary, and `tests/golden/readability.txt` its readability counts (lines, variables, casts,
  gotos). Review every change to these files. Finer counts go to reports in `target/reports/`,
  which no test checks and CI shows in the job summary.

`VLK_TEST_CC` chooses the compiler for the C checks (default `clang`). Newer compilers reject
some conversions older ones accept, so the
[Newer compiler workflow](../.github/workflows/compilers.yml) compiles every function with the next
clang once a week.

Checks that need a tool that is not installed (an SMT solver, a cross compiler, Docker, Wine)
print a skip line and pass. Set `VLK_REQUIRE_TOOLS=1` to make them fail instead, as CI does. The
SMT checks are described in [SMT_RULES.md](SMT_RULES.md).

The [CI workflow](../.github/workflows/ci.yml) runs the tests on Linux x86-64 for every push. It
runs them on macOS or on Linux AArch64 only when started by hand (`gh workflow run ci.yml -f
host=macos`), for a change to host-specific code or before a release.

The Linux run builds the tests once and shares them among five jobs by the seconds each took in the last run that
finished, so that no job gets several of the longest. The last job also runs the tests of the
binaries too short to be listed, whose seconds count as its share, and any test that run did not
have. [test_seconds.tsv](../tests/test_seconds.tsv) stands in when no run left its seconds,
as after a week without one. To write it again, download the `test-seconds-N` artifacts of a run:

```bash
uv run tests/scripts/test_partition.py --table test-seconds-*/test-seconds.tsv > tests/test_seconds.tsv
```

The files of `tests/` are modules of one test binary, [suite.rs](../tests/suite.rs), so that the
libraries are linked for them once; a new file needs a `mod` line there. `tests/validate.rs` is a
binary of its own, since it needs the `validate` feature.

The rewrite validation (`tests/validate.rs`) is too long for every change. The
[Validate workflow](../.github/workflows/validate.yml) runs it once CI has finished on a commit to
`main`, so the two do not compete for runners, split over parallel jobs with `VLK_VALIDATE_SHARD`;
a newer commit cancels it, and the kept answers make
the next run shorter. It reports problems but blocks nothing. The jobs share the fixtures by the
seconds each took in a run without kept answers, listed in
[validate_seconds.tsv](../tests/validate_seconds.tsv); a fixture that would keep one job busy too
long is split by function into shares, which several jobs run. Update a fixture's row from its
progress lines, adding those of all its shares, when it grows or is added; leave it as it is
where the line says that many answers were found kept. A fixture built from the
same code as another, as a stripped copy, names that one in the third column: it runs right after it
in the same job, where the answers kept from it leave little to check, and its row gives the seconds
of such a run.

## Updating golden files

When an output change is intended, regenerate the golden files and review the diff:

```bash
VLK_BLESS=1 cargo test --release --workspace -- --test-threads 3
git diff tests/golden
```

## Regenerating test binaries

The sources are in `tests/cases/`. The binaries are checked in so that ordinary test runs do not
need every compiler and target. To rebuild them:

```bash
docker compose run --rm fixtures
```

To run the test suite in the same pinned Linux environment, use `docker compose run --rm check`.

This runs [make_fixtures.sh](../tests/scripts/make_fixtures.sh), which also calls the scripts for
the other checked-in groups in [tests/scripts/](../tests/scripts/), each with the clang its
fixtures were built with. It deletes nothing, so a fixture that is no longer built is removed by
hand. Mach-O executables and libraries that link the macOS SDK's libraries
cannot be built there and stay as they are: the Objective-C, AArch64 Rust, Swift, Mach-O type
library and Mach-O C++ library fixtures, built on macOS by `make_objc_fixtures.sh`,
`make_arm64_lang_fixtures.sh`, `make_swift_fixtures.sh`, `make_type_library_fixtures.sh` and
`make_cpp_fixtures.sh`.
The fixtures in `tests/fixtures/compilers/` are built by the `compilers` service in
[compose.yml](../compose.yml).
Rebuild deliberately and review the changed bytes and the recorded toolchain versions.

### C API type library

Regenerate the C API type library with `UV_CACHE_DIR=target/uv-cache uv run tools/generate_type_library.py`
and its Mach-O fixtures with `sh tests/scripts/make_type_library_fixtures.sh`.

Generate the Windows and Linux datasets and fixtures in the reference environment:

```sh
docker compose build fixtures
docker compose run --rm fixtures uv run tools/generate_type_library.py --platform windows
docker compose run --rm fixtures uv run tools/test_generate_type_library.py
docker compose run --rm fixtures sh tests/scripts/make_type_library_fixtures.sh linux
```

The Windows dataset covers x86-64 and x86-32, and the Linux dataset x86-64 and AArch64. Each
target's signatures, structure sizes, alignments and field offsets are checked by its compiler,
and function pointer fields are checked for type compatibility, including calling conventions.
Fields whose types or alignment cannot be represented remain padding. The datasets hold
declarations only: function types, calling conventions, structure layouts and constant values,
without header text. The Windows header license notices are in
[windows.LICENSE](../crates/prototypes/src/prototypes/windows.LICENSE).

The Linux dataset also lists the headers that declare each function, variable, type and record
when compiled with the default feature macros, as printed C is compiled, those that also declare
it on macOS first. Printed C takes the library's types and variables from these headers. A record
it defines, or a function it declares without parameters, gives way to the declaration of a header
the code includes, which it could conflict with. The macOS order needs a copy of the macOS SDK's
`usr/include` and `SDKSettings.json` inside the repository, here `target/sdk`:

```sh
docker compose run --rm fixtures uv run tools/generate_type_library.py --platform linux \
    --clang clang-18 --sdk target/sdk --output crates/prototypes/src/prototypes/linux.json
```

The script API returns these layouts as data, including method parameters, result types and
calling conventions:

```js
const b = vlk.open("tests/fixtures/type_library_windows.win64.exe");
b.libraryType("struct IUnknownVtbl");
```

## Performance

To compare builds on fixed requests, for one function, for whole binaries and with a cache:

```bash
uv run --no-project python tools/timing.py OLD/vlk target/release/vlk
```

It prints the median elapsed time, CPU time and peak memory, and fails when the builds print
different text. For the throughput on another binary:

```bash
uv run tests/scripts/throughput.py target/release/vlk tests/fixtures/go_probe
```

## Optional bounded verification, fuzzing and Miri

These checks are separate from the default suite. They need Kani, nightly Rust with Miri,
`cargo-fuzz` and uv. All commands use this checkout's `target/`; do not share it between
checkouts.

```sh
sh tests/scripts/verify.sh kani
sh tests/scripts/verify.sh fuzz
sh tests/scripts/verify.sh miri
# Run all three, retaining failures from each:
sh tests/scripts/verify.sh all
```

On Linux, [verify.sh](../tests/scripts/verify.sh) waits while the one-minute load exceeds twice
the number of processors. It uses five build jobs and five test threads; set
`CARGO_BUILD_JOBS=2` on smaller machines. Up to `CARGO_BUILD_JOBS` harnesses run at once, each
with a 300-second solver timeout, and a timeout is a failure, not a proof. Select one harness with
`cargo kani -p vlk-loader --lib --harness instruction_word`. Results are saved to `target/verification/kani.json`.

### Kani harnesses

Every harness is behind `cfg(kani)`. Kani checks panics, arithmetic overflow and memory access,
with unwinding assertions enabled. A pass establishes only the bounds and preconditions listed
below, not safety for arbitrary binary sizes or for the whole decompilation pipeline. Each harness
also has reachability goals for its boundary cases; an unreachable goal is not evidence that the
case was checked.

Object readers and debug-information parsers:

| Harness | Input domain and checked property |
| --- | --- |
| `elf32_tables`, `elf64_tables` | Fixed ELF header, a null section and one arbitrary section with 0–24 data bytes; raw section data and REL/RELA arrays. |
| `pe32_tables`, `pe64_tables` | Fixed PE layout, one section, 0–1 COFF relocations, arbitrary section offsets and sizes. |
| `macho32_tables`, `macho64_tables` | One segment command and section, 0–1 relocations, arbitrary offsets, addresses and sizes. |
| `instruction_word` | 0–8 bytes, every offset; succeeds exactly when four bytes fit and returns their little-endian value. |
| `image_ranges` | 0–16 bytes, every base, offset and size; exact range success, length and bytes. |
| `relocation_words` | 0–16 bytes, every offset and 32/64-bit value; valid writes read back, invalid writes change nothing. |
| `aarch64_relocation` | Any instruction, PC and target; CALL26 keeps the opcode and encodes the modular displacement. |
| `leb_readers`, `leb_round_trip` | 0–10 arbitrary bytes, and every `u64`; exact LEB128 values and consumption, overflow and truncation rejected. |
| `encoded_pointers` | 0–16 bytes, every base and encoding, 4/8-byte widths; exception pointer decoding with sign extension, PC-relative addition and overflow rejection. |
| `codeview_records` | 0–16 bytes and every length; exact slices, bounded numeric reads and record counts. |
| `dwarf_units` | Prefixes of a 12-byte DWARF32 version-4 unit; success exactly for the complete unit, with exact header fields. |
| `unwind_entries`, `unwind_fde32`, `unwind_fde64` | One version-1 CIE, and one 32- or 64-bit FDE; fields match and iteration terminates. |
| `bit_fields` | Every 64-bit value and width 1–64; masks, low bits and sign extension. |
| `vector_window` | Every pair of 64-bit constants and offsets 0–63; agrees with a 128-bit shift. |
| `chained_pointer_*` | One eight-byte chained fixup pointer per format (1, 2, 6, 7, 9, 10, 12) with arbitrary payload and base; rebase value, authentication, bind ordinal and addend, and termination. |
| `chained_pointer_links` | All seven formats with zero payloads; traversal through two pointers and termination. |
| `export_trie_limit` | An unending export iterator; the entry limit yields values below `MAX_EXPORTS`, then stops. |
| `go_table_walk` | At most two Go function entries, 0–16 data bytes, 0–8 name bytes, every text base; bounded output and nonwrapping addresses. |
| `go_table_offsets` | One entry with every offset and text base; exact acceptance and output. |

The ELF checks do not build symbol tables or relocation maps, and the PE checks do not call
section-name lookup. These harnesses do not cover arbitrary section counts, big-endian objects,
compressed debug data, DIE traversal, executing unwind instructions, applying every format's
relocations, whole-file fixup application or export-trie decoding; normal tests such as
[crates/loader/src/loader/macho/fixups/tests.rs](../crates/loader/src/loader/macho/fixups/tests.rs)
and `cyclic_export_tries_finish_loading` exercise those paths.

UPX decoding and Windows page ranges:

| Harness | Input domain and checked property |
| --- | --- |
| `field_reads` | 8 bytes, every offset and length; a field is returned exactly when it lies inside the input. |
| `checksum_chunk_cannot_overflow` | One byte added anywhere in a 5552-byte checksum chunk; no addition overflows before the sums are reduced. |
| `image_writes`, `image_copies` | 8-byte image, every offset; writes and copies succeed exactly inside the image and change nothing else. |
| `image_strings_and_offsets` | 8 bytes, every offset; strings end at their first zero byte, and image offsets are returned exactly when the address is not below the base. |
| `headers_from_arbitrary_bytes` | 312 bytes; an accepted PE header has its section table and data directories inside the input. |
| `bit_reads` | One NRV bit read and integer extension; bits are 0 or 1 and positions stay inside the input. |
| `match_copies` | A 0–4 byte block and every match distance and length; accepted matches fit and copy from the given distance. |
| `x86_branch_filters` | Filters 0x26, 0x46 and 0x49 on lengths 0–12; decoding does not panic. |
| `arm_branch_filter`, `aarch64_branch_filter` | Filters 0x50 and 0x52 on lengths 0–13; decoding undoes the packer's transform. |
| `page_ranges_cover_the_request` | Every 64-bit address and size; a range is page aligned and covers exactly the pages of the request. |

The NRV harnesses check single decoder steps, not whole streams. The x86 filter's call addresses
are checked instead by unpacking files packed with each filter and comparing them byte for byte
([upx_builtin.rs](../tests/upx_builtin.rs)). The ELF header reader, LZMA decoding and whole-file
reconstruction have no harness and are covered by the UPX regression tests.

Jump tables, PLT slots and value ranges:

| Harness | Input domain and checked property |
| --- | --- |
| `case_values_name_the_checked_value` | Every width, constant, limit and bounds check; the values that pass are exactly the case positions. |
| `table_entries_stay_in_the_address_space` | Every table address, position and entry size; entry addresses do not pass 2^64. |
| `absolute32_entries_follow_32_bit_addresses` | Every table constant and positions 0–4095 of a 4-byte address table. |
| `referenced_addresses_follow_the_encodings` | RIP-relative `lea` and every ADRP/ADD pair give the referenced address. |
| `aarch64_slots_follow_adrp_and_ldr` | Every ADRP/LDR pair gives the slot address. |
| `facts_keep_every_member`, `joins_and_meets_are_sound` | Value-range facts keep every value they describe through construction, joins and meets. |
| `sums_are_sound`, `differences_are_sound`, `bitwise_operations_are_sound` | Sums, differences, AND, OR and XOR keep every possible result, including wrapping. |
| `left_shifts_are_sound`, `right_shifts_are_sound`, `signed_right_shifts_are_sound` | The same for shifts. |
| `remainders_are_sound`, `signed_remainders_are_sound`, `truncations_and_sign_extensions_are_sound` | The same for remainders, truncation and sign extension. |
| `decided_comparisons_hold_for_every_member` | A comparison the facts decide has that outcome for every member. |
| `*_refines_soundly` (eleven harnesses) | Refining a fact by a condition keeps every member that satisfies it. |
| `swapped_and_inverted_comparisons_agree` | Swapping operands or inverting a condition keeps the outcome. |
| `constrained_reads_keep_every_member` | A constrained read keeps every value that meets the constraint. |
| `a_mask_of_every_possible_bit_keeps_a_compared_sum` | A mask keeping every bit a fact allows is the value, and a 64-bit comparison of a sum, wrapping or not, holds without it as with it. |

Products, quotients and high products have no harness, because the solver did not finish on
64-bit multipliers and dividers. The test `every_operation_keeps_the_values_it_can_produce`
checks them on sampled facts instead.

### Fuzz targets

[fuzz/](../fuzz/) has the targets `open`, `functions`, `decompile`, `script_request` and
`mcp_request`. `open` uses the real loader for every format, and the listing and decompilation
targets use `service::Binary`; decompilation prints the first four functions, without a clock, so
that an input gives the same run every time. The request targets exercise the real script-request type and MCP dispatch, with
supplied JavaScript replaced by an empty script and paths removed.

```sh
UV_CACHE_DIR=target/uv-cache uv run --no-project tests/scripts/fuzz.py --seed-only
UV_CACHE_DIR=target/uv-cache uv run --no-project tests/scripts/fuzz_runner_test.py
# Select one target, or omit its name for all five:
sh tests/scripts/verify.sh fuzz open --seconds 60 --quiet 120 --rounds 20
cargo +nightly fuzz build --target-dir target/fuzz
```

Seeds come from the binary fixtures of at most 65536 bytes, plus JSON request examples. Each
target runs in 60-second rounds with a 10-second input timeout, a 2048 MiB memory limit,
AddressSanitizer, debug assertions and overflow checks. The leak check skips the one-time
allocations named in [fuzz/lsan.supp](../fuzz/lsan.supp), which needs `llvm-symbolizer` on `PATH`.
The runner stops after 120 seconds of rounds without new coverage, then minimizes the corpus;
reaching 20 rounds without that fails the run. Per-round coverage is recorded under
`target/verification/fuzz/`. Inputs that crash or time out stay in `fuzz/artifacts/`; replay one
with `cargo +nightly fuzz run TARGET ARTIFACT` and add a normal regression test before fixing the
cause.

### Unsafe blocks and Miri

Explicit unsafe blocks are in [src/main.rs](../src/main.rs) (`exit_on_closed_pipe`),
[crates/analysis/src/lift/hardware/aarch64.rs](../crates/analysis/src/lift/hardware/aarch64.rs)
(signal handling, executable pages and inline assembly for the instruction tests, built only on
macOS AArch64), [crates/loader/src/loader/packed.rs](../crates/loader/src/loader/packed.rs)
(resource limits and memory queries for the external decoder process) and
[crates/loader/src/loader/bytes.rs](../crates/loader/src/loader/bytes.rs) (mapping a sealed
snapshot of the input).

Miri cannot run generated native code, inline assembly or the `signal` foreign function. The
runner runs the instruction-word, LEB128-overflow and CodeView-record unit tests under Miri, and
reports the unsupported-operation result of the closed-pipe signal test. Passing these tests does
not verify the unsafe blocks above or foreign code in dependencies.
