# Testing

This page lists the checks, how to run them, and how to regenerate the test binaries.

## Requirements

- Rust, in the version [rust-toolchain.toml](../rust-toolchain.toml) names, a C compiler and `make`.
- `clang` for the checks that compile the printed C.
- [uv](https://docs.astral.sh/uv/) for the Python helper scripts.
- Docker for regenerating the test binaries and for running the tests in the reference Linux
  environment.

## Running the checks

From the repository root:

```bash
export UV_CACHE_DIR=target/uv-cache
cargo test --workspace
cargo fmt --all --check
cargo clippy --workspace --all-targets --features validate -- -D warnings
```

- `cargo test --workspace` tests the `vlk` package and every crate under `crates/`; without
  `--workspace`, only the `vlk` package is tested. The `test` profile checks integer overflow and
  debug assertions that a release build leaves out. `cargo test --workspace --test suite raw_input::`
  runs the tests of one file, each a module of [suite.rs](../tests/suite.rs), and
  `cargo test --workspace --lib lift::mips32` the unit tests of one module.
- `--profile release-test` runs the tests on optimized code without the link-time optimization of
  `--release`, which takes minutes for each test binary. Build the program with it too while working
  on it: `cargo build --profile release-test` takes a third of the time and writes
  `target/release-test/vlk`, which is about 5 % slower.
- Give every command `--workspace` and choose with `--test suite`, `--lib` or `-E 'package(vlk-ir)'`
  of nextest: `-p` builds the libraries with other features, which compiles them all again. A build
  for a debugger needs `CARGO_PROFILE_DEV_DEBUG=2`.
- The tests run with the analysis cache off (`VLK_CACHE=off`, set in
  [.cargo/config.toml](../.cargo/config.toml)), so no run reads a cache an earlier
  one left beside a fixture.

## What the tests check

- **Instruction semantics.** Each lifted instruction is run on the processor and through the IR
  interpreter with many inputs, and the results must match. These tests need a host of the same
  architecture. The ARM32, x86-32, RISC-V, MIPS and PowerPC checks run in Docker containers and need a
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
  beside the IR interpreter on the function as lifted, before any optimization. Every call on both
  sides lands on an address nothing maps; the C side records it from the fault and returns the
  values the interpreter gives that call, so targets, arguments and string arguments are compared
  too, along with the result and the memory written. The loaded sections of the image are read on
  both sides, and a write to a read-only one traps. What a function and its callees take and return
  comes from their declarations, in debug information, a library prototype or a mangled name, and
  otherwise from what the machine code is seen to read and what callers are seen to use: printed
  code that leaves out a parameter, an argument or a result disagrees. Each function either agrees,
  disagrees, or is not comparable for one stated reason; printed C that does not compile fails the
  test. On x86-64 Linux each fixture has at least as many functions compared as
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
  of 8 to 64 bits by some fifty constants with clang and GCC for every target, and compares the
  printed C with the source on values around the multiples. Functions printed without a division by
  the constant of the source are right but harder to read; `target/reports/divisions_missed.txt`
  has them, and on x86-64 Linux their number for each compiler and level is the one in
  `tests/divisions_missed.tsv`. A higher number fails the test, and a lower one until it is recorded.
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
  decompiled together with all the others. Those of one Go or Rust binary share a cache file: the
  first finds nothing saved, the others what it saved. The Validate workflow runs every Go and
  Rust function.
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
SMT checks are described in [SMT checks](SMT_RULES.md).

Some printed C runs only as a program of x86-64. A Mac translates such programs. Linux on another
architecture needs the C library of x86-64 (`libc6-dev-amd64-cross`) and an emulator the kernel
starts by itself (`qemu-user-binfmt`), and skips these checks without them.

The [CI workflow](../.github/workflows/ci.yml) runs the tests on Linux x86-64 for every push. It
runs them on macOS or on Linux AArch64 only when started by hand (`gh workflow run ci.yml -f
host=macos`), for a change to host-specific code or before a release.

The Linux run has one job for the unit tests of every crate. It builds the integration tests once
and shares them among six jobs by the seconds each took in the last run that finished, so that no
job gets several of the longest. The last job also runs any test that run did not have.
[test_seconds.tsv](../tests/test_seconds.tsv) stands in when no run left its seconds, as
after a week without one. To write it again, download the `test-seconds-N` artifacts of a run:

```bash
uv run tests/scripts/test_partition.py --table test-seconds-*/test-seconds.tsv > tests/test_seconds.tsv
```

The files of `tests/` are modules of one test binary, [suite.rs](../tests/suite.rs), so that the
libraries are linked for them once; a new file needs a `mod` line there. `tests/validate.rs` is a
binary of its own, since it needs the `validate` feature.

The [rewrite validation](VALIDATION.md) (`tests/validate.rs`) is too long for every change. The
[Validate workflow](../.github/workflows/validate.yml) runs it when started by hand on `work`, where
the commits of `main` come from:

```bash
gh workflow run validate.yml --ref work
```

It splits the fixtures over parallel jobs with `VLK_VALIDATE_SHARD`, and the kept answers make the
next run shorter. A fixture that would keep one job busy too long is split by function into shares,
which several jobs run. The jobs are made even by the time each share took in the last run of the
same kind. A share that run did not have counts by
[validate_seconds.tsv](../tests/validate_seconds.tsv), which also decides how many shares a fixture
has:

- A row gives the seconds of a run without kept answers. Update it from the progress lines, adding
  those of all its shares, when the fixture grows or is added; leave it as it is where the line says
  that many answers were found kept.
- A fixture built from the same code as another, as a stripped copy, names that one in the third
  column. It runs right after it in the same job, where the answers kept from it leave little to
  check, and its row gives the seconds of such a run.

## Updating golden files

When an output change is intended, regenerate the golden files and review the diff:

```bash
VLK_BLESS=1 cargo test --profile release-test --workspace -- --test-threads 3
git diff tests/golden
```

## Regenerating test binaries

The sources are in `tests/cases/`. The binaries are checked in so that ordinary test runs do not
need every compiler and target. To rebuild them:

```bash
docker compose run --rm fixtures
```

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

To run the test suite in the same pinned Linux environment, use `docker compose run --rm check`.

### C API type library

Regenerate the C API type library with `UV_CACHE_DIR=target/uv-cache uv run
tools/generate_type_library.py` and its Mach-O fixtures with `sh
tests/scripts/make_type_library_fixtures.sh`. `tools/generate_apple_functions.py`, run the same
way after it, lists what the frameworks and system libraries of macOS declare besides.

Generate the Windows and Linux datasets and fixtures in the reference environment:

```sh
docker compose build fixtures
docker compose run --rm fixtures uv run tools/generate_type_library.py --platform windows
docker compose run --rm fixtures uv run tools/test_generate_type_library.py
docker compose run --rm fixtures uv run tools/list_windows_exports.py
docker compose run --rm fixtures sh tests/scripts/make_type_library_fixtures.sh linux
```

`list_windows_exports.py` lists the names that the libraries of Windows export, for
[hashed names](API_HASHES.md) and the modeled process. The Windows dataset covers x86-64 and x86-32, and the Linux dataset x86-64 and AArch64. Each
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
    --clang clang-18 --sdk target/sdk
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
uv run --no-project python tools/timing.py OLD/vlk target/release-test/vlk
```

Build both with the same profile. It prints the median elapsed time, CPU time and peak memory, and
fails when the builds print different text. For the throughput on another binary:

```bash
uv run tests/scripts/throughput.py target/release-test/vlk tests/fixtures/go_probe
```

## Bounded verification and fuzzing

These run apart from the suite; see [Bounded verification and fuzzing](VERIFICATION.md).
