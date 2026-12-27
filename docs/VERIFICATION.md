# Bounded verification, fuzzing and Miri

These checks are separate from the default suite, which [Testing](TESTING.md) describes. They need Kani, nightly Rust with Miri,
`cargo-fuzz` and uv. All commands use this checkout's `target/`; do not share it between
checkouts.

```sh
sh tests/scripts/verify.sh kani
sh tests/scripts/verify.sh fuzz
sh tests/scripts/verify.sh miri
# Run all three, retaining failures from each:
sh tests/scripts/verify.sh all
```

On Linux, [verify.sh](../tests/scripts/verify.sh) waits while the one-minute load exceeds twice the
number of processors. It uses five build jobs and five test threads; set `CARGO_BUILD_JOBS=2` on
smaller machines. Up to `CARGO_BUILD_JOBS` harnesses run at once, each with a 300-second solver
timeout, and a timeout is a failure, not a proof. Select one harness with `cargo kani -p vlk-loader
--lib --harness instruction_word`. Results are saved to `target/verification/kani.json`.

## Kani harnesses

Every harness is behind `cfg(kani)`. Kani checks panics, arithmetic overflow and memory access,
with unwinding assertions enabled. A pass establishes only the bounds and preconditions listed
below, not safety for arbitrary binary sizes or for the whole decompilation pipeline. Each harness
also has reachability goals for its boundary cases; an unreachable goal is not evidence that the
case was checked.

Object readers and debug-information parsers:

| Harness | Input domain and checked property |
| --- | --- |
| `instruction_word` | 0–8 bytes, every offset; succeeds exactly when four bytes fit and returns their little-endian value. |
| `image_ranges` | 0–16 bytes, every base, offset and size; exact range success, length and bytes. |
| `relocation_words` | 0–16 bytes, every offset and 32/64-bit value; valid writes read back, invalid writes change nothing. |
| `aarch64_relocation` | Any instruction, PC and target; CALL26 keeps the opcode and encodes the modular displacement. |
| `leb_readers`, `leb_round_trip` | 0–10 arbitrary bytes, and every `u64`; exact LEB128 values and consumption, overflow and truncation rejected. |
| `encoded_pointers` | 0–16 bytes, every base and encoding, 4/8-byte widths; exception pointer decoding with sign extension, PC-relative addition and overflow rejection. |
| `codeview_records` | 0–16 bytes and every length; exact slices, bounded numeric reads and record counts. |
| `bit_fields` | Every 64-bit value and width 1–64; masks, low bits and sign extension. |
| `vector_window` | Every pair of 64-bit constants and offsets 0–63; agrees with a 128-bit shift. |
| `chained_pointer_*` | One eight-byte chained fixup pointer per format (1, 2, 6, 7, 9, 10, 12) with arbitrary payload and base; rebase value, authentication, bind ordinal and addend, and termination. |
| `chained_pointer_links` | All seven formats with zero payloads; traversal through two pointers and termination. |
| `export_trie_limit` | An unending export iterator; the entry limit yields values below `MAX_EXPORTS`, then stops. |
| `go_table_walk` | At most two Go function entries, 0–16 data bytes, 0–8 name bytes, every text base; bounded output and nonwrapping addresses. |
| `go_table_offsets` | One entry with every offset and text base; exact acceptance and output. |

These harnesses do not cover the headers and tables of object files and debug information, which
libraries read, compressed debug data, DIE traversal, executing unwind instructions, applying every
format's relocations, whole-file fixup application or export-trie decoding; normal tests such as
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
| `referenced_addresses_follow_the_encodings` | RIP-relative `lea` and every ADRP/ADD pair give the referenced address. |
| `aarch64_slots_follow_adrp_and_ldr` | Every ADRP/LDR pair gives the slot address. |
| `facts_keep_every_member`, `joins_and_meets_are_sound` | Value-range facts keep every value they describe through construction, joins and meets. |
| `sums_are_sound`, `differences_are_sound`, `bitwise_operations_are_sound` | Sums, differences, AND, OR and XOR keep every possible result, including wrapping. |
| `left_shifts_are_sound`, `right_shifts_are_sound`, `signed_right_shifts_are_sound` | The same for shifts. |
| `remainders_are_sound`, `signed_remainders_are_sound`, `truncations_and_sign_extensions_are_sound` | The same for remainders, truncation and sign extension. |
| `an_extended_value_keeps_every_member` | Facts about the low bits of an extended value keep every value the extension allows. |
| `decided_comparisons_hold_for_every_member` | A comparison the facts decide has that outcome for every member. |
| `*_refines_soundly` (eleven harnesses) | Refining a fact by a condition keeps every member that satisfies it. |
| `swapped_and_inverted_comparisons_agree` | Swapping operands or inverting a condition keeps the outcome. |
| `constrained_reads_keep_every_member` | A constrained read keeps every value that meets the constraint. |
| `a_mask_of_every_possible_bit_keeps_a_compared_sum` | A mask keeping every bit a fact allows is the value, and a 64-bit comparison of a sum, wrapping or not, holds without it as with it. |

Products, quotients and high products have no harness, because the solver did not finish on
64-bit multipliers and dividers. The test `every_operation_keeps_the_values_it_can_produce`
checks them on sampled facts instead.

## Fuzz targets

[fuzz/](../fuzz/) has the targets `open`, `functions`, `decompile`, `script_request` and
`mcp_request`. `open` uses the real loader for every format, and the listing and decompilation
targets use `service::Binary`; decompilation prints the first four functions, without a clock, so
that an input gives the same run every time. The request targets exercise the real script-request
type and MCP dispatch, with supplied JavaScript replaced by an empty script and paths removed.

The [Fuzz workflow](../.github/workflows/fuzz.yml) runs them on main most of the day and keeps the
corpus from run to run. No commit or release waits for it. A crash fails the run, whose
`fuzz-crashes` artifact holds the input.

To run them here:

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
with `cargo +nightly fuzz run TARGET ARTIFACT` and add it to `tests/data/robustness/`, or write a
regression test, before fixing the cause.

## Unsafe blocks and Miri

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
