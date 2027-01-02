# Automatic string recovery

String recovery runs loaded instructions through the IR interpreter. It looks for text among the
bytes that each call writes, and among those that the function writes itself before a call uses
them or it returns; decoder names play no part. Each result becomes a comment
with the text and the machine instruction address. When several calls have the same target, a
unique named buffer can identify the call; otherwise the comments follow the function, because
the printed code does not keep each call's instruction address. Comments do not replace
instructions, calls or data.

```sh
vlk --strings app.elf --contains sample
vlk -D app.elf case_xor
vlk --strings app.elf --no-string-decoding
vlk -D app.elf case_xor --no-string-decoding
```

The strings result keeps the literals in the file in `strings`. Those of Rust and Go have no
terminator and lie one after the other; each ends where the code, or a pointer with its length,
says the next begins. `decodedStrings` contains the
recovered `text`, `addr` (output buffer), `function` (containing function), `site` (decoder call
or later buffer use), `decoder`, `decoderName`, `stack`, `key` (the constant argument right
after a known length, when present), `encoding`, and `evidence` (parsing functions that received
pointers into the buffer). Stack and heap addresses refer to the emulator, not a running
process. `--contains` filters results by their decoded text.

`decodedConfigurations` contains decoded JSON or delimited key/value buffers with at least two
string or integer fields, when a tokenizing, integer-conversion or formatted-scan function also
receives a pointer into the buffer. Each has the same provenance fields, the consuming functions
in `evidence`, and `fields`; JSON object paths are flattened with dots, and arrays use indexed
paths. `vlk::string_decoding::configurations` extracts these fields for other analyses,
including [indicator extraction](IOCS.md).

```js
const b = vlk.open("app.elf");
b.strings({contains: "sample"}).decodedStrings;
```

```js
const b = vlk.open("app.elf");
b.strings({decode: false}).decodedStrings;
```

```js
const b = vlk.open("app.elf");
b.getFunction("case_xor").decompile({decodeStrings: false});
```

MCP clients use these JavaScript operations through `vlk_run_script`, and `vlk_read_api`
describes their fields and options.

## Acceptance and bounds

During recovery, registers and uninitialized stack or heap bytes are unknown, and loaded data
starts from its file image. Execution before a function's entry is not reconstructed. At a branch
on an unknown value the function is run once more for the other side. A call that cannot be
followed is passed over: its result and the memory it may have written are unknown from there.
Unsupported instructions, traps, calls that never return and limits end a run. A decoder result
requires a normal return to an unchanged destination. The buffer may lie on the stack, in the heap
or in global data, and no length has to be passed.

Text must have a known terminator, or a pointer to it with its size beside it in memory, as the
strings of Rust and C++ have; the capacity of the buffer may stand between the two. It has at
least four characters and is valid UTF-8 or little-endian UTF-16, without control characters
other than tab and line breaks and with letters of one script beside ASCII. Bytes written right after the
terminator must be zero or printable too. At least half of the bytes must have been transformed;
literal bytes assembled one by one also qualify when passed to a library function that takes text
it only reads, but plain copies of loaded data do not. A copy of transformed or assembled bytes
counts as they do.

Each function has a budget of 50000 statements over all its runs, 64 KiB of written bytes, 200000 byte writes, 4096
bytes per output buffer and 64 results; the interpreter's code-size and call-depth limits also
apply. These budgets count work, not time, so the strings found do not depend on machine load. A
caller's deadline that passes during recovery makes the request fail rather than return fewer
strings. Results are cached per function. Budgets can cause misses. Go calling conventions,
unterminated buffers and strings shorter than four characters are left unchanged.

## Reproducible examples

`sh tests/scripts/make_string_decoding_fixtures.sh` builds the example functions in
`target/string-decoding-fixtures/`. Substitute `target/string-decoding-fixtures/x86_64.O0.elf` for
`app.elf` above. `cargo test --profile release-test --test suite -- string_decoding:: --test-threads
3 --nocapture` compares recovered text with the source and native execution, reports found, wrong
and missed counts per style and architecture, and runs the examples on this page.
