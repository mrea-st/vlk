# API hashes

A program can look up the address of a function by walking a table of names and comparing their
hashes with a constant. vlk follows the call result and comparison operands
through the IR and runs the recovered hash routine on the names of known library functions: for
Windows more than 15,000 exports of 30 libraries, such as kernel32, ntdll and ws2_32, and for other
systems those of the C library. It does not identify hash routines by instruction bytes or substitute a
built-in hash formula.

Results appear in `apiHashes` in function summaries: CLI `--summary`, JavaScript
`f.summary()`, MCP `vlk_run_script`, and scripts sent to `--serve`. Each entry contains:

| Field | Meaning |
| --- | --- |
| `block`, `statement` | The position of the indirect call through the address, or of the call of the resolver when nothing calls it. It is a position in the optimized IR, not an instruction address. |
| `resolver` | The function that returns the address. |
| `routine` | The hash function for a separate hash call, or the resolver itself when vlk emulates the whole lookup. |
| `hash` | The constant compared with. |
| `candidates` | Matching names: none when no name matched, several on a collision. |
| `complete` | Whether every name was compared: those of the known functions, or those of the tables an emulated resolver walks. It is `false` when a budget stopped the evaluation, and when an emulated resolver returned at its first match. |
| `use` | What the caller does with the address: `called`, `stored` or `returned`. |

Matching names also appear in C comments; the indirect call itself stays unchanged and gets no
inferred prototype. A match identifies the export selected in vlk's model of the process; it
does not establish which module a real process loads, whether an export is forwarded, or
whether the table contains that export.

## Supported lookups

The analysis needs a direct resolver call with constant arguments whose result, with every bit
of an address, is called, stored or returned. For a separate hash function, vlk evaluates
the function on each known name, as a zero-terminated byte string, or as UTF-16 when the routine reads 16-bit characters, with
constant integer arguments.

When the hash calculation is inlined, vlk emulates the whole resolver and reads the name
associated with its returned address. This also handles a resolver that walks an ELF dynamic
symbol table, and, for Windows images, one that walks the emulated process's loader list and
module export tables; see [Windows processes](EMULATION.md#windows-processes). In this case
`candidates` holds the returned name and collisions are not enumerated. Constant stack
arguments are recovered from the call site.

A resolver is often given the library to search, which another call finds or loads. Where such an
argument is not constant, vlk passes a library that has every known function, and the name found does
not say which library the program uses.

Separate hash functions are evaluated on every architecture. Emulating a whole resolver needs a
process image for it to walk, which exists for ELF and, on x86-64 and i386, for Windows. Go images
are skipped.

A hash routine is run once for each name, with at most 10,000 IR statements for one name and
200,000,000 for all. A whole resolver may take 2,000,000, or 50,000,000 where it reads the headers of
a library. Both are run once for the same arguments, whatever number of calls there is. These budgets count work, not time, so the result does not depend on machine load.
A caller's deadline that passes during the scan makes it an error rather than a shorter result.
No host API or system call runs.

## Examples

Build the source fixtures before running these examples:

```sh
sh tests/scripts/make_api_hash_fixtures.sh
vlk --summary target/api-hash-fixtures/x86_64.O2.elf case_ror13
vlk -D target/api-hash-fixtures/x86_64.O2.elf case_ror13
```

```js
const b = vlk.open("target/api-hash-fixtures/x86_64.O2.elf");
b.getFunction("case_ror13").summary().apiHashes;
```

For MCP, pass that JavaScript as `code` to `vlk_run_script`. The fixtures cover ROR13, djb2,
FNV-1a, seeded and UTF-16 FNV-1a, CRC32, a custom hash, collisions, unknown hashes, PE export
directories, PEB walks, inlined hashes and ELF dynamic symbols, compiled as position-independent
code for x86-64, i386 and AArch64.
