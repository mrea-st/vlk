# Comparing program versions

Compare two binaries of the same program:

```sh
vlk --compare first.elf second.elf
vlk --compare first.elf second.elf --carry-annotations
vlk --compare first.elf second.elf --project first.json --other-project second.json
```

The result is JSON with `changed`, `identical`, `onlyFirst`, `onlySecond`, `failures` and
`transfer`. Each matched pair contains the function addresses and names, the matching `rule`, a
`similarity` score between zero and one, and `cDiff` and `blockDiff` strings. Each difference is
one replacement hunk with removed lines prefixed by `-` and added lines by `+`; `blockDiff`
compares the optimized IR blocks. Empty differences mean equal text. `identical` requires equal
machine bytes and equal printed C on the same architecture, so relocations or names can put a
function in `changed`. This is a review aid, not a proof of equivalent behavior. Analysis
failures are reported with the binary side and function address.

Matching tries these rules in order:

1. `name`: an exact name or alias, including demangled symbol and debug names, identifies
   exactly one unmatched function on each side. Project renames are not used.
2. `shape`: on the same architecture, the function shape hash, numeric constants, referenced
   strings and number of callees agree, and the candidate is unique on both sides.
3. `similarity`: on the same architecture, the two are more like each other than like any other
   function, by the [similarity score](SIMILARITY.md#score) over the functions of both binaries.
   The score must be at least 0.2, what they share must weigh as much as one and a half names
   that no other function has, and every other candidate must be clearly further away. Functions
   that call, or are called by, functions already matched count as more alike, so new matches
   can establish further ones.

For `name` and `shape`, similarity is 1; it does not mean the bodies are identical. For
`similarity`, it is the score, including the matched functions around the two. Where a
function was inlined into its only caller, that caller may be matched with it.
Ambiguous functions remain unmatched. Only `name` matches across architectures.

## Carrying annotations

`--carry-annotations` reads the first project and atomically updates the second. It copies
function names and function-entry comments to matching functions. Signatures and variable
annotations require the same architecture and equal inferred calling conventions, parameter
storage and types, where recovered structures are equal if their own members are, whatever
their tags; local annotations also require identical function bytes. The names of structures
and members are copied where the place that they are known by is. Instruction
comments are copied by byte offset only for identical function bytes on the same architecture.
Code and data classifications are skipped. Declarations are copied by name, and conflicting
destination declarations block types that would change meaning.

Globals are matched by their read, write and address-reference locations in matched functions
with equal shapes and constants, which must agree uniquely in both directions. These are
heuristic matches: review global types when the data layout changes. Existing destination
annotations are never overwritten; a name already used at the destination is printed with a
suffix, as in `name_2`.
`transfer.copied` and `transfer.skipped` list source and destination targets and reasons.
Repeating a transfer copies nothing new. Transferring to the same binary or project file is
rejected.

## JavaScript and MCP

```js
const first = vlk.open("first.elf", { project: "first.json" });
const second = vlk.open("second.elf", { project: "second.json" });
const result = first.compare(second, { carryAnnotations: true });
result.changed.map(pair => ({ name: pair.first.name, rule: pair.rule, diff: pair.cDiff }));
```

Pass that script to `vlk_run_script` over MCP. Comparison analyzes every discovered function, so
allow a suitable `timeout_ms` and return a slice of the result to stay within
`max_output_chars`. A project write already in progress finishes atomically even if the time
budget expires.

## Tests

The fixtures in `tests/comparison/fixtures` contain two C versions, built for x86-64 and AArch64
with debug information and stripped; `sh tests/comparison/fixtures/build.sh` rebuilds them. `cargo
test --profile release-test --test suite -- comparison:: --test-threads 3 --nocapture` checks each
match against the debug names, prints precision and recall, and checks the diffs, ambiguous,
inlined, added and removed functions, and annotation transfer through Rust, CLI, JavaScript and MCP.
