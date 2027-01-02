# Function similarity

`--similar` ranks functions by how much their analyzed structure and references overlap with
one function, in the same binary or in another one. Scores measure feature overlap, not the
probability of a match or equivalent behavior.

```sh
vlk --similar pair_sum tests/fixtures/arm64.o --in tests/fixtures/arm64_macho.o --limit 5 --json
vlk --similar pair_sum tests/fixtures/arm64.o --limit 3
```

```js
const b = vlk.open("tests/fixtures/arm64.o", {cache: false});
const other = vlk.open("tests/fixtures/arm64_macho.o", {cache: false});
b.getFunction("pair_sum").similar({in: other, limit: 5});
```

MCP's `vlk_run_script` accepts the same JavaScript. Without `in` / `--in`, the source binary is
searched and the query function itself is excluded; naming the source binary explicitly includes
it. The default limit is 10. JSON and JavaScript return `{matches, failures}`, where each match
contains the candidate `function`, its `score`, and eight `evidence` entries; text output prints
the same feature scores and shared tokens. Addresses are strings in JSON.

## Score

A function is a set of tokens, each with a weight. The score is the weight of what both functions
have divided by the weight of what either has:

| Feature | Weight | Tokens |
| --- | ---: | --- |
| `cfg` | 0.3 | Block count, edge count, natural loop header count, histogram of incoming/outgoing degree pairs |
| `calls` | 1.0 | Resolved, demangled call target names |
| `constants` | 1.0 | IR constants that are no address in a loaded section |
| `strings` | 1.0 | Text of referenced strings |
| `operations` | 0.3 | IR statement kinds, binary operators, applied operations, loads, extensions and selects |
| `prototype` | 0.8 | Return type, number of parameters, each parameter type, variadic status |
| `nearby` | 0.3 | Calls, constants and strings of the function and of those it calls |
| `callers` | 0.1 | Calls, constants and strings of the functions that call it, if there are at most 64 |

- A token counts more the fewer functions of the searched binary have it: its weight is that of
  the feature times `ln(1 + functions / (functions with it + 0.5))`.
- A token that occurs `n` times counts `1 + ln(n)` times.
- CFG edges include exception edges. Addresses, register numbers, parameter names, calling
  conventions and the function's own name are not tokens.
- The prototype comes from analysis, without project type overrides, and recovered structures
  stand in it as their members instead of their tags.

The score ranges from 0 to 1. Each `evidence` entry has the share of its feature in what either
function has (`weight`), how much of that both have (`similarity`), and up to sixteen shared
tokens, those that count most first; the score is the sum of `weight` times `similarity`. Results
are sorted by descending score, then ascending address, with no minimum score. Scores of searches
in different binaries are not comparable, since the weights of the tokens differ.

Small unrelated functions can share a shape and prototype, and optimization, inlining,
vectorization, unresolved calls and stripped names change the ranking. A low score does not
prove different behavior. Compare the C and instructions before acting on a result.

## Index and library

`Binary::similar(addr, limit, deadline)` searches the same binary, and
`similar::search(&mut source, addr, &mut destination, limit, deadline)` another one. For
repeated queries, obtain `Binary::similarity_index`, copy a query with `Index::features`, and
call `Index::search`.

The first request builds a feature index for the open binary from the analysis cache; later
searches do no lifting. The index lives only in the session and is rebuilt after project or
signature changes. Functions that fail analysis are omitted and reported with their addresses;
failure to analyze the query function is an error. Indexing a large binary can exceed the
default MCP time budget; raise `timeout_ms` when necessary.

## Checks

[tests/similar.rs](../tests/similar.rs) measures hit rates at ranks one and five over all
directed pairs of variants of each C source in `tests/fixtures/metrics` and
`tests/fixtures/arm32`, across optimization levels, architectures and formats, using function
symbols as ground truth. It also checks ordering, bounds, a 5,000-candidate index and agreement
between the library, CLI, JavaScript and MCP.
