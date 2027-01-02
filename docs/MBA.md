# Mixed bitwise and arithmetic expressions

The default analysis simplifies expressions such as `(x ^ y) + 2 * (x & y)`
to `x + y`, `x + y - 2 * (x & y)` to `x ^ y`, and
`(x | y) + (x & y) - y` to `x`. Constant cancellation, constant scaling,
and products of these sums use the same normalization.

The normalizer looks at an expression as a function of up to six values: registers, and
whatever else a bitwise operation takes as a whole, such as a product or a shifted value. Each
bitwise function is a sum of AND terms, so the expression becomes one sum of products of such
terms in wrapping arithmetic. From that sum it looks for a shorter expression:

- bitwise functions of three values or fewer have their shortest form from a table; those of more
  values are taken apart one or two at a time
- sums are tried as one, two or three such functions with coefficients and a constant
- products are written with their most common factor outside
- a function that takes each bit from one of two values is written `a & m | b & ~m`, though
  `b ^ m & (a ^ b)` is shorter

This is a bounded search, not a guarantee of the shortest possible expression. An expression is
replaced only by one with fewer operations.

- Parts that the same block computed into registers before are followed, also where a register
  was written again since.
- Only the bits that count are looked at, so arithmetic on 32 bits in 64-bit registers is
  simplified as such.
- Memory reads, calls, division and machine operations are never removed or repeated.
- A search ends at 20,000 nodes, depth 1,000, 128 terms or four factors. What is not simplified
  as a whole is tried in parts.
- Arithmetic without bitwise operations stays as it is, as does a write of part of a register.
- Arithmetic with nothing but complements is replaced only if a register is read less often or
  no number is left, which keeps scaled array indexes such as `base + (~index) * size + offset`.

No solver runs during normal analysis.

CLI cards (`vlk --card app mba_add`), JavaScript cards and function summaries,
and scripts run through MCP expose `simplification.mbaExpressionsSimplified`.
This counts accepted expression replacements during analysis; it does not count
source functions or identities already removed by the compiler. `simplified`
is true when any expression, predicate or dispatcher was simplified.

```javascript
const f = vlk.open("app").getFunction("mba_add");
[f.card().simplification, f.summary().simplification]
```

The fixture source is `tests/cases/mba/expressions.c`.
`sh tests/scripts/make_mba_fixtures.sh` builds x86-64 and AArch64 objects
at `-O0` and `-O2`. `cargo test --profile release-test --test suite -- mba:: --test-threads 3`
compiles printed C at both optimization levels and compares it with native source
and independent unsigned formulas, including boundary inputs. The same test checks
the CLI, JavaScript and MCP data. The [SMT checks](SMT_RULES.md) describe the
normalizer's symbolic checks and their limits.
