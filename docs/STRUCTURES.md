# Recovered structures

Without debug information, vlk infers structure layouts from memory accesses through
pointers and prints them as C structures. The CLI's `--card` output and JavaScript's
`f.card()` include `structureLayouts` when a function has one; MCP exposes the same data
through `vlk_run_script`.

```sh
vlk --card tests/fixtures/metrics/struct_arrays.x86_64.O2.stripped.elf 0x201180
```

```js
const b = vlk.open("tests/fixtures/metrics/struct_arrays.x86_64.O2.stripped.elf");
JSON.stringify(b.getFunction("0x201180").card().structureLayouts)
```

| Field | Meaning |
| --- | --- |
| `name` | Generated C structure tag. |
| `elementSize` | Observed array stride in bytes, or `null`. |
| `minimumSize` | End of the last observed field, without trailing padding. |
| `fields` | Access views with hexadecimal `offset`, C `type` and byte `size`. |
| `sourceFields`, `sourceSize` | Declared members and size; always `null` for inferred layouts. |

The card's `structures` field holds C declarations; those from debug information are kept
apart from inferred layouts.

## How layouts are inferred

Fixed offsets and access widths give the fields. Indexed accesses and pointer steps give a
stride, which does not prove the source element size. An indexed access next to fixed
fields of other widths reaches an array inside the structure: an array member starting at
the lowest constant offset indexed with that stride, as `s->f_18[i]`. Its elements are
scalars, or structures such as `struct S1_e18` where accesses at several constant offsets
within one stride show several fields. An index says nothing of how many elements there
are, and an access at a fixed offset past the first element cannot be told from a member
after the array, so the array holds the elements that fit before the next member, any
bytes left over are a gap, and the last member is a flexible array member. Where the
constant part of an indexed access reaches past the next member, there is no array, and
the accesses read through casts. Indexed accesses of one stride form one array, even where
the source has two of the same element size. An access C could not place as a member, such
as one wide access to two adjacent fields, reads through a cast and leaves the members it
overlaps.

Direct pointer copies, calls, returns, shared static addresses and pointers loaded from
one field of a shared structure connect layouts across functions. The pointers form
classes that grow one connection at a time, those within each function first and those
through calls after them, each joined only where the fields, widths, alignments and
strides of both agree; a conflict keeps two classes apart without stopping the rest. A
field one function reads signed is signed for all of them. A parameter read only at
offset 0 that receives a pointer to a larger structure may point at its first member
rather than the structure, so it is not joined with it. A parameter or result whose
callers use it with types that conflict, while its own function shows nothing they
conflict with, is generic, as an allocator's result is, and joins none of them. Unknown
indirect calls connect nothing. Structures are shared over the connections between all
the functions of the binary, so a function prints the same declarations and numbers alone
as among the others. The first request computes them within its time limit, and a request
after one that ran out goes on from the functions it summarized; later requests in the
same process reuse them, also for the same binary opened again with the same options and
without a cache, and the analysis cache saves them for a later process. Pointers are
followed in registers as wide as the target's pointers and in frame slots whose address
never leaves the function and which only stores of that width write, as unoptimized code
keeps its variables. A slot that holds a loaded pointer, such as one read from another
structure's field, gets a structure of its own unless the code steps it. On a 32-bit
target, where addresses are computed to wrap at 32 bits, a field's address is read without
the wrap, since an object never wraps around the address space.

Fields are named after their hexadecimal offset, such as `f_c`. A tag describes the whole access
layout and stride, not a guessed class name; identical declarations are shared in the C prelude. A
pointer member of a 32-bit target is declared as `uint32_t` with its type in a comment, and a
structure the host's C compiler would lay out otherwise is declared packed, so that the offsets hold
where pointers have 64 bits. Members are unsigned unless a load extends the sign or the variables a
field is loaded into are only compared, divided or extended as signed numbers. A field as wide as a
pointer whose value the code indexes, passes for a pointer parameter or keeps in a pointer variable,
and to which only pointers are stored, is a pointer to what is read there, which can be another
recovered structure. A structure shared over several functions takes that type from all of them, and
a function that reads the field as something else casts it. Overlapping accesses that fit one
aligned cell can print as a union. None of these are claims about the source declaration. Loop
pointers into an array are written relative to the element start, so loads and stores use field
syntax, unless partial register accesses or a read before definition prevent it. Unused fields,
nested source types and unaccessed trailing bytes are not inferred.

## Accuracy measurement

`tests/metrics.rs` compares stripped structure fixtures with their DWARF counterparts, and
`tests/golden/structure_accuracy.txt` records correct, wrong and missed field offsets,
widths, types and element sizes per configuration, with every disagreement by function and
offset. It scores direct non-bit-field members of structures that pointer parameters point
to; nested aggregates are not flattened, and source unions and by-value aggregates are not
scored. A missing layout or unknown stride counts as missed, an extra field as wrong, and a
signedness difference as a wrong type. Separate source metrics measure only `sourceFields`
and `sourceSize`, where unknown counts as missed.
