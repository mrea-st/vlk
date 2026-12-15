# Function signatures

vlk recovers each function's C signature and its calls. Read them with
`vlk --summary BIN FUNCTION`, with `f.signature()` and `f.summary()` in JavaScript, or by
passing the same script to `vlk_run_script` in MCP:

```js
const f = vlk.open("tests/fixtures/metrics/calls.x86_64.O0.debug.elf").getFunction("sum_varargs");
({signature: f.signature(), summary: f.summary()});
```

## Signature fields

| Field | Meaning |
| --- | --- |
| `return` | Recovered C return type. |
| `params` | Named parameters in order, including stack parameters, each with `name` and `type`. |
| `parameterCount` | Number of entries in `params`. |
| `callingConvention` | Convention the analysis uses, such as `SysV`, `Win64`, `Aapcs64`, `Aapcs32` or `Cdecl`. |
| `variadic` | Whether the declaration takes further arguments. |

## Call fields

The summary's `calls` array lists calls remaining after analysis.

| Field | Meaning |
| --- | --- |
| `block`, `statement` | Block address and the call's index in it (not an instruction address). |
| `target` | Callee address, or null. |
| `indirect` | Whether the call goes through an unresolved pointer. |
| `callingConvention` | Convention of the call. |
| `argumentCount` | Number of arguments, or null when unknown. |
| `candidates` | Functions the call may reach. An empty list does not prove there is none. |
| `signature` | The callee's declaration or recovered signature, or null. |

## Where types come from

Calls to C library and system functions use declarations and type layouts from each platform's
system headers. Other functions take types from debug information, or else from the machine
code. Variadic declarations come from debug information or recognized register saves; they do
not determine the arguments of every call to an arbitrary variadic function.

## Narrow integers in 64-bit registers

The 64-bit ABIs of RISC-V (LP64), MIPS (n64) and PowerPC (ELF v2) have the caller extend an
integer argument narrower than its register to the whole register, and the callee its result.
RISC-V and MIPS sign-extend every 32-bit value, `unsigned int` too, and extend narrower types by
their own signedness; PowerPC extends every type by its own signedness. Where the debug
information declares a function's parameters, the function enters with those registers
extended; where it, or else a library prototype, declares what a callee returns, a direct call
to it leaves the result extended. A type vlk infers from the code gives neither: it describes
the value, and no caller extended a register because of it. x86-64 and AArch64 leave the bits
above a narrow value undefined, and vlk assumes nothing of them there. The 32-bit ABIs that
widen 8- and 16-bit values to their 32-bit registers are not used this way.

Once the stack and the copies are folded, each read of such a signed value whose upper bits
matter, in a comparison, an address or a 64-bit result, becomes the sign extension of its low bits, so the passes that
follow see the value's range: a loop counted up to an `int` bound compares with that bound,
not with a masked copy of it. Reads that depend on the low bits alone stay as they are. Once
the loops are counted and the ranges simplified, each such extension is read back as the value,
so the code shows the parameter or the result as declared.

## Parameter recovery

On x86 and ARM32, parameters of calls to internal functions are recovered from the registers
the callee may change; a register the callee preserves can still hold an argument read after
the call. When the analysis that tells paths apart at a join runs out of its state budget, vlk
keeps the conservative estimate.

For AArch64 and Go, every call counts as writing all registers the convention lets it change,
so save and restore code does not add parameters. Go lists, for tracebacks, the registers that
pass each function's arguments; where that list is complete, a later register is neither a
parameter nor a call argument.

## Several return values

A Go function that returns several values in registers is printed as returning
`struct vlk_resultsN`, with one `int64_t` member per value (`r0`, `r1`, ...). A direct call
reads the members it uses, and a function that returns its callee's results returns the call.
The summary's `return` is the type of the first value. The number of values is:

- for a method whose results all fit integer registers, the count from its type's method table
  (a string counts two, a slice three, a structure its fields);
- otherwise, up to the furthest result register that some direct caller reads after the call
  before writing it, counting only registers the function writes on every path to a return or
  takes as an argument;
- one, for any other function without a direct caller;
- for a call through a pointer, the number of values read after it.

A register read past the count is assigned after the call with the comment
`/* also returned by the call */`. Functions of Go's assembly convention return on the stack
and keep `/* also returns ... */`.

Under System V and AArch64, a two-word value such as a Rust slice comes back in two registers;
a function without a declared return type is then printed as returning `struct vlk_results2`
when a direct caller reads the second register after the call. A return type from debug
information or a library prototype is kept.

## Calls through pointers

vlk follows function addresses stored in memory and constant data words of the target's
pointer width. A resolved call gets a `target` and is not `indirect`. Overlapping writes
discard stored values, and unknown pointers or disagreeing paths can prevent resolution.

## Limits

Without a usable declaration, counts and types are estimates, and unused source parameters
may not be recoverable. Convention names describe the analysis's model, not a guarantee
that every function follows the platform's default ABI.
