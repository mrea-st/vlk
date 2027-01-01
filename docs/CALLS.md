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
code.

## Variadic functions

A variadic declaration comes from debug information or, where the ABI's register saves tell it
apart, from the code. The function then prints with `...`, and reads of its argument list print as
`va_start`, `va_arg` and `va_end`; a list handed to another function prints as a `va_list`. Where
the reads do not fit the ABI's list, they stay plain memory reads. On targets whose argument list is
one pointer, such as Windows x64, RISC-V and MIPS, the saves alone do not tell: without debug
information the function prints with `...` where it hands the list to a library function such as
`vprintf`, and may print without it otherwise.

A call to a variadic library function takes its arguments from the format string where that is
known. For other variadic functions the arguments of a call are an estimate.

Where nothing declares an imported function, its calls together show how many arguments it takes. A
call that shows fewer, because the next register still holds a parameter of the calling function,
takes the count of the others on x86-64 System V, where a variadic call sets `al`, and on Apple's
AArch64, where further arguments go on the stack. Elsewhere the function may be variadic, and the
call is an estimate. Where a register shows that a call may pass more than it lists, the call is
printed with `/* unknown call arguments */`.

On Apple's AArch64 a call that stores arguments on the stack before its registers are full shows
that the function is variadic. It is then declared with its named arguments and `...`, so that the
output passes the others the same way when it is compiled again.

## Narrow integers in registers

Most ABIs have the caller extend an integer argument narrower than its register, and many have
the callee extend such a result:

| ABI | Arguments | Results |
| --- | --- | --- |
| RISC-V LP64 and ILP32 | types narrower than 32 bits by their signedness to 32 bits, then every 32-bit value sign-extended to the register | as an argument |
| MIPS n64 | every 32-bit value sign-extended, `unsigned int` too; narrower types by their signedness | as an argument |
| MIPS o32 | bytes and halfwords to 32 bits by their signedness | not stated |
| PowerPC ELF v2 and 32-bit System V | every type narrower than the register by its signedness | as an argument |
| 32-bit Arm (AAPCS) | types narrower than 32 bits by their signedness | as an argument |
| Apple AArch64 | types narrower than 32 bits by their signedness to 32 bits; the bits above are undefined | not stated |

A plain `char` is signed under MIPS and Apple's AArch64 ABI and unsigned under the others.
x86-64, the standard AArch64 ABI and i386 System V leave the bits above a narrow value
undefined: compilers for i386 extend them, but the ABI does not say so, and vlk assumes nothing
there. Where an ABI does not state what a callee leaves, vlk assumes nothing of the result.

Where the debug information declares a function's parameters, the function enters with those
registers extended. Where it, or else a library prototype, declares what a callee returns, a
direct call to it leaves the result extended; so does a call through the slot of an imported
function the prototype describes, and a call through a parameter the debug information declares
a pointer to a function, by the type that function returns. A type vlk infers from the code
gives nothing: it describes the value, and no caller extended a register because of it.

Once the stack and the copies are folded, each read of such a signed value whose upper bits matter,
in a comparison, an address or a 64-bit result, becomes the sign extension of its low bits, so the
passes that follow see the value's range: a loop counted up to an `int` bound compares with that
bound, not with a masked copy of it. Reads that depend on the low bits alone stay as they are. Once
the loops are counted and the ranges simplified, each such extension is read back as the value, so
the code shows the parameter or the result as declared. The range analysis also reads a test of an
extended value's low bits, or of their sign extension, as a test of the whole value.

## Parameter recovery

Parameters are recovered from what the code reads before it writes it, and a call to an internal
function writes the registers its callee may change; one the callee preserves can still hold an
argument read after the call. When the analysis that tells paths apart at a join runs out of its
state budget, vlk keeps the conservative estimate.

For Go, every call counts as writing all registers the convention lets it change, as its
compiler assumes. Go lists, for tracebacks, the registers that
pass each function's arguments; where that list is complete, a later register is neither a
parameter nor a call argument.

## Several return values

A Go function that returns several values in registers is printed as returning
`struct vlk_resultsN`, with one `int64_t` member per value (`r0`, `r1`, ...). Where a value is of
another type, the name lists the types instead, as in `struct vlk_results_double_double`. A direct call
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

Outside Go, a two-word value such as a Rust slice comes back in two registers where the convention
has two for it; a function without a declared return type is then printed as returning such a
structure when a direct caller reads the second register after the call. A return type from debug
information or a library prototype is kept, but where vlk does not know which registers a declared
structure takes, as in C++ or in Mach-O files, the code tells the results.

A function that no code calls directly may return what a call through a pointer, or of an import
nothing declares, gave it. Whether that is one register or two shows nowhere. On 64-bit targets the
function is printed with one result, without a comment, though it may return two. On 32-bit targets,
where a 64-bit integer takes both, a comment ahead of it names the second.

A result may be an argument that the function leaves in its register, as the length of a slice whose
start it moves. The code of the function does not show it: it is one where every direct call passes
something in the register and a caller uses it after the call. Without a direct call, or where the
compiler keeps other values in registers over calls it knows to leave them alone, such a result and
its parameter are not printed.

A program may be compiled to clear registers before a function returns. Where every return clears a
register that no result comes back in, a cleared register is no further result. The first integer
register counts as one where a caller reads it, or where no code calls the function directly, which
then prints `return 0` though it may return nothing.

## Calls through pointers

vlk follows function addresses stored in memory and constant data words of the target's
pointer width. A resolved call gets a `target` and is not `indirect`. Overlapping writes
discard stored values, and unknown pointers or disagreeing paths can prevent resolution.

## Limits

Without a usable declaration, counts and types are estimates, and unused source parameters
may not be recoverable. Convention names describe the analysis's model, not a guarantee
that every function follows the platform's default ABI.

For a function without callers a dropped word may stay a result: nothing shows otherwise.
