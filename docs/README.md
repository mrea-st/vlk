# Documentation

## Using vlk

- [Command-line guide](USAGE.md): operations, output formats, threads, scripts and the JSON server.
- [Scripting API](../src/script/api/index.md): the JavaScript API used by scripts and MCP.
- [Input](INPUT.md): headerless code, archives, dyld shared caches, kernel collections and packed
  executables.
- [Instruction sets](INSTRUCTION_SETS.md): what is supported of each, and what is left out.
- [Saved analysis](ANALYSIS_CACHE.md): the `<binary>.vlk-cache` file.

## What vlk recovers

- [Function signatures](CALLS.md): calling conventions, parameters and call targets.
- [Structures](STRUCTURES.md): field layouts from memory accesses.
- [Library functions](LIBRARY_SIGNATURES.md): names of statically linked functions.
- [C++ classes and exception tables](CPP_CLASSES.md)
- [Windows COM](WINDOWS_COM.md): interface method calls and GUID names.
- [Go binaries](GO.md): type descriptors and interface tables.
- [Strings](STRING_DECODING.md): strings built or decoded at run time.
- [API hashes](API_HASHES.md): imports resolved by hashed names.
- [Obfuscated control flow](CONTROL_FLOW.md): constant predicates and dispatch loops.
- [Obfuscated expressions](MBA.md): mixed bitwise and arithmetic expressions.

## Searching and comparing

- [Memory queries](MEMORY.md): byte search, typed reads, standard constants, and memory functions and
  stack memory in the output.
- [Indicators](IOCS.md): URLs, domains, addresses, paths and registry keys.
- [Similar functions](SIMILARITY.md)
- [Program comparison](COMPARISON.md): differences between two versions, and copying annotations.
- [Instruction addresses](INSTRUCTION_ADDRESSES.md): which instructions a line of C comes from.

## Running code

- [Emulation](EMULATION.md): running a function, and unpacking a program.
- [Symbolic execution](SYMBOLIC.md): inputs that reach an address.

## Developing vlk

- [Architecture](ARCHITECTURE.md): the stages from binary to C, and the code of each.
- [Testing](TESTING.md): the test suite, its binaries and how to update them.
- [SMT checks](SMT_RULES.md): proofs of the rewrite rules.
- [Validation](VALIDATION.md): proofs of the rewrites applied to the test binaries.
- [Bounded verification, fuzzing and Miri](VERIFICATION.md)
