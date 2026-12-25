# SMT checks

vlk uses the Z3 SMT solver to check that its rewrites preserve meaning. There are two kinds of
check. Rule checks are unit tests that apply the real Rust code of rewrite rules to chosen
expressions and prove the result equal to the input for every value of the symbolic registers. A
case's name up to its first `/` names the rule it checks; a check fails when the rule leaves every one of its cases as it
was, since proving an expression equal to itself says nothing about the rule. A case the rule must
rewrite is marked so, and one it must leave alone is asserted to stay as it is. A separate, much slower
test checks every rewrite the passes apply while decompiling the test binaries, inside the
function where it happens.

## Running the checks

Z3 must be on `PATH`; without it, the tests print a skip message and pass. The checks of printed C
also need Clang, whose typed syntax tree [the C model](../crates/smt/src/smt/c.rs) reads. The
model is written from the C standard and shares no code with the renderer. None of this is needed
to run vlk.

The rule checks are unit tests in the workspace crates, mostly `vlk-smt`, `vlk-analysis`,
`vlk-render` and `vlk-eval`, so the unit suite runs them. Those of the whole-function check are in
`vlk-validate`, which is empty without the feature `validate`:

```sh
cargo test --release --workspace --lib -- --test-threads 3
```

The checks in `vlk-smt` alone, and the integer predicate and dominating-guard checks, run with:

```sh
cargo test --release -p vlk-smt --lib -- --test-threads 3 --nocapture
cargo test --release -p vlk-analysis --lib passes::deobfuscation -- --test-threads 3
```

Checking every applied rewrite needs the `validate` feature and takes hours; see
[Checking every applied rewrite](#checking-every-applied-rewrite).

## Which code the rule checks reach

The rule checks are not listed by hand. A run measures them:
[tests/scripts/rule_coverage.py](../tests/scripts/rule_coverage.py) builds the unit tests for
source-based coverage, runs each test alone, and takes as rule checks the tests that reach the
proof step. It writes, under `target/rule-coverage/`, each function of the workspace with the rule
checks that reached it, how many functions of each module some rule check reached, and the rule
checks that reach nothing but the SMT model and the tests. It needs `llvm-profdata` and
`llvm-cxxfilt` of the LLVM that rustc uses on `PATH`:

```sh
uv run --no-project python -I tests/scripts/rule_coverage.py
```

The Validate workflow runs it weekly and shows the counts per module in its summary. Reaching a
function is not proving it: a check covers the cases it builds, and the families below are the ones
whose checks are known to fall short.

## How the rule checks work

A rule check builds the input expression tree without the simplifying constructor, calls the real
Rust constructor or pass on it, and translates both trees to SMT. The expected output is therefore
computed by the implementation on every run. Register inputs stay symbolic.

A rewrite that keeps both the value and the inferred width of an expression preserves equality in
any enclosing scalar expression. A rewrite that changes the width does not, because comparisons
and signed operations take their meaning from the operand widths, so such rewrites are also
checked inside enclosing comparisons and signed operations through the actual pass.

Rewrites of statements rather than single expressions are checked by symbolic execution.
Straight-line tests execute assignments, including destination truncation, before and after eight
real optimization passes. A second executor handles acyclic branches, switches, traps and byte
stores, and compares return values, definedness and final memory. Tests of a private frame compare
only the return value and definedness, so writes to frame slots that do not escape may disappear.

The printed C is checked as well, because the renderer can introduce its own errors. For scalar
functions, the real renderer generates the C, and Clang parses it into a typed AST that includes
implicit integer promotions and casts. The test script symbolically executes that AST as bit
vectors, with validity conditions for signed overflow, shifts and division. The result must agree
with the IR, and the C must be defined wherever the IR is defined. A separate regression compiles
with UndefinedBehaviorSanitizer enabled and runs a masked sum, a negation, negative pointer
indexes, and quotient and remainder functions with a variable divisor.

The main entry points are the `rewrite_tests` and `program` modules of `vlk-smt`, the
`division::smt_tests` module, the SMT tests of the architecture
lowering, and `compiled_assignments_and_return_conversions_are_equivalent`. All of them collect
obligations in `Proofs`. An equality must be UNSAT. `Proofs::counterexample` states a deliberately
wrong equality and requires SAT; it is a negative control showing that the check can fail, though
not every check has one. An unexpected SAT or UNSAT result, or an exhausted solver limit, fails the
test and saves the SMT query under `target/`. Every test must submit at least one nontrivial
obligation, and an unsupported operation or AST node fails the test instead of being skipped.

## What the model covers

IR arithmetic uses 64-bit modular values, and narrow registers are zero-extended reads. Signed
shifts, division, remainder and comparisons use the real operand-width calculation. Shift counts
use their low six bits. A select evaluates only the chosen alternative. Division by zero is
undefined, and a rewrite may not discard an evaluation that could fault. That is the x86 behavior.
On AArch64, ARM, RISC-V and MIPS a zero divisor gives a value instead, and the pass validation
gives it to both sides of each rewrite: a quotient of zero on AArch64 and ARM and of all ones on
RISC-V, the dividend as the remainder on those three, and any value on MIPS.

Memory is a total byte array, holding a value's least significant byte first, or its most
significant byte first in the pass validation of big-endian code. It models the values loaded, not
page faults, volatile accesses, lifetimes or C pointer provenance. The rule checks do not model calls, atomics, arbitrary
control-flow graphs or ABI object transformations.

Authenticated pointer operations on arm64e are modeled as their value on successful
authentication: the lifter gives signing, authenticating and stripping the pointer unchanged, so
both sides of a rewrite see the same value. A failed authentication faults, which the model leaves
out as it leaves out other faults. A generic authentication code (`pacga`) depends on a key the IR
does not hold; it is a machine instruction whose output both sides take as the same unknown value.

Single- and double-precision constant folding uses SMT floating-point operations with
round-to-nearest-even arithmetic, and the rounding an operation or a conversion names. A conversion
to an integer names its result for a NaN and for a rounded value below or above the integer type,
each zero or one end of the type; the folds are checked for each combination an instruction set
uses at and beside the ends of 8-, 16-, 32- and 64-bit types, and comparison flags are checked for
arbitrary bit patterns, including NaNs. Floating-point exception flags, dynamic rounding modes and
processor-specific NaN payloads are not modeled, so folds that would produce a NaN are not
performed.

Rounded arithmetic in the x87 80-bit format is an unknown function of its operands' bits. Loads,
integer conversions and comparisons in that format are exact and defined on bit-vectors, and the
rewrites that turn comparisons and conversions of widened values into operations on floats are
checked against those definitions.

The constants and expression shapes in the templates form a finite corpus. An accepted obligation
holds for all values of the symbolic registers, not for every constant, tree shape, surrounding
program or renderer context. Each query is limited to 10,000,000 Z3 resource units rather than a
wall-clock time, so a busy CPU does not shrink its proof budget. These checks do not verify every
rule in the repository; [Open gaps and review order](#open-gaps-and-review-order) lists what
remains.

## Checking every applied rewrite

To cover the rewrites that actually occur, [tests/validate.rs](../tests/validate.rs) checks every
rewrite the passes make while decompiling each test binary, inside the function where it occurs.
It needs Z3 and the `validate` feature:

```sh
cargo test --release --features validate --test validate -- --nocapture
```

A full run takes hours, most of it on the Go and Rust binaries. These environment variables
control it:

| Variable | Effect |
| --- | --- |
| `VLK_VALIDATE_FIXTURES` | Checks only test binaries whose paths contain one of its comma-separated parts. |
| `VLK_VALIDATE_WORKERS` | How many checks run at once; one per processor by default. |
| `VLK_VALIDATE_SECONDS` | Elapsed time the check of one application may take; 60 by default, `0` for no bound. |
| `VLK_VALIDATE_RETRY` | When set, checks again the applications an earlier checker left undecided. |
| `VLK_VALIDATE_CHANGED` | When set, takes the proofs of every build of the checker, and so checks only what the passes now do otherwise. |
| `VLK_VALIDATE_APPLICATIONS` | Checks only the listed applications, as a run prints them, and reuses no saved answers. Each is the entry of its function in hexadecimal and its place among the passes of that function's own analysis, as `0x1f00:12`. |

Answers are kept in `target/validate-kept/` at two levels, each under everything it depends on.
A proved application is filed under its inputs, the Z3 version and the limits, with a digest of the
checker's and the IR's source, and is reused by a build of the same source, or by any with
`VLK_VALIDATE_CHANGED`. Such a run leaves out what a stricter checker would refute, so before a
release a run without it has the current checker prove everything. Below that, Z3's
replies are filed under a digest of everything a reply depends on: the request as Z3 receives it,
which holds the query after any translation, the strategy's tactic and the work limit; the values
asked of a model; and, for Horn clauses and samples, the clauses or the seed. That file is named by
the Z3 version alone. After a change to the checker, every check runs again in full, and takes
the replies to what it asks again: a change to the checker changes what it asks, never what a
kept reply says, so it needs no version to bump by hand. Only a reply the request alone
decides is kept: unsat, sat with the values asked for, and undecided when Z3 used up the request's
own work limit or found a model over integers; one cut short by the elapsed time, memory, an error
or a stopped process is not. A proof rests only on unsat replies and on Horn clauses whose relations were shown to hold,
and a model only drops candidate invariants, so any model serves as well as another. The first run
after a change to the checker asks everything and writes only the replies it used, so the store
then holds what the checker asks; a run that reuses proofs keeps every reply as well.

The values of a model the check goes on from are kept as a reply is: without them a check whose
replies are kept would take another way than the run that kept them, and ask what that run did not.

Beside the replies, under a key of its own, each proved application keeps a hint: the equations
that proved it and how its memory was modelled. After a change to the checker that alters its
queries, the next check starts with those equations. It proves again every one it uses and asks
every obligation, so a hint says only what is tried first: where one fails, the check goes on as
without it. A change to the decompiler may change what an application's check reads and leave its
proof as it was, so the last hint is also found by the fixture, the pass and the blocks.

An application left undecided is filed under its inputs, the Z3 version and the limits. A later
run does not check it again, even after the checker changed, while it allows no more time than the
run that left it undecided: it took the whole time limit and proved nothing, and such checks were
two fifths of the checking time of one large fixture measured without kept answers. This never
keeps a proof; it only delays finding a check a changed checker would refute.
`VLK_VALIDATE_RETRY=1` checks them again, with four times the time limit, as the workflow does once
a week.

Started by hand, the workflow checks only the changed applications, as with `VLK_VALIDATE_CHANGED`.
With `-f again=checks` it checks what a run on main does; with `-f again=undecided` the undecided
ones too, which is the run to make after a change meant to decide more of them; and with
`-f again=all` it drops the kept replies and checks everything but the undecided ones, which
measures the checks without kept replies.

A check that takes close to the time limit is proved by one run and left undecided by another:
between two runs of the same checks on the workflow's machines, a check of twenty seconds or more
took between 0.50 and 1.86 times as long the second time. A check proved in a quarter of the time
limit or more is therefore marked in the same file, and a marked check is always run, with four
times the time limit. With twice the limit and marks from half of it, no check proved by one run
was left undecided by the next in two runs, 278 of them passing the unmarked limit in the second;
the factor of four covers the slowest machine seen against the fastest. One that ran out of time
the first time it was seen stays undecided until a run checks the undecided ones again.

The limit stays one of elapsed time. z3 counts the work of a query, the same on every machine, but
a limit on that count does not bound the time: among the checks of thirty seconds or more, a second
of a check was between 0.03 and 7.5 million units.

The [Validate workflow](../.github/workflows/validate.yml) gathers the answers of all its jobs
into one store when a run ends, and every job of the next run reads it from
`target/validate-kept-shared/`, so a check is not repeated because its fixture moved to another
job.

An application that runs out of time is reported as undecided with the reason `time limit`. A query
cut short is undecided, and an obligation that fails after an undecided query is undecided too, so
the deadline never makes a counterexample; one found before it is reported, even when the Horn
engine is still running at the deadline. One found after a guess is undecided when no time is left
to check it again taking no guesses. Because the time depends on the machine and its load, two runs
can differ in which applications are undecided. Two further bounds limit memory: an application
whose number of candidate equations times its number of blocks exceeds 300,000 is reported as not
checked, and the solver process of a time-bounded check may use 1 GB, beyond which the query is
undecided.

### What is recorded

With the feature, each step of the pipeline that changes a function's IR runs through
`passes::checked`, which records the whole function before and after it. Only the analysis a
function is kept with records its applications, each under the function's entry and its place
among them. The analyses made only to summarize every function for the structures they share, or
to read another function while one is rendered, record nothing, so a function's applications are
the same in every process and every opening of a binary, whether the shared structures are built
anew or reused. Each side of a check reads its own function: its blocks, parameters and return type. A pass that changes the
architecture, byte order, convention, landing pads, entry alignment or the extensions the function
takes of its callers and callees is reported as not checked, since the check takes those as one fact
of both sides; one that changes only the parameters or the return type is checked as a whole. A unit test reads the pipeline's
source and fails when a step changes the IR outside it. The lifter, the renderer and the
evaluators are outside this check; the rule checks cover them.

### How an application is checked

Each changed statement is first compared with the original, given the statements before it in its
block. When that does not prove every change, or the changes cannot be compared one statement at
a time, the application is checked as a whole:

- The functions before and after the pass run side by side, block by block. Assignments are
  private to each side, as are reads of processor state, which give both sides the same where one
  instruction makes them. Branches, switches, returns, traps, calls and unmodeled
  instructions are paired in order, and stores between two of these where both sides make as many
  of the same widths. Each pair must agree wherever the original is defined, and the
  rewritten side must be defined there too. Two paired calls may leave their outputs in different
  registers, each side writing its own; the rewritten side's may leave out an output, whose
  register then holds any value there, so nothing on that side may read it; and one may name its arguments where the other reads the
  convention's argument registers, when they all travel in registers one each: each named argument
  is compared with the register the other call reads it from, and every other register the
  original's call reads is compared as it is. The stack pointer the callee is entered with is
  compared too, less how far down each call records it was made; where the walk does not relate
  the two sides' stack pointers, a difference is reported as unsure, or as unchecked with the
  walk's reason where the application only removes. Both sides make one call: a pass may name a register
  anew, as the one a call goes through, without changing what the callee reads.
- A call in a code range a landing pad covers may throw there instead of returning, on both sides
  alike. The landing pad then starts with no output of the call written, every register the call
  changes, the exception and its selector holding the same unknown values on both sides, the
  registers the callee preserves and the stack pointer as they were at the call, and memory as the
  call leaves it. A call whose address is not known may throw to every landing pad whose ranges
  meet its block, and one that would unwind outside the blocks leaves the application unchecked.
  Whether the function hands out a frame address follows the ways calls unwind too.
- Both sides enter each block with one memory and go on with one: past a pair of stores, the
  original's store alone. The pair's obligations, that the addresses and the stored bytes are
  equal, make that the rewritten side's memory as well. Each obligation is checked given the ones
  before it on its path, and the inferred invariants given those of the edge's block, so a check
  proves an application only when every obligation holds and a store that differs fails at its own
  obligation.
- Where the sides store more or less often between two paired statements, in other widths, or at
  addresses known to differ, each side makes its stores there alone and the memories they leave
  are compared: both sides entered with one memory, so the two are the same when every byte either
  side wrote is the same. Stores joined, split, reordered or written over are all checked so, on
  the assumption that nothing outside the function sees the memory between them. An address that
  is computed from nothing of the frame shares no byte with the function's own frame, which is new
  when the function starts. Where only the
  frame's own addresses reach the frame of either side, bytes of it may differ that a walk over the
  rewritten side shows no path to read before they are written again. Other bytes of the frame
  that differ may still be ones nothing reads, so they refute nothing: the application counts as
  unsure, or as unchecked with the walk's reason where it only removes.
- Where that does not prove an application, each side's private frame is kept apart from the
  other's and from the memory they share
  ([`slots`](../crates/validate/src/product/slots.rs)). An access is private to its side
  when that side hands out no address in its frame, by the check's own finding, its address is a
  frame base plus a constant, and every byte it reaches lies below the stack pointer's value on
  entry, or in the room the convention has the caller leave for register arguments: nothing but
  the function reaches those bytes then, and a callee only from its own stack pointer. When on
  both sides every access is either private and spans a slot whole, slots being bytes no two
  accesses share otherwise, or reaches no private byte, each slot is a register both sides have,
  entering the function alike. A store to a slot assigns its register and a load
  reads it, so stores one side alone makes are its own, as assignments are. A callee whose
  arguments are not known reads every slot, which must agree on both sides, and writes them all,
  alike. Such a callee may read any slot at or above its stack pointer as a stack argument, or
  none, which the model cannot tell apart: an application that differs only in such a slot is
  reported as unsure. Any other callee writes the slots below the original's stack pointer plus the bytes the
  convention lets it, alike on both sides: both make one call, and a pass describes the frame
  anew, as settling it does, without moving where the callee runs. A function with landing pads,
  or a call that may write any memory, keeps one memory.
- A pass that leaves a function other blocks, by sharing or merging some, moving them, or
  leaving out a branch and what it alone led to, is checked on two functions with the same
  blocks ([`block_sets`](../crates/validate/src/product/block_sets.rs)). A jump to a
  block one side does not have is followed by that block's statements in its place, and a block
  no path reaches is left out. Where the rewritten side has no branch the original has, it gets
  one of constants that goes where the side goes on, which must then agree with the original's;
  what lies the other way is the original's own, and the way there must be shown never taken.
  Functions with landing pads, and ones whose statements do not pair so, stay unchecked. A
  switch that loses only where it goes for no case is checked as it is: its index must be one of
  its cases.
- A pass that drops callee saves among other changes, from a frame whose addresses the function
  hands out, is checked in two halves: the
  original against itself without those stores and the saves' reloads, and that function against
  the rewritten one. So is one that drops any stores from a frame whose addresses the function
  keeps, where the two frames cannot be kept apart as above. The first half is the walk over removed
  stores, with what it assumes of save slots, and both must be proved.
- Each byte of an access lies at its address modulo the range of the target's pointers, 2^32 or
  2^64, whatever masks the expression has: on a 32-bit target the word after one at `0xfffffffc`
  is at 0, so two word stores at `p` and `(p + 4) & 0xffffffff` are one store of eight bytes at
  `p`, which on a 64-bit target they are not. The width comes from the architecture, and
  addresses are compared at it.
- A load reads its bytes through the changes of memory before it in its block, newest first,
  rather than from the array all of them leave
  ([`Side::held`](../crates/validate/src/product/side.rs)). A store at the same term as
  the load's address plus another constant, or at a frame base whose distance from the entry
  stack pointer is known as the load's is, gives the bytes it wrote and is passed by for the
  others while the query is built: such addresses are equal exactly when their constants or
  distances are, modulo the range of the target's pointers. Past any other store the query names the distance from the term
  the store's address adds its constant to, to the load's whole address, once for each such
  pair, and each byte still to be read is the stored byte that distance and the store's
  constant make it meet, where one does and the store wrote it, and otherwise what memory held
  before the store. Stores at one term plus other constants so share one distance. The load's
  address is taken whole because the two sides may split an address they agree on into a term
  and a constant differently, as when one keeps a pointer past a table and the other the
  table's start: distances from the two terms are compared with different constants, and Z3
  then has to relate them through arithmetic modulo 2^64. With Z3 alone, a MIPS check took 83
  seconds that way and 4 with the whole address. Taking the stores' addresses whole as well
  names a distance for each pair of a load and a store, five times as many on Rust frame
  slot checks, which then took half as long again.
  Past a call, an atomic or a barrier, the bytes the rules below keep are read from before
  it, under the condition those rules give, and the others from the memory it leaves. Every
  choice is the read-over-write law of arrays applied ahead of the solver, so the encoding adds
  no assumption. A load passes at most 16 such stores and changes; one that would pass more
  compares with none of them and reads the memory as the first of them leaves it. That read
  leaves the solver every store under it, so comparisons above it only add work: on three Rust
  checks they made a query 3.3 MB that Z3 left undecided, where the plain read proved
  each in seconds. A load's address, its value, each distance and the bytes before each store
  are named terms the others refer to. A load is so at most a term for each pair of a byte
  it reads and a byte one of those stores wrote, however many stores its block makes, and a load
  at an address another load reads repeats none of that load's terms. Comparing distances with
  constants keeps the comparisons to equalities; comparing ranges of addresses instead, and
  reading the memory at the load where they partly overlap, left more checks undecided. With
  Z3 alone, on checks of a Rust fixture, a bound of 16 decided as many as one of 64, which allows
  four times the comparisons, and bounds of 8 or less decided fewer.
- Each block is checked from entry states related by inferred invariants: equations between the
  two sides that every edge preserves. Candidates come from where paired statements differ, from
  registers joined by copies, masks or renaming, from values kept within a mask, from the bits a
  partial write `r = (r & m) | x` keeps, which may agree where the written bits do not, from
  bounds that branches place on compared registers, and, where the rewritten side decides a
  branch, from the low bits that hold one value on every way into a block. A masked value keeps within the low bits it
  can set: a narrow load sets those it reads, and a register every write of which sets only some
  low bits sets no others, so a byte masked to 32 bits keeps within a byte. On an edge with many candidates, a few states
  of the edge's premises are found first, with the first side's inputs guessed, and the candidates
  false in them are dropped; the solver keeps the premises between these states and is sent only
  the guesses. The rest are tested together and then in halves, which share the limit of the whole until a
  candidate is alone, and those not proved are dropped;
  when a model drops some of a group, the rest of the group is tested again at once. The inference
  first runs with a tenth of the solver limits, and only an application left unproved is checked
  again with the full limits.
- A block starts without the candidates that read no memory and only registers neither side
  reads from that block on before assigning them; the registers calls read count as read. A
  register's equation with itself stays where a candidate that reads memory, which every block
  keeps, reads the register: it makes the two sides' addresses one term, and without it the
  inference has to drop the candidate by finding memory that tells the two loads apart. A
  candidate left out can still matter, as two kept candidates that read a register it reads
  relate, through it, the other registers they read. Where one side keeps a parameter's high half
  in a register and the other computes it again from the parameter, the equation of the
  parameter on the first side with the register on the other is what relates the two at a later
  block. Registers joined by renaming are related at first only where a block enters with one to
  be read on the first side and the other on the second, and a candidate that runs taking every
  way out of each block break is left out as well, though it may need what a branch says. So when
  the inference with a tenth of the limits fails, it is made again with the candidates those runs
  break, then with every candidate that no run of the function breaks, and so is the rest of the
  check; what an earlier inference proved is not asked again. Only a check with all of them reports a counterexample to the equations: where
  they are too many, the application is undecided. Registers that equations of a block's
  entry state make equal across the two sides, the same register or one the rewrite renamed,
  directly or through a chain of such equations, are one symbol on both sides, in the inference
  as in the final check, so a value both sides compute alike from them is one term, and an
  equation of that term holds without asking the solver.
- A query with computations Z3 reasons about slowly is first asked with each of them made
  an unknown function of the bit-vectors it reads, the same function for the same form: floating-
  point arithmetic that yields a bit-vector or a truth value, products of two values that are not
  constants, and division by one. A proof of that query is one of the query itself. Its models only
  drop invariant candidates: a model whose constant values satisfy the query itself drops them as
  any model does. One that does not is a guess, which may drop a candidate the proof needs; when a
  check that guessed ends unproved, it is made again taking no guesses, and only that check can
  report a counterexample.
- A check the tenth of the limits leaves unproved asks each word-level query once more before
  computing it, with the products and quotients by a constant made unknown functions as well, the
  constant an argument, and a tenth of the query's limit. Only a proof is taken. It decides a
  rewrite whose two sides compute the same product and differ in how an operand is found, such as a
  value read from constant data against the value itself.
- A query that word-level reasoning leaves undecided is asked again over integers, where linear
  operations keep their exact meaning modulo the width and other operations become unknown
  functions. This decides, for example, quotients recovered from a multiplication by a reciprocal
  and addresses masked to 32 bits. Only proofs are taken from this phase.
- When the equations do not prove an application, it goes to Z3's Horn engine, which may find any
  invariant, including ranges, or report a path from the function's start on which an obligation
  fails. Such a path counts only where the clauses hold no value the engine may choose: with a
  product, a floating-point computation or an operation without a model it is no counterexample.
  The engine runs in its own process, limited to 120 seconds and 2 GB; when it stops, the
  verdict of the equations stands. Its word that the clauses are satisfiable is not taken: Z3
  5.4.1 has said so of clauses that are not, with relations that break them. The option
  `fp.spacer.use_iuc=false` stopped that in every case tried, and a test of vlk-smt keeps the
  smallest one found, for judging another version. Whatever the option does, a second process
  is asked, without the Horn engine, for values that break each clause under relations it is
  given, and only where it finds none for any of them is the application proved. They are the
  engine's only as far as they cut every cycle of the blocks. Any other relation is defined as
  what its clauses say of those before it, which satisfies them; the engine's own for these hold
  quantifiers over memory that the second process does not decide in time. A load whose value
  compares addresses with earlier stores reaches the engine as the bytes read from the memory at the load, the same value by the
  read-over-write law: the engine handles those reads itself, and the comparisons made it take
  minutes on clauses it otherwise solved in under a second. A check that took guesses is made
  again taking none while the engine runs, and whichever proves the application first ends the
  check: the check made again proves most of them in seconds, and the engine proves some that it
  would take minutes on. The work counted for such a check leaves out an engine stopped early. An
  application whose frame stays private is checked first with callees that may write any memory
  and then, unless that proves it, with the frame's bytes kept across calls; only the second
  check asks the Horn engine, as it assumes more.
- The engine is asked for a relation at each block's entry that the function's start meets,
  every edge keeps, and under which no obligation the equations left open fails: the first that
  failed and those after it, which were not asked. The equations' proofs and the engine's
  together cover every obligation, since on any run the first obligation to fail would be one of
  either kind, each proved from facts that hold up to it. A relation takes what those
  obligations and the branch conditions read, through what each edge hands on: a range comes
  from the branches, and a register the rewritten side reads from memory is related to the
  memory, so neither can be left out.
- In the clauses, products of two values that are not constants, quotients by such a value, and
  floating-point computations yielding a bit-vector or a truth value are values of their own,
  equal within a clause where their arguments are. The engine encodes each computation bit by bit
  at every relation it learns about, and a few dozen 64-bit products took most of its 2 GB. Such
  clauses hold in more states than the function reaches, so a relation they admit is one the
  exact clauses admit too: their proofs are taken, but finding no relation reports no path, as
  that path may not exist. On four applications of a Rust fixture whose clauses ran out of memory
  in seconds, the abstracted clauses are answered in about a second.
- Where only the bounded strategy is left for an obligation of a block, the block is first checked
  in steps: for each place both sides assign, in order, the solver is asked whether the two values
  are equal, given what the block starts with, and where they are, the rewritten side goes on with
  the original's term. The obligations are then asked again of the block run so. A long computation
  that both sides make alike, but for how each writes an operand, thus becomes one question for each
  operand. A pair that differs or stays undecided keeps its two terms. These questions write a
  product by a power of two as a left shift, which lets the solver compare the low bits of a sum.
- An undefined value, such as a register a call leaves without a value, may be any value, chosen
  independently at each place. When both sides assign one alike at the same place, it has the same
  value on both sides. Where the rewritten side has an undefined value in place of an expression
  of the original, the check accepts it only when that expression is itself an undefined value or
  a register a call left without a value: one computed from them, such as the low bit of one, does
  not reach every value. Two undefined values are not taken as one that the original reads twice
  in a block. A register is without a value in a block only when every way there
  leaves it so, the ways by which calls unwind into landing pads included.
- No code may rely on an undefined value. Bits that the original may hold any value in are
  tracked per register. An operation passes them on where its result still reaches every value:
  bit by bit through `and`, `or` and `xor`, from the lowest one up through sums and products, and
  those of the arm a selection takes. A bit that only follows from undefined ones, such as a copy
  of a sign, is not among them, and neither is the result of any other operation. Where the
  function hands a value on, as a returned value, a call argument or a register a call reads, the
  rewritten value may differ in those bits, each place apart from the others, which is recorded as
  an assumption; branches, addresses, stored values and switch indexes are still compared whole.
  No bit of a register is undefined where the function starts. In a landing pad every bit is of
  a register that a call which unwinds there may leave changed, as the unwinder restores none of
  it, but for the two it sets to the exception and the selector.
- An operation without an SMT model is one unknown function of its arguments, the same on both
  sides, in an assignment and in what a store, branch, switch, return or call takes alike.
  A division of a double-width dividend is the narrow division where the high half only extends
  the low one, and such a function elsewhere.
- An operand of another statement that applies the undefined value itself is assigned to a
  register before the statement on both sides, and the statement reads the register: the two
  assignments then follow the rules above. An application this does not prove is reported as not
  checked, since the rewrite may have chosen a value for the undefined one.
- Where a side sets its stack pointer only to itself or to a register it set from it, plus or
  minus constants, the check computes its distance from the entry value at the start of each
  block, which must be the same on every path. Such a register holds its distance until it is
  written, whatever memory holds, as the stack pointer does
  ([`stack_offsets`](../crates/validate/src/product/frame.rs)).

### Assumptions

The whole-function check assumes the following:

- A callee changes what it changes as a function of what it reads: its arguments, the registers
  its convention reads, those its declaration names, and memory. A register a call changes and one
  of its outputs takes changes only in that output's destination. A callee whose summary finds it
  returning 32-bit values returns its result zero-extended, and one whose summary finds it taking
  no result address reads none in AArch64's x8. A call whose floating-point arguments are not named
  does not read vector data the function computes into one of their registers. A register a call
  reads besides its arguments, AArch64's x8 or SysV's al, does not hold a value the function also
  computes with, goes through to the callee or names as an argument, as the result address passed
  last to a callee that takes one. The check finds these registers itself, from the convention
  tables and the original's blocks alone, from the assignments that may last write the register
  on a way to the call. The ways are followed back through the branches and fall-throughs the
  blocks name. A call that changes the register without an output taking it leaves a value no
  code may rely on, so a way it lies on needs no assignment; a value the function or a landing
  pad enters with, or one another statement writes, is compared, as is a register no assignment
  in the call's block writes where control may go where the blocks do not say. A floating-point
  argument register holds vector data when each such assignment computes lanes of vector data or
  loads one half of a vector register next to the load of the other half from the adjoining
  eight bytes: sixteen bytes moved together, where a scalar float fills the low half alone. The
  register a call reads besides its arguments holds a value the function computes with when
  each such assignment is read past it in its block, or the call's block reads the register up
  to the call, the call included.
- On a 32-bit architecture, the general registers enter the function with 32-bit values, and the
  stack pointer starts at least 2^20 bytes, more than any frame, from address zero and from the
  top of the address space. A parameter passed in two registers is one variable holding both, the
  high register's value above the low one's.
- When the function before the pass hands out no address in its frame, a callee writes nothing
  of the caller's frame at or above the end of its stack arguments: eight bytes for each
  argument past those the convention passes in registers, counted from where the convention
  places stack arguments, which covers the home slots Windows x64 and MIPS O32 reserve for
  register arguments and the word PowerPC keeps for the return address. Register arguments have
  no other place in the caller's frame, as the System V, AArch64, RISC-V, MIPS and PowerPC
  conventions define them; where an argument may take two registers, as a 64-bit one in a 32-bit
  convention, only half the argument registers count. A stack argument read where it lies
  extends the bound to the end of the aligned eight bytes holding it. The passes take the same
  bound from one definition, [`call_reach`](../crates/ir/src/ir/memory.rs). This applies only to
  loads from the stack pointer, read at the width of an address or wider, plus a constant, and
  only where the stack pointers of both sides place the byte past the arguments. A call with
  unknown arguments, or one using Go's stack convention, may write any memory. The check decides
  itself, apart from the passes' analyses, whether the function hands out no frame address: a
  register may hold one on entry to a block when it may on some way in; the stack pointer always
  may, and another register once an assignment computes it from one that may, other than in the
  address of a load. The frame escapes where such a value is stored, returned, or handed to a
  callee or a machine instruction, where a call reads such a register besides its arguments, where
  a declared call passes memory, and wherever control goes where the blocks do not say or a
  statement is unsupported. A callee then holds no address in the caller's frame besides its own
  stack pointer, and reaches only what the convention places past it. An application the check
  refutes, of a function whose frame only the passes' analysis finds private, is reported
  as unsure.
- A callee of Go's register convention spills its register arguments to the caller's frame, so
  for a caller of another convention all its arguments count; between two functions of Go's
  register convention the spill area lies at the bottom of the caller's frame, where the caller
  keeps nothing it reads after the call, and only the arguments passed on the stack count. A call
  with unknown arguments between two functions of the AArch64 procedure call standard writes only
  the stack arguments in the caller's frame.
- What a callee leaves of the caller's stack holds as well where the function stores an address of
  its frame in the frame itself, at a constant from the stack pointer and past what any callee
  takes from there: no callee gets it. It is said of the stack pointer at the call, also where the
  function took that one from memory.
- The room a caller leaves for register arguments is the function's own, and its caller reads
  nothing there afterwards: the 32 bytes past the return address on Windows x64, the first 16 of
  the caller's frame under MIPS O32, and for a function of Go's register convention the bytes its
  function data gives. A store there may be removed as one to the function's own frame may.
- The area of a function's stack arguments is its own. Where the function hands out no address of
  its frame, a store of the original through an address from elsewhere reaches none of those bytes.
- No address the function computes from its frame or hands out reaches a callee-save slot, so a
  save and its reload may be removed from a frame whose addresses escape. A slot nothing loads
  is one where it holds a register the convention keeps, but not one Swift passes its self, error
  or context in, nor Go's goroutine, which the function may store for a callee to read. The ways calls
  unwind are followed too: a landing pad that reads the slot other than to reload the register
  keeps the save.
  The same holds of the stack pointer while the function has another one, taken from memory. Where
  a return has to go back to the function's own caller, the place that one has in the frame is
  known, and what it reads counts as read.
- Memory and callees hold no address of a frame before a statement stores one, passes it to a
  callee or hands it to a machine instruction. A store to the frame may be removed, and two sides
  may leave its bytes different, where on every way the bytes are written again or the function
  returns before they are loaded and before a statement that may use an address handed out: a call,
  or an access at an address that is not known to be outside the frame. A call made before the
  first address is handed out leaves the frame as in a function that hands out none. Where a
  rewrite only removes stores and nothing but such a statement may read them, a state that tells
  the sides apart is no refutation: its memory may hold an address of the frame on entry, which
  no memory does.
- No address the function computes from its frame or hands out reaches the bytes where a call that
  names its arguments places them on the stack, unless an argument is an address there or below.
- An atomic or exclusive instruction reads and writes no more than the bytes at the address it is
  given, twice the width of one value at most, and a machine instruction without an address no
  memory. Clearing a cache block and the variable argument instructions may read anything.
- A callee whose arguments are not known takes no saved register as a stack argument. The slot
  holds the value the function's own caller left in the register, which the C of the function
  cannot name. This is assumed only of a register the function's convention keeps and that carries
  nothing into the function, so not of Go's, and of those Swift passes its self, error and context
  in only where the function reloads the register after the call, which may write its stack
  arguments; only while the slot holds nothing else; and only where the register
  is reloaded before every return and tail call that comes after a write of it. Where the call
  says how many bytes of stack arguments it takes, that decides instead.
- The same is assumed, under the same limits, of two registers that carry no argument under any
  convention vlk lifts, each counted apart: the return address register, which the call that
  entered the function wrote, and the register Go keeps its frame pointer in.
- `main` takes the parameters the C standard gives it, and returns an `int`: the pass that names
  them leaves the function's statements as they are, which is checked.
- A function that rounds its stack pointer down works the same from any alignment on entry. An
  i386 function may be read as entered at one alignment to 16 bytes, of which its convention
  promises 4. This is counted wherever the alignment taken is finer than the convention's.
- No variable argument lies in the list it is read through. Code may read an argument before or
  after it moves the list past it, and where the pass recovers `va_arg` the rewritten side moves
  the list first; C gives an argument no way to be part of the list. This is assumed of the reads
  the pass puts in, each into a register the original does not assign.
- A store may be removed wherever it is to when the rest of its block writes over it at addresses
  a constant from its own, with nothing between that may read memory but loads at such addresses
  that share no byte with it.
- When, in addition, the function moves its stack pointer only by adding constants, an atomic or a
  barrier writes nothing below the stack pointer's entry value that a load from the stack pointer
  plus a constant reads. This is not assumed when two edges bring the stack pointer to a block at
  different distances, when the function unwinds, or when it has 32-bit addresses and moves the
  stack pointer.
- The stack pointer, and a register the function sets to a frame base plus or minus constants,
  are the frame bases; an address is at a known distance when it is a frame base plus or minus
  constants, however a pass groups them, so both sides of a check place the same address alike.
  With 32-bit addresses, a frame base read at 32 bits, or such an address masked to 32 bits, is
  that address where it lies less than 2^20 bytes from the stack pointer's entry value; a register
  set at 32 bits to such an address is a frame base as well.
  Where the function has no unsupported statement, moves its stack pointer
  only by adding constants, and reaches every block with the stack pointer at one distance from
  its entry value, a frame base holds a known distance from the entry stack pointer on every run,
  whatever else the function does with frame addresses. Nothing outside the function holds a frame
  address on entry. The frame escapes where the function stores a frame address, passes one to a
  callee as an argument or in a register the callee reads, hands one to a machine instruction, or
  makes a call that passes memory by its declaration. Memory comes to hold a frame address only
  once the frame escaped, and a register other than a frame base only where an assignment computes
  one from a register that may hold one, where the ways into a block leave it holding different
  frame addresses or one on some ways only, or where a call or a machine instruction writes it
  once the frame escaped. A value that computes with no register that may hold a frame address,
  and with no load once the frame escaped, is then no frame address: a store through it writes no
  byte below the entry stack pointer that a load from a frame base plus a constant reads, and a
  store at a frame base plus a constant wholly below the entry stack pointer writes no byte that a
  load through it reads; the rewritten side's store writes the same bytes where it writes at the
  same address. So a load from a frame base plus a constant reads each byte from the memory
  before every store, call, atomic and barrier that cannot write it, by these rules or because a
  store through a frame base writes at other distances, and the solver need not find the load's
  address among those of the stores. A callee of a function whose frame escapes may write any
  memory. The concrete runs that rule out invariant candidates start the stack pointer at a
  full-width value, apart from the small values they may give other registers and memory, so that
  no run starts with a frame address outside the frame bases.
- For a pass that replaces loads of constant addresses by what they read, memory holds the bytes
  of the binary's constant data those loads read, on entry and after every call, and a store leaves
  them as they are, so a load of a constant address among them reads them. Constant data is the
  file-backed read-only data no relocation, fixup or import binding writes, and, in a fixed-address
  32-bit ARM executable, the read-only code sections that hold literal pools, less the words their
  dynamic relocations write: both hold the same bytes on every run. It is also the MIPS and PowerPC
  tables of addresses fixed before the image runs, less their import slots and the entries that
  hold zero, which the loader may fill: the passes that replace loads of their entries take them
  as fixed, and the check takes the same bytes. The concrete runs that rule out
  invariant candidates before the solver is asked read memory the same way.
- The stack pointer starts aligned as the function's calling convention promises, or to 16 bytes
  at an x86-64 ELF executable's entry point. Go's conventions and the system-call conventions
  promise nothing.
- No caller in the binary reads more of a result than the rewritten side returns, where its
  return type drops bits that the check does not find to be those C extends the rest with, and no
  declaration gives the type. Where the binary shows no caller that reads the result, the same is
  assumed of the callers not seen, and counted apart.
- A slot of the frame that a register is saved in and reloaded from is not written by a store
  through an address the walk does not follow, nor by a callee.
- A load that a pass removes has no effect of its own, constant data is never written,
  and a division by zero on x86 faults, so nothing after it is compared.

Each is a value of [`Assumption`](../crates/validate/src/product/assumption.rs), recorded
where the check relies on it and kept with the proof. For each pass, the run counts the proved
applications that take each.

### What a return compares

- The result, at the bits the rewritten side's return type keeps. A pass that narrows the type is
  right without an assumption where the original's result is the narrower one extended as C extends
  it, or where a declaration gives the type. Where a function in the binary reads more of
  the result after a call, the application is refuted.
- A function made `void` has no result to compare: a caller that reads one refutes it.
- Each further result the original's return names, by its place there: a pass may name its register
  anew.
- Each register the function's ABI has it keep, and the stack pointer, unless the function as
  it was lifted gives it back as it entered: a walk follows each through moves, constant offsets,
  a rounding of the stack pointer and slots of the frame. One the walk loses is compared too, and
  a difference in it is reported as unsure. Where the function takes the stack pointer from memory
  or from a register a call wrote, as when it comes back from another stack, a return is taken to go
  back to the function's own caller, which tells where the stack pointer then points.
  The list is the checker's own, written from the ABI
  documents, and not what the passes take a call to leave alone. The global and thread pointers and
  Go's xmm15, which hold one value throughout an image, are not compared.
- Each further result register of the convention that a caller in the binary reads after a call and
  the original's return does not name.

An exception return hands every register to the code it goes back to. The printed handler ends in a
call that does not return and has no attribute that makes a compiler save and restore registers, so
no rule says which of them the two sides must agree in. None is compared, and a proof of such a
function is counted with the assumption that the code gone back to finds them as the original leaves
them.

What the callers read is found in every function of the fixture as it was lifted, before any
application is checked as a whole.

### How often memory is read

Two reads of one place with no store or call between them give one value in the comparison. Where
the memory is volatile or another thread writes it, the second read may give a value the original
never saw. So an application is also refuted where a path of the rewritten side loads from outside
the frame more often than the same path of the original. Loads from constant addresses in constant
data do not count, and a load split into adjoining parts counts once. Nor does a load of the
rewritten side whose value goes only to a register or to bytes of the frame that nothing reads
again: a pass that repeats a load where its value is used leaves the first to a later pass that
drops what is not used. The same is asked of the
loads that read a byte again that the path has read before, each side naming a place by how its
address is computed. Two addresses computed in different ways may still be one, so a path with
more of these is reported as unsure.

### What is not checked, and the results

The run counts unchecked applications by reason: applications that add, remove or reorder blocks,
or that add, remove or change the kind of statements other than assignments; calls that unwind
outside the blocks; and branches on flags, indirect branches and unsupported statements.

A refutation the check may also give of a right rewrite is counted apart as unsure, with its
reason: the frame is private by the passes' analysis alone, the original hands on an undefined
value in a statement other than an assignment, a callee of unknown arguments may read the slot
that differs, a load that is added may be from the frame, or the walk loses a register at a
return or the stack pointer at a call.

The test fails when an application is not proved, when a fixture does not open or a function of it
does not decompile, and when a pass has more unsure, undecided or unchecked applications than
`tests/validate_limits.tsv` records. A run over all shards sums `target/validate-open.tsv` for the
last. The IR before and after each such application is
saved under `target/validate/` as soon as it is checked. Each run also writes where the solver time
went, one line per application checked as a whole, to `target/validate-profile.tsv`, and lists the
statement checks that took five seconds or more in `target/validate-slow.tsv`. A profile line also
gives the work z3 counted against the queries' resource limits. Unlike the seconds, that count is
the same on every machine, so it compares two runs that ran on machines of different speed.
Its last column names the stages of the check in order with the seconds each took. The last of
them gave the verdict.
`target/validate-verdicts.tsv` gives the verdict of each of those applications by fixture and
function entry, with a line for each refuted fact and for each fixture validated, so that the
execution test can set them beside its own results (see [TESTING.md](TESTING.md)).
The Validate workflow uploads the log, the profile and these reports of each shard as its
`validate-profile-N` artifact.

## Checks by area

This section describes what the rule checks prove in each area of the decompiler, and what is left
to execution tests or not checked. "All four instruction sets" means i386, x86-64, AArch64 and
ARM32.

### Arithmetic, flags and division

Recovered flag predicates are compared with independent flag formulas. Condition flags packed for
control-flow joins are checked for addition and subtraction at 8, 16, 32 and 64 bits, including
x86 parity and adjust flags; the checks do not establish which paths reach a join.

ARM32 checks call the real lowering. ADC, SBC and RSC are checked for the 32-bit result and for
overflow, with all operands and the incoming carry symbolic. RRX is checked for its result, the
flag updates with and without the S suffix, and refusal when the incoming carry is unknown.
Shifted-immediate carry extraction and long multiplication with accumulation are also checked.
Negative controls omit the incoming carry, omit the truncation of the result, or invert each flag.
These templates use a destination distinct from every input register, so a destination that
aliases an input is not checked.

Rotations and byte reversals are compared, after the real lowering, with bit-vector rotation and
byte extraction. Variable rotation counts are split by their residue modulo the width, which
covers every 64-bit count.

Integer and vector constant folding covers lane arithmetic, comparisons, shifts, saturation,
counts, interleaving, widening, narrowing and saturating packs; cryptographic operations and wide
division remain open. Saturating lane models refuse widths above 32 bits rather than approximate
them. Lane averages and high products are modeled at every width, and are proved equal, for all
inputs, to the formulas the printed helpers compute: halves plus their carry for the average, and
the scalar high product for 64-bit lanes.

Division by a constant is recognized in several steps, each checked against the real code:

- For every shift from 32 to 63, an integer proof shows that the condition `magic_divisor` accepts,
  `2^shift <= magic * d <= 2^shift + 2^(shift-32)`, makes `(x * magic) >> shift` equal `x / d` for
  every `x` below 2^32. This proves the arithmetic, not the matching in the simplifier.
- Reciprocal tests prove the quotient intervals of the divisors the code accepts over a finite
  corpus of multipliers, shifts and divisors. The emitted quotient and the integer certificate are
  checked separately; the link between a high product and that certificate is not proved.
- Full-width composition is proved only for powers of two.
- Remainder recognition is checked from a given quotient for signed and unsigned 32- and 64-bit
  dividends; the link to reciprocal recognition remains open.
- Chains of signed power-of-two division are compared through the real pass.

Integer predicates and conditions fixed by dominating guards are checked in `passes::deobfuscation`.

### Casts, widths and printed C

Integer cast removal is checked for signed and unsigned intermediate conversions at 8, 16, 32 and
64 bits: an assignment or outer cast may omit an intermediate cast at least as wide as the
destination. Cast removal on assignments excludes pointer conversions and unsigned byte
destinations, since the latter can be `_Bool`. Destinations of at most 32 bits on i386 and ARM32
keep their casts, because address locals may be declared as `uintptr_t`, which is wider on a
64-bit host. Recompiling the printed C checks integer returns on all four instruction sets.

An integer converted to a pointer keeps no outer cast to 64 bits, because C compilers define that
conversion as the one to a 64-bit integer, extending the value as its type says. Loads through sums of signed and unsigned 32- and 64-bit
parameters are translated from the printed C, reading memory as a byte array, and must read what
the IR reads.

Parameters of 32 or 64 bits used in wrapping addition, subtraction, multiplication or as the left
operand of a left shift are declared unsigned when no signed operation reads them. SMT checks
compare the unsigned operations with the machine result, and recompile tests exercise boundary
values. Return signedness is not inferred from callers.

Zero counts are printed with `__builtin_clzg` and `__builtin_ctzg`, whose second argument supplies
the result for zero. They are checked at 8, 16, 32 and 64 bits, including zero inputs and narrow
operands with high bits set.

### Mixed bitwise and arithmetic expressions

These checks exercise the real normalizer and replacement search at 8, 16, 32 and 64 bits. All 256
Boolean functions of three inputs are checked, and direct symbolic checks cover linear identities
over sums, XOR and OR, constant cancellation and scaling. They are bounded templates, not a proof
for every polynomial the implementation accepts. See [MBA.md](MBA.md) for the feature.

### Frames, stack and memory

Dead-store removal, spill forwarding and parameter spill folding are checked for final caller
memory at 8, 16, 32 and 64 bits on all four instruction sets, including stores that cross the
entry stack boundary. ABI spill checks cover the Windows x64 home space, Go's register spill area
on x86-64 and AArch64, and private slots under the C ABIs.

Word joining, nested frame offsets and frame alias subtraction have symbolic checks. Rounding the
stack pointer down moves the frame by a known amount only when the mask is no finer than the
entry alignment; otherwise the frame is unknown. Calls, ABI placement, the literals the lifter
itself reads from the image and general control flow remain open here.

Offsets in recovered frame objects and array layouts have symbolic address checks with symbolic
64-bit bases and indexes, and compiled array loops check the printed functions against the C
source. Structure size, field offsets and byte stores are checked by compiled C, since the SMT
model has no C object types. Interior array pointers are checked for preserved addresses,
including 64-bit wraparound and negative adjustments.

Repeated-byte fill intervals are checked on symbolic byte arrays for store widths of 1, 2, 4 and 8
bytes and each overlap. Constant-table selection is compared with SMT array reads for 1, 8, 16 and
32 entries; compiled tests cover loads of one to eight bytes and the fallback for writable memory
and section boundaries. Arbitrary address expressions, volatile accesses, faults and C object
provenance are not proved.

### Control flow and cleanup

Parameter recovery has an acyclic template that checks whether replacing an excluded entry
register changes the return value or memory; loops and calls are outside that proof.

Cleanup chains and handler layout are checked for returned values and memory on all four
instruction sets, and compiled C checks the order of cleanup calls and a resume through `longjmp`.
A nested forward exit may copy a skipped sequence of at most three statements to the paths that
run it, adding at most eight statements. General exception dispatch and calls remain outside
these checks.

### Indirect calls

Substitution of COM vtable loads and of C++ virtual targets is checked on the real renderer
preparation of the test binaries, with symbolic registers and memory. The method's ABI and
prototype compatibility are checked by compiled execution tests instead.

### Strings and library functions

Automatic string recovery checks the extraction of known bits into stored bytes for each byte
position. String effect checks prove affine state updates and byte comparison predicates, and
finite cases check every position of the first mismatch and of the terminator, and the acyclic
comparison code the compiler produces on both architectures. Arbitrary loops, vector scans,
memory validity and faults are not proved. Native x86-64 tests check string instructions, and the
printed C is compiled and compared with the assembly.

The symbolic libc model proves its Boolean predicates, ASCII case conversion, and integer overflow
detection for bases 10 and 16 at 16, 32 and 64 bits. Execution tests solve decimal arithmetic
relations on i386, x86-64 and AArch64 and replay the inputs through native libc on Linux.
Unsigned enumeration bounds, the symbolic random generator's state update and the element count of
file reads are also proved; stream state and memory effects are left to execution tests.

### Emulation

Emulated `printf` integer widths and the terminator room of UCRT `snprintf` are proved, and
execution tests compare the formatting with the host libc. Page rounding of Windows virtual memory
is proved, including overflow. The heap allocator and the state of the Windows API are not proved.

### Unpacking

UPX branch filters are proved to round-trip addresses at 24, 26 and 32 bits, and comparisons with
reference files check byte selection and filter boundaries. Bit-stream parsing and image
reconstruction are not proved.

## Regression counterexamples

Each case below failed against the implementation before it was corrected.

| Transformation | Counterexample | Required correction |
| --- | --- | --- |
| Arithmetic shift by zero | An 8-bit `x = 0x80`; `(x + x) sar 0` is zero, not `0x100`. | Retain the arithmetic shift's truncation. |
| Merge masks under signed arithmetic | `((x & 0xff) & 0xffff) sar 1`, with `x = 0x80`, is `0x40`, not `0xc0`. | Preserve the signed operation's operand width. |
| Propagate an assigned constant | Assign all ones at 8 bits, then read 64 bits: the value is `0xff`. | Record the truncated assigned constant. |
| Print masked signed addition | Signed 32-bit `0x40000000 + 0x40000001` overflows even under `& 0xff`. | Use unsigned arithmetic when signed overflow is not excluded. |
| Print unary negation | Negating `INT64_MIN` wraps to itself in the IR but overflows signed C. | Negate without a sign, then restore a signed 64-bit result where needed. |
| Discard a 64-bit extension's high merge | Extend `((1 << 32) & ~0xffffffff) \| 1` from eight bytes: it remains `0x100000001`. | Use the full source-width mask. |
| Cancel equal faulting expressions | `(42 / 0) - (42 / 0)` cannot become zero. | Retain potentially faulting evaluations. |
| AArch64 unsigned full-width extension | `UXTX(0x100000000)` is `0x100000000`, not zero. | Preserve all 64 input bits. |
| Print signed division and remainder | `INT32_MIN / -1` and `INT64_MIN % -1` must have the IR's wrapping results; signed C overflows. | Compute at a wider signed type and narrow the result. |
| Extend a narrow quotient | Sign-extending the eight-bit result of `-128 / -1` gives `-128`, not `128`. | Restore the narrow signed result after integer promotions. |
| Print zero counts | At eight bits, `clz(254)` is zero, not 24; `clz(0)` and `ctz(0)` return the width. | Truncate to the unsigned source type and use a builtin with an explicit zero result. |

## Open gaps and review order

These rewrites have no rule check. They are gaps in the model, not claims that the
transformations cannot be proved:

- Compound update masks: scalar assignments split into separate locals and do not exercise the
  compound-update helper.
- Frame-pointer replacement: the balanced-frame tests do not save and restore the frame pointer.
- Floating mask removal and implicit integer and floating-point conversions in the renderer: the C
  model handles integer C only.
- Byte-pointer folding, named memory access, promotion of saved parameters, stack-array offsets and
  ABI object access: these need a model of C objects, bounds, aliasing and the ABI beyond the byte
  array.
- Folding of structure scales and indexes: this needs independently checked layout facts.

In general, the finite acyclic templates
do not establish arbitrary loops, calls, atomics, volatile or faulting memory, caller safety,
general range facts, or structured control flow.

The table ranks the families with open or partial checks, with the ARM32 families, in the
order to review them. Families in one row have equal priority. The order reflects how directly an
error changes the result, not a measured defect rate.

| Priority and reason | Families |
| --- | --- |
| 1. Arithmetic, comparisons and flags: a wrong value or branch changes the result. | Integer and vector constant folding; Recover overwritten comparison operand; Carry arithmetic and flags; Remove conditions fixed by dominating guards |
| 2. Casts, extensions and demanded widths: signed interpretation and discarded bits affect C results. | Remove redundant low32 view; Specialize variables to32 and drop masks; Narrow variables of sign-extended words; Remove masks/extensions and replace singletons; Narrow to demanded low bits; Division/remainder casts; Omit integer/float conversion casts; Fit return/argument type; Narrow assignment spelling; Narrow printed locals |
| 3. Shifts: carry supplies a result bit and the outgoing carry. | Rotate through carry |
| 4. Division idioms: composition must connect the recognized chain to its certificate. | Unsigned reciprocal multiply/shift; Signed high-product quotient; Unsigned high-product quotient; Signed widening quotient; Named widening-product quotient; Multiply-back remainder chain; Following multiply/subtract remainder; Accept quotient equivalence; Accept remainder equivalence |
| 5. Address folding and memory: address arithmetic needs object, alias and frame facts. | Remove unsigned-load mask; Store-to-load forwarding; Fuse load/op/store; Forward spilled variables; Replace frame pointer; Scale pointer arithmetic and spell negative offsets; Select common type/casts; Fold byte pointer arithmetic; Replace raw load by named access; Promote saved parameters; Stack addresses to array offsets; ABI object access to local object; Fold structure scales/indexes; Read immutable literal bytes; Normalize word frame addresses and aliases; Known-bit extraction into stored bytes |
| 6. Other effects, control flow and floating expressions: finite scalar templates do not establish these contexts. | Identical-operand sub/xor/and/or; Recursive expression substitution; Remove single-use definition; Inline local copy; Inline into only reader; Share repeated expression; Fold SSA assignments and branches; Remove floating mask; Drop update masks; Substitute returned copy; Inline values into structured nodes; Pair calls and results; Runtime division remainder; Find redundant copies across blocks; Replace redundant structured copies; Drop unused argument-register result bindings; Permute x86 scratch registers for signature matching |
