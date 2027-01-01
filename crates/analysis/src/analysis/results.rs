//! Whether callers read what a function returns: its own body cannot tell a `void`
//! function from one that returns the register's value.

use std::collections::BTreeMap;
use std::sync::Arc;
use vlk_arch::arch::RegisterIndex;

use rustc_hash::{FxHashMap, FxHashSet};
use vlk_arch::arch::RETURN;
use vlk_base::target::Isa;
use vlk_ir::ir::visit::partial_write;
use vlk_ir::ir::{Block, Call, Expr, Operation, Select, Stmt, StmtKind, is_temp};
use vlk_loader::loader::Image;
use vlk_program::program::{BodyShown, Memo, Program, ResultFate as Fate, ResultUse};

use super::body_shown;
use crate::lift::transfers::{callers, calls_itself};

pub(crate) fn ignored_by_callers(program: &Program, addr: u64) -> bool {
    let Some(shown) = body_shown::of_code(program, addr) else {
        return false;
    };
    if callers(program, addr).is_empty() {
        return entered_by_processor(program, addr);
    }
    if shown.returns_value {
        return false;
    }
    let result = Followed::integer(program.image());
    !reads(program, addr, result, &mut FxHashSet::default()).0
        || left_alone::passes_nothing(program, addr)
}

/// Whether the processor enters the function at `addr` on an exception or an interrupt: it
/// passes it nothing, and gives every register back what it had once it returns.
fn entered_by_processor(program: &Program, addr: u64) -> bool {
    let image = program.image();
    image.isa == Isa::Arm32
        && (program.facts().handlers)
            .get_or_init(|| crate::lift::arm32_handlers(image))
            .contains(&addr)
}

/// Whether the known callers of `addr` all leave alone what it returns with in
/// `register`, where `instead` is the return register of the other kind.
pub(super) fn left_alone_by_callers(
    program: &Program,
    addr: u64,
    register: RegisterIndex,
    instead: RegisterIndex,
) -> bool {
    let result = Followed {
        register,
        instead: Some(instead),
    };
    !callers(program, addr).is_empty() && !reads(program, addr, result, &mut FxHashSet::default()).0
}

/// A register a function returns a value in.
#[derive(Clone, Copy, PartialEq)]
struct Followed {
    register: RegisterIndex,
    /// Where a function writes this one last and does not read it again, that is what it
    /// returns.
    instead: Option<RegisterIndex>,
}

impl Followed {
    fn integer(image: &Image) -> Self {
        Self {
            register: RETURN,
            instead: super::float_result::float_return_slot(image),
        }
    }
}

/// What the callers of a function do with the results that decide how many it returns.
struct Uses {
    /// How many of them callers use, up to the last one.
    used: usize,
    /// Those that a caller returns as the call left them, a bit for each.
    returned: Vec<(u64, u32)>,
}

/// The position of the last bit set, counted from one.
fn furthest(bits: u32) -> usize {
    (u32::BITS - bits.leading_zeros()) as usize
}

/// How many results the function at `addr` returns: those its callers use, and of those
/// a caller returns in turn as many as that one returns. `most` is asked only of a
/// function some of whose results are used. The facts may come from a file, and count no
/// more than there are `registers`.
fn settled(
    addr: u64,
    registers: usize,
    facts: &Memo<u64, usize>,
    uses: impl Fn(u64) -> Uses,
    most: impl Fn(u64) -> usize,
) -> usize {
    let mut counts: FxHashMap<u64, usize> = FxHashMap::default();
    let mut open = Vec::new();
    let mut work = vec![addr];
    while let Some(addr) = work.pop() {
        if counts.contains_key(&addr) {
            continue;
        }
        let known = facts.get(addr).map(|known| known.min(registers));
        counts.insert(addr, known.unwrap_or(0));
        if known.is_none() {
            let uses = uses(addr);
            work.extend(uses.returned.iter().map(|(caller, _)| *caller));
            open.push((addr, uses));
        }
    }
    let mut limits: FxHashMap<u64, usize> = FxHashMap::default();
    // The counts only grow, and the last found are the furthest up.
    let mut grown = true;
    while std::mem::take(&mut grown) {
        for (addr, uses) in open.iter().rev() {
            let passed = uses
                .returned
                .iter()
                .map(|(caller, bits)| furthest(bits & ((1 << counts[caller]) - 1)));
            let count = passed.fold(uses.used, usize::max);
            if count > counts[addr] {
                let count = count.min(*limits.entry(*addr).or_insert_with(|| most(*addr)));
                grown |= count > counts[addr];
                counts.insert(*addr, count);
            }
        }
    }
    facts.extend(open.iter().map(|(addr, _)| (*addr, counts[addr])));
    counts[&addr]
}

/// The integer registers the results of a Go function fill, where the binary
/// states them: its debug information, or the method table of a type for
/// one of the type's methods.
pub(crate) fn stated_results(image: &Image, addr: u64) -> Option<usize> {
    if !image.go_code(addr) {
        return None;
    }
    let filled = vlk_loader::loader::dwarf::go_results::result_registers(image, addr);
    filled
        .map(|filled| filled.integers)
        .or_else(|| image.go_types().methods.get(&addr).copied().flatten())
}

/// How many result registers past the first integer one the function returns values in.
/// The furthest one a path after a call reads counts with every one before it.
pub(crate) fn further_results(program: &Program, addr: u64) -> usize {
    let convention = crate::lift::language_convention(program.image(), addr);
    let registers = convention.integer_results().len().saturating_sub(1);
    settled(
        addr,
        registers,
        &program.facts().further_results,
        |addr| further_used(program, addr),
        |addr| {
            // Looked up last: few functions get this far.
            if super::import_arguments::undeclared(program.image(), addr)
                || returns_second(program, addr)
            {
                usize::MAX
            } else {
                0
            }
        },
    )
}

/// The values `ir` and each function it calls directly return, where callers read more
/// than one or a vector.
pub fn multiple_results(
    program: &Program,
    ir: &vlk_ir::ir::FunctionIr,
) -> BTreeMap<u64, Vec<vlk_ir::ir::ResultRegister>> {
    let stmts = ir.code.blocks.iter().flat_map(|block| &block.stmts);
    let called = stmts.filter_map(|stmt| crate::lift::called(program.image(), stmt));
    let functions: std::collections::BTreeSet<u64> = called.chain([ir.addr]).collect();
    functions
        .into_iter()
        .filter(|&addr| crate::lift::language_convention(program.image(), addr).several_values())
        .map(|addr| (addr, result_registers(program, addr)))
        .filter(|(_, results)| {
            results.len() > 1 || (results.iter()).any(|result| result.ty.vector_bytes().is_some())
        })
        .collect()
}

/// Whether the function is one the Go toolchain names as written for the
/// assembly ABI, which passes nothing in registers.
fn assembly(image: &Image, addr: u64) -> bool {
    image
        .functions
        .get(&addr)
        .and_then(|function| function.name.as_deref())
        .is_some_and(|name| name.ends_with(".abi0"))
}

/// Whether Go's function table lists the function as compiled, not written in assembly.
fn compiled(image: &Image, addr: u64) -> bool {
    use vlk_loader::loader::{Function, NameSource, go};
    let listed = |function: &Function| function.sources.contains(&NameSource::Pclntab);
    image.functions.get(&addr).is_some_and(listed)
        && go::assembly_functions(image).is_some_and(|assembly| !assembly.contains(&addr))
}

fn declared(image: &Image, addr: u64) -> bool {
    let Some(function) = image.functions.get(&addr) else {
        return true;
    };
    function.is_import_stub()
        || crate::conventions::undescribed::wide_float_function(image, addr).is_some()
        || vlk_loader::loader::dwarf::function_types(image, addr)
            .is_some_and(|types| crate::conventions::declared::result_type(&types).is_some())
        || function
            .name
            .as_deref()
            .is_some_and(|name| vlk_prototypes::prototypes::for_image(name, image).is_some())
}

/// The result registers past the first that the function may return a
/// value in. A register the function returns with unchanged is no result
/// of it; only the first may be, as an argument it returns as it got it.
fn further_result_registers(
    convention: vlk_types::types::Convention,
    summary: &vlk_program::program::Summary,
) -> Vec<RegisterIndex> {
    let go = convention.go_registers();
    let taken = integers_taken(convention, summary);
    convention
        .integer_results()
        .iter()
        .copied()
        .enumerate()
        .take_while(|(position, register)| {
            summary
                .clobbers
                .is_none_or(|clobbers| clobbers.contains(*register))
                || (*position == 0 && convention.arguments().first() == Some(register))
                || (go && *position < taken)
        })
        .map(|(_, register)| register)
        .skip(1)
        .collect()
}

fn integers_taken(
    convention: vlk_types::types::Convention,
    summary: &vlk_program::program::Summary,
) -> usize {
    summary
        .arguments
        .as_ref()
        .map_or(0, |arguments| arguments.count_in(convention.arguments()))
}

/// What `blocks` show of results.
pub(super) fn shown_by(image: &Image, blocks: &[Block]) -> BodyShown {
    BodyShown {
        returns_value: returns_value(image.isa, blocks),
        sets_result: kept::sets_result(blocks),
        writes_result: writes_result(blocks),
        results: result_fates(image, blocks).into(),
        further_results: further_uses(image, blocks).into(),
        ..BodyShown::default()
    }
}

/// What `blocks` do with the result of each function they call, apart from handing it to
/// another function, and whether they do that.
pub(super) fn result_fates(image: &Image, blocks: &[Block]) -> BTreeMap<u64, (Fate, bool)> {
    let result = Followed::integer(image);
    let mut found = BTreeMap::new();
    let mut successors = None;
    for (index, block) in blocks.iter().enumerate() {
        for (at, stmt) in block.stmts.iter().enumerate() {
            let Some(Call {
                target: Some(target),
                ..
            }) = stmt.call()
            else {
                continue;
            };
            let known = found.entry(*target).or_insert((Fate::Unused, false));
            if known.0 == Fate::Read {
                continue;
            }
            let successors =
                successors.get_or_insert_with(|| vlk_ir::ir::cfg::Cfg::normal(blocks).successors);
            let mut handed = false;
            let fate = fate(blocks, successors, (index, at + 1), result, &mut |_| {
                handed = true;
                Fate::Unused
            });
            *known = (fate.max(known.0), handed || known.1);
        }
    }
    found
}

/// The result registers that a function uses after its calls of each function, on some
/// path before anything writes them: what `blocks`, its body without the summaries of its
/// callees, shows.
fn further_uses(image: &Image, blocks: &[Block]) -> BTreeMap<u64, ResultUse> {
    let mut found: BTreeMap<u64, ResultUse> = BTreeMap::new();
    let mut successors = None;
    for (index, block) in blocks.iter().enumerate() {
        for (at, stmt) in block.stmts.iter().enumerate() {
            if let Some(Call { convention, .. }) = stmt.call()
                && convention.several_values()
                && let Some(target) = crate::lift::called(image, stmt)
                && let returned = crate::lift::language_convention(image, target)
                && returned.several_values()
            {
                let successors = successors
                    .get_or_insert_with(|| vlk_ir::ir::cfg::Cfg::normal(blocks).successors);
                let registers = registers::followed_registers(returned);
                let uses = found.entry(target).or_default();
                follow(image, blocks, successors, (index, at + 1), &registers, uses);
            }
        }
    }
    found.retain(|_, uses| {
        uses.handed.shrink_to_fit();
        *uses != ResultUse::default()
    });
    found
}

/// Adds to `uses` what the paths from `from`, a block and a position in it, do with
/// `registers`, which a call before it left.
fn follow(
    image: &Image,
    blocks: &[Block],
    successors: &vlk_ir::ir::cfg::Lists<usize>,
    from: (usize, usize),
    registers: &[RegisterIndex],
    uses: &mut ResultUse,
) {
    let all = (1u32 << registers.len()) - 1;
    let bits = |read: &FxHashSet<RegisterIndex>| {
        let among = registers.iter().enumerate();
        among
            .filter(|(_, register)| read.contains(register))
            .fold(0, |bits, (position, _)| bits | 1 << position)
    };
    // Go keeps no value in a register over a call, so what a path from this one reads
    // before anything writes it is what the callee left there.
    let mut reached: FxHashMap<usize, u32> = FxHashMap::default();
    let mut work = vec![(from.0, from.1, all)];
    while let Some((index, from, mut pending)) = work.pop() {
        for stmt in &blocks[index].stmts[from..] {
            // A write barrier writes only where it leaves its buffer.
            let barrier = matches!(stmt.call(), Some(Call { convention, .. }) if convention.go_write_barrier()
            );
            match &stmt.kind {
                StmtKind::Call(_) if barrier => {}
                // Another call writes them all. Its callee takes from here the arguments
                // it reads, which for Go are those its arguments list.
                StmtKind::Call(call) => {
                    let mut read = FxHashSet::default();
                    if let Some(target) = &call.through {
                        value_reads(target, &mut read);
                    }
                    let read = pending & bits(&read);
                    uses.read |= read;
                    pending &= !read;
                    if let Some(callee) = call.target
                        && call.through.is_none()
                        && (!call.convention.go_registers()
                            || vlk_loader::loader::go::argument_registers(image, callee).is_some())
                    {
                        let handed = (callee, call.convention, pending);
                        if !uses.handed.contains(&handed) {
                            uses.handed.push(handed);
                        }
                    }
                    pending = 0;
                }
                StmtKind::Unsupported { .. } => pending = 0,
                StmtKind::Ret { .. } => {
                    uses.returned |= pending;
                    pending = 0;
                }
                _ => {}
            }
            if pending == 0 {
                break;
            }
            let mut read = FxHashSet::default();
            for operand in stmt.operands() {
                value_reads(operand, &mut read);
            }
            // Writing part of a register keeps bits nobody reads; so does a bit scan,
            // which leaves it as it was only where the code makes no use of it.
            if let StmtKind::Assign { dest, value, .. } = &stmt.kind
                && (partial_write_of(value, dest.index)
                    || super::signature::scan_source(value, dest.index).is_some())
            {
                read.remove(&dest.index);
            }
            let written = vlk_ir::ir::visit::statement_writes(stmt)
                .into_iter()
                .collect();
            uses.read |= pending & bits(&read);
            pending &= !(bits(&read) | bits(&written));
            if pending == 0 {
                break;
            }
        }
        if pending == 0 {
            continue;
        }
        for &next in &successors[index] {
            let seen = reached.entry(next).or_default();
            let fresh = pending & !*seen;
            if fresh != 0 {
                *seen |= fresh;
                work.push((next, 0, fresh));
            }
        }
    }
}

/// What the callers of `addr`, itself among them, do with its further results, each
/// caller with its use.
fn uses_by_callers(program: &Program, addr: u64) -> Vec<(u64, ResultUse)> {
    uses_shown(program, addr, &body_shown::of_code)
}

fn uses_shown(
    program: &Program,
    addr: u64,
    shown: &dyn Fn(&Program, u64) -> Option<Arc<BodyShown>>,
) -> Vec<(u64, ResultUse)> {
    callers(program, addr)
        .iter()
        .chain([&addr])
        .filter_map(|&caller| {
            let shown = shown(program, caller)?;
            Some((caller, shown.further_results.get(addr)?.clone()))
        })
        .collect()
}

fn further_used(program: &Program, addr: u64) -> Uses {
    let image = program.image();
    let none = |used| Uses {
        used,
        returned: Vec::new(),
    };
    if let Some(results) = stated_results(image, addr) {
        return none(results.saturating_sub(1));
    }
    let convention = crate::lift::language_convention(image, addr);
    if !convention.several_results() {
        return none(0);
    }
    let go = convention.go_registers();
    if assembly(image, addr) {
        return none(0);
    }
    if super::import_arguments::undeclared(image, addr) {
        let kept = (1u32 << (convention.integer_results().len() - 1)) - 1;
        let uses = uses_by_callers(program, addr);
        let read = uses.iter().map(|(_, uses)| furthest(uses.read & kept));
        return none(read.max().unwrap_or(0));
    }
    // Go's summary says which registers to follow. Elsewhere there is one
    // further result register, which the summary can only rule out: unless
    // it is known already, it is asked once a caller is found reading that
    // register.
    let summary = if go {
        Some(super::summary::summary(program, addr))
    } else {
        program.facts().summaries.get(addr)
    };
    let ruled_out = |summary: &vlk_program::program::Summary| {
        summary.noreturn || further_result_registers(convention, summary).is_empty()
    };
    if summary.as_ref().is_some_and(ruled_out) {
        return none(0);
    }
    let uses = uses_by_callers(program, addr);
    let returned = kept::registers(program, addr);
    let left = !go
        && (returned.contains(convention.integer_results()[1])
            || registers::second_left(program, addr, false));
    if uses.is_empty() && !go && !left {
        return none(0);
    }
    let summary = summary.unwrap_or_default();
    let results = further_result_registers(convention, &summary);
    let every = (1u32 << results.len()) - 1;
    let noticed = |uses: &ResultUse| {
        let mut handed = uses.handed.iter();
        (uses.read | uses.returned) & every != 0 || handed.any(|(_, _, handed)| handed & every != 0)
    };
    if !uses.is_empty() && !left && !uses.iter().any(|(_, uses)| noticed(uses)) {
        return none(0);
    }
    // No more than it sets itself or takes as arguments, which it may
    // return as it got them: what else it returns with as it was on entry
    // is no result of its own.
    let Some(own) = body(program, addr) else {
        return none(0);
    };
    // Elsewhere a function may leave the second register unset where its
    // value has no second word, as an absent slice has none.
    let first = if go { convention.results()[0] } else { RETURN };
    let registers: Vec<RegisterIndex> = std::iter::once(first)
        .chain(results.iter().copied())
        .collect();
    let taken = if go {
        let taken = integers_taken(convention, &summary);
        registers.iter().copied().take(taken).collect()
    } else {
        returned::entered(program, addr, convention)
    };
    let mut active = FxHashSet::from_iter([addr]);
    let set = returned::set_on_every_path(
        &own,
        &registers,
        taken,
        &mut |call| returned::integer_results_of(program, call, &mut active).0,
        &mut |call| returned::never_returns(program, call),
        None,
    );
    // Without the first there is no second.
    let Some(set) = set.checked_sub(1) else {
        return none(0);
    };
    // A caller that returns without reading it tells less: there the
    // function has to set the register itself, on every path.
    let passed_on = go || set >= results.len();
    let results = if go {
        &results[..set.min(results.len())]
    } else {
        &results[..]
    };
    if results.is_empty() {
        return none(0);
    }
    // A function value, as a closure is, is called where the calls do not name it.
    if uses.is_empty() && go {
        let left = results
            .iter()
            .take_while(|register| returned::leaves_unread(program, &own, **register, true));
        return none(if compiled(image, addr) {
            left.count()
        } else {
            0
        });
    }
    let kept = (1u32 << results.len()) - 1;
    let mut used = usize::from(left);
    for (_, uses) in &uses {
        used = used.max(furthest(uses.read & kept));
        for (callee, convention, handed) in &uses.handed {
            // Outside Go the arguments a callee reads are found from its body, so another
            // call to the function itself would only repeat what is being decided.
            if (!convention.go_registers() && *callee == addr) || furthest(handed & kept) <= used {
                continue;
            }
            let summary = super::summary::summary(program, *callee);
            let Some(arguments) = summary.arguments else {
                continue;
            };
            // That it may take further arguments is no use of the register.
            let takes = |register| {
                if go {
                    arguments.may_take(*convention, register)
                } else {
                    arguments.registers().any(|taken| taken == register)
                }
            };
            let taken = results
                .iter()
                .enumerate()
                .filter(|(_, register)| {
                    takes(**register) && arguments.read.is_none_or(|read| read.contains(**register))
                })
                .fold(0, |taken, (position, _)| taken | 1 << position);
            used = used.max(furthest(handed & taken));
        }
    }
    let returned = uses
        .iter()
        .map(|(caller, uses)| (*caller, uses.returned & kept))
        .filter(|(caller, bits)| passed_on && *caller != addr && furthest(*bits) > used)
        .collect();
    Uses { used, returned }
}

/// Whether what the code of the function and its declaration tell allows a second result:
/// outside Go, the second word of a value.
fn returns_second(program: &Program, addr: u64) -> bool {
    let image = program.image();
    let convention = crate::lift::language_convention(image, addr);
    if convention.go_registers() {
        return true;
    }
    let summary = super::summary::summary(program, addr);
    let results = further_result_registers(convention, &summary);
    let taken = &convention.arguments()[..integers_taken(convention, &summary)];
    !summary.noreturn
        && !declared(image, addr)
        && results.first().is_some_and(|second| {
            body(program, addr).is_some_and(|own| {
                !returned::in_memory(image.isa, convention, &own, *second, taken)
            })
        })
}

/// The registers whose values `expr` depends on: a register compared with
/// or subtracted from itself, as `sbb` of a register and itself does to
/// spread the carry, is none.
fn value_reads(expr: &Expr, into: &mut FxHashSet<RegisterIndex>) {
    match expr {
        Expr::Reg { index, .. } => {
            into.insert(*index);
        }
        Expr::Select(select)
            if let Select {
                lhs,
                rhs,
                then,
                els,
                ..
            } = &**select
                && lhs == rhs =>
        {
            value_reads(then, into);
            value_reads(els, into);
        }
        Expr::Bin {
            op: vlk_ir::ir::BinOp::Sub | vlk_ir::ir::BinOp::Xor,
            lhs,
            rhs,
            ..
        } if lhs == rhs => {}
        _ => {
            for child in vlk_ir::ir::visit::children(expr) {
                value_reads(child, into);
            }
        }
    }
}

/// Whether `value`, written to `register`, keeps some of its bits and reads it for
/// nothing else.
fn partial_write_of(value: &Expr, register: RegisterIndex) -> bool {
    partial_write(value, register)
        .is_some_and(|(_, written)| !vlk_ir::ir::visit::reads_register(written, register))
}

/// Whether some path returns with the return register holding no value of
/// the function's: as the caller left it, where it passes no argument, or as
/// a call left it whose callee returns nothing there. A function that
/// returns a value sets it on every path.
pub(crate) fn returns_unset(
    program: &Program,
    addr: u64,
    blocks: &[Block],
    convention: vlk_types::types::Convention,
) -> bool {
    if convention.results().is_empty() || blocks.is_empty() {
        return false;
    }
    let (registers, taken) = returned::result_registers(program, addr, convention);
    let mut active = FxHashSet::from_iter([addr]);
    returned::set_on_every_path(
        blocks,
        &registers[..1],
        taken,
        &mut |call| returned::integer_results_of(program, call, &mut active).0,
        &mut |call| returned::never_returns(program, call),
        returned::table_distance(program, addr),
    ) == 0
}

/// The body without its callees' summaries, which would take lifting
/// everything they reach: a call then names no arguments.
#[expect(
    clippy::rc_buffer,
    reason = "Shared blocks retain Vec ownership so an unshared lift can be taken without cloning its blocks."
)]
pub(super) fn body(program: &Program, addr: u64) -> Option<std::sync::Arc<Vec<Block>>> {
    let image = program.image();
    let value = image.functions.get(&addr)?;
    if value.is_import_stub() {
        return None;
    }
    super::summary::body(program, addr, &|_| vlk_program::program::Summary::default())
}

/// Whether some caller of `addr` reads what it leaves in the result register `result`,
/// and whether the answer leaned on a function still being decided, which `active` holds;
/// such an answer is not kept.
fn reads(
    program: &Program,
    addr: u64,
    result: Followed,
    active: &mut FxHashSet<(u64, RegisterIndex)>,
) -> (bool, bool) {
    // A cycle of calls passing the result on reads it only if something
    // outside the cycle does.
    program
        .facts()
        .result_reads
        .decide((addr, result.register), active, false, |active| {
            let callers = callers(program, addr);
            let callers = || callers.iter().copied().chain([addr]);
            // Most callers show what they do with it without their bodies lifted again.
            let followed = result == Followed::integer(program.image());
            let shows = |caller| {
                followed
                    .then(|| body_shown::of_code(program, caller))
                    .flatten()
            };
            // None of it where that depends on a function it hands the result to.
            let fate_in = |shown: &BodyShown| {
                let (fate, handed) = shown.results.get(addr).copied()?;
                Some((fate == Fate::Read || !handed).then_some(fate))
            };
            if callers()
                .filter_map(shows)
                .any(|shown| fate_in(&shown) == Some(Some(Fate::Read)))
            {
                return (true, false);
            }
            let mut provisional = false;
            let mut read = false;
            let mut called = false;
            let mut known = FxHashMap::default();
            for caller in callers() {
                let shown = shows(caller);
                let fate = match shown.as_deref().map(fate_in) {
                    Some(None) => None,
                    Some(Some(Some(fate))) => Some(fate),
                    _ => {
                        let Some(blocks) = body(program, caller) else {
                            read = true;
                            break;
                        };
                        fate_after(&blocks, addr, result, &mut |call| {
                            handed(program, call, result, &mut known)
                        })
                    }
                };
                called |= fate.is_some() && caller != addr;
                if fate == Some(Fate::Read) {
                    read = true;
                    break;
                }
                let returned = fate == Some(Fate::Returned);
                // A result passed on to the caller's return is read when the caller
                // returns a value: an explicit assignment, one its own callers read,
                // or, without callers, any value its body leaves in the register.
                // A caller declared to return nothing, or a value of the other kind,
                // returns no value in the register, and neither does one that passes nothing
                // there.
                let returns_other = || {
                    declares_result(program.image(), caller, result.register) == Some(false)
                        || entered_by_processor(program, caller)
                        || followed && left_alone::passes_nothing(program, caller)
                };
                if returned && caller != addr && !returns_other() {
                    let shown =
                        body_shown::of_code(program, caller).filter(|_| result.register == RETURN);
                    let returns_value = if shown.as_ref().is_some_and(|shown| shown.returns_value) {
                        true
                    } else if self::callers(program, caller).is_empty() {
                        shown.is_none_or(|shown| shown.writes_result)
                    } else {
                        let (value, leaned) = reads(program, caller, result, active);
                        provisional |= leaned;
                        value
                    };
                    if returns_value {
                        read = true;
                        break;
                    }
                }
            }
            // A function that takes the address of this one is listed as a caller too: whoever
            // calls it through that may read the result.
            read |= !called;
            (read, provisional && !read)
        })
}

/// Whether the debug information declares that the function at `addr` returns a value of the
/// kind that comes back in `register`; none where it does not tell.
fn declares_result(image: &Image, addr: u64, register: RegisterIndex) -> Option<bool> {
    let types = vlk_loader::loader::dwarf::function_types(image, addr)?;
    let ret = types.ret.clone()?;
    Some(ret != vlk_types::types::CType::Void && ret.precision().is_some() != (register == RETURN))
}

/// Whether some known caller of `addr` observes more than the bits `low` of its result,
/// itself or through a caller it returns the result to. Where such a caller has no known
/// callers itself, `unknown` says whether whoever calls it does.
pub(super) fn read_past(program: &Program, addr: u64, low: u64, unknown: bool) -> bool {
    let mut seen = FxHashSet::from_iter([addr]);
    let mut pending = vec![addr];
    while let Some(callee) = pending.pop() {
        let itself = calls_itself(program, callee).then_some(&callee);
        for &caller in callers(program, callee).iter().chain(itself) {
            let observed = observed_of_results(program, caller, low);
            let Some([whole, part]) = observed.map(|observed| {
                let of = observed.get(&callee);
                of.copied().unwrap_or_default()
            }) else {
                return true;
            };
            // What it returns may be read whole, which can only show more.
            if whole <= low {
                continue;
            }
            if part > low {
                return true;
            }
            if seen.insert(caller) {
                if unknown && callers(program, caller).is_empty() {
                    return true;
                }
                pending.push(caller);
            }
        }
    }
    false
}

/// The bits the function at `addr` observes of what each callee returns, where all of its own
/// result is read and where only the bits `low` are; none where its code does not tell.
fn observed_of_results(
    program: &Program,
    addr: u64,
    low: u64,
) -> Option<std::sync::Arc<FxHashMap<u64, [u64; 2]>>> {
    program.facts().results_observed.get_or((addr, low), || {
        let blocks = body(program, addr)?;
        let ir = super::summary::whole(program.image(), addr, &blocks);
        crate::ssa::result_demands(ir, [u64::MAX, low]).map(std::sync::Arc::new)
    })
}

fn writes_result(blocks: &[Block]) -> bool {
    blocks.iter().flat_map(|block| &block.stmts).any(|stmt| {
        matches!(&stmt.kind, StmtKind::Assign { dest, .. } if dest.index == RETURN)
            || matches!(&stmt.kind, StmtKind::Call(_))
    })
}

/// Whether a path returns a constant or assigns a value used only by its
/// return. Known callers may discard a result even though others can use it.
/// A constant that a store also takes was only put in a register for the return
/// where the store needs none for it. What the lift computes of the value and
/// nothing reads, as a flag, is no use of it.
pub(super) fn returns_value(isa: Isa, blocks: &[Block]) -> bool {
    let cfg = vlk_ir::ir::cfg::Cfg::normal(blocks);
    let predecessors = &cfg.predecessors;
    let mut pending: Vec<_> = (0..blocks.len())
        .filter(|index| {
            matches!(
                blocks[*index].stmts.last(),
                Some(Stmt {
                    kind: StmtKind::Ret { .. },
                    ..
                })
            )
        })
        .map(|index| (index, false))
        .collect();
    // The temporaries some block reads that another set.
    let mut handed_on = FxHashSet::default();
    for block in blocks {
        let mut set = FxHashSet::default();
        for stmt in &block.stmts {
            vlk_ir::ir::visit::for_each_read(stmt, |register| {
                if is_temp(register) && !set.contains(&register) {
                    handed_on.insert(register);
                }
            });
            vlk_ir::ir::visit::for_each_write(stmt, |register| {
                if is_temp(register) {
                    set.insert(register);
                }
            });
        }
    }
    let mut seen = FxHashSet::default();
    while let Some((index, mut used)) = pending.pop() {
        if !seen.insert((index, used)) {
            continue;
        }
        let mut defined = false;
        let mut needed = handed_on.clone();
        for (position, stmt) in blocks[index].stmts.iter().enumerate().rev() {
            if matches!(&stmt.kind, StmtKind::Ret { .. }) {
                continue;
            }
            if matches!(&stmt.kind, StmtKind::Assign { dest, .. }
                if is_temp(dest.index) && !needed.remove(&dest.index))
            {
                continue;
            }
            if vlk_ir::ir::visit::statement_writes_register(stmt, RETURN) {
                let nothing = matches!(
                    &stmt.kind,
                    StmtKind::Assign {
                        value: Expr::Apply {
                            op: Operation::Undefined,
                            ..
                        },
                        ..
                    }
                );
                if !nothing
                    && matches!(&stmt.kind, StmtKind::Assign { value, .. }
                    if !used || matches!(value, Expr::Const(value, _)
                        if vlk_arch::arch::stores_constant(isa, *value)))
                    && !hands_on(blocks, &cfg, (index, position + 1))
                {
                    return true;
                }
                defined = true;
                break;
            }
            vlk_ir::ir::visit::for_each_read(stmt, |register| {
                used |= register == RETURN;
                if is_temp(register) {
                    needed.insert(register);
                }
            });
        }
        if !defined {
            for previous in &predecessors[index] {
                pending.push((*previous, used));
            }
        }
    }
    false
}

/// Whether a path from `from`, a block and a position in it, gets to a call that may take as an
/// argument what the return register holds there.
fn hands_on(blocks: &[Block], cfg: &vlk_ir::ir::cfg::Cfg, from: (usize, usize)) -> bool {
    returned::reaches(blocks, cfg, from, &|stmt| match stmt.call() {
        Some(call)
            if call.args.is_none() && call.convention.arguments().first() == Some(&RETURN) =>
        {
            Some(true)
        }
        _ => vlk_ir::ir::visit::statement_writes_register(stmt, RETURN).then_some(false),
    })
}

/// Whether some caller of `addr` itself computes with what a call leaves in `register`.
/// Neither passing nor returning it on tells that, for a caller may leave it by accident.
pub(super) fn read_by_callers(program: &Program, addr: u64, register: RegisterIndex) -> bool {
    callers(program, addr).iter().chain([&addr]).any(|&caller| {
        let reads =
            body_shown::of_code(program, caller).is_some_and(|shown| shown.read.contains(register));
        reads
            && program
                .facts()
                .read_after_calls
                .get_or((caller, register), || {
                    let found = body(program, caller).map(|blocks| read_of(&blocks, register));
                    std::sync::Arc::new(found.unwrap_or_default())
                })
                .contains(&addr)
    })
}

/// The functions `blocks` call and compute with what they leave in `register`.
fn read_of(blocks: &[Block], register: RegisterIndex) -> FxHashSet<u64> {
    let mut calls: FxHashMap<u64, Vec<(usize, usize)>> = FxHashMap::default();
    for (index, block) in blocks.iter().enumerate() {
        for (position, stmt) in block.stmts.iter().enumerate() {
            if let Some(target) = stmt.call().and_then(|call| call.target) {
                calls.entry(target).or_default().push((index, position));
            }
        }
    }
    let successors = vlk_ir::ir::cfg::Cfg::normal(blocks).successors;
    calls.retain(|_, calls| reads_after(blocks, &successors, calls, register));
    calls.into_keys().collect()
}

/// Whether the code computes with what one of `calls`, each at a statement of a block, leaves
/// in `register`.
pub(super) fn read_after(
    blocks: &[Block],
    calls: Vec<(usize, usize)>,
    register: RegisterIndex,
) -> bool {
    let successors = vlk_ir::ir::cfg::Cfg::normal(blocks).successors;
    reads_after(blocks, &successors, &calls, register)
}

fn reads_after(
    blocks: &[Block],
    successors: &vlk_ir::ir::cfg::Lists<usize>,
    calls: &[(usize, usize)],
    register: RegisterIndex,
) -> bool {
    let after = calls.iter();
    let mut pending: Vec<_> = after.map(|&(index, call)| (index, call + 1)).collect();
    let mut seen = FxHashSet::default();
    while let Some((index, position)) = pending.pop() {
        let fate = blocks[index].stmts[position..].iter().find_map(|stmt| {
            if matches!(&stmt.kind, StmtKind::Call(_) | StmtKind::Unsupported { .. }) {
                return Some(Fate::Unused);
            }
            event(stmt, register, &mut |_| Fate::Unused)
        });
        match fate {
            Some(Fate::Read) => return true,
            Some(_) => {}
            None => {
                let unseen = successors[index].iter().filter(|next| seen.insert(**next));
                pending.extend(unseen.map(|next| (*next, 0)));
            }
        }
    }
    false
}

/// What the name of the function at `target` tells of it.
fn named_callee(image: &Image, target: u64) -> vlk_program::program::Summary {
    match image.imports.get(&target) {
        Some(name) if !image.functions.contains_key(&target) => {
            crate::conventions::named::import(image, name)
        }
        _ => crate::conventions::named::by_name(image, target),
    }
}

/// What the function `call` reaches does with the value the register of `result` has when it
/// is called. `known` holds the answers so far, None for a function under way.
fn handed(
    program: &Program,
    call: &Stmt,
    result: Followed,
    known: &mut FxHashMap<u64, Option<Fate>>,
) -> Fate {
    const UNDER_WAY: usize = 64;
    let image = program.image();
    if !passed_in(call, result.register).1 {
        return Fate::Read;
    }
    let Some(target) = crate::lift::called(image, call) else {
        return Fate::Read;
    };
    if let Some(fate) = known.get(&target) {
        return fate.unwrap_or(Fate::Read);
    }
    if known.values().filter(|fate| fate.is_none()).count() == UNDER_WAY {
        return Fate::Read;
    }
    let named = named_callee(image, target);
    if named.arguments.is_some_and(|named| {
        named.further.is_none() && named.registers().all(|taken| taken != result.register)
    }) {
        return Fate::Unused;
    }
    known.insert(target, None);
    let fate = body(program, target).map_or(Fate::Read, |blocks| {
        let successors = vlk_ir::ir::cfg::Cfg::normal(&blocks).successors;
        fate(&blocks, &successors, (0, 0), result, &mut |call| {
            handed(program, call, result, known)
        })
    });
    known.insert(target, Some(fate));
    fate
}

/// The most that `blocks` do with what the function at `addr` leaves in the register of
/// `result`, where they call it.
fn fate_after(
    blocks: &[Block],
    addr: u64,
    result: Followed,
    handed: &mut dyn FnMut(&Stmt) -> Fate,
) -> Option<Fate> {
    let successors = vlk_ir::ir::cfg::Cfg::normal(blocks).successors;
    let mut worst = None;
    for (index, block) in blocks.iter().enumerate() {
        for (position, stmt) in block.stmts.iter().enumerate() {
            if matches!(stmt.call(), Some(Call { target: Some(target), .. })
                if *target == addr)
            {
                let from = (index, position + 1);
                worst = worst.max(Some(fate(blocks, &successors, from, result, handed)));
            }
        }
    }
    worst
}

/// The most that is done with the value in the register of `result` on the paths from
/// `from`, a block and a position in it. `handed` tells what a function
/// called with that value in its first argument register does with it.
fn fate(
    blocks: &[Block],
    successors: &vlk_ir::ir::cfg::Lists<usize>,
    from: (usize, usize),
    result: Followed,
    handed: &mut dyn FnMut(&Stmt) -> Fate,
) -> Fate {
    let mut worst = Fate::Unused;
    let mut seen = FxHashSet::default();
    let mut pending = vec![(from.0, from.1, false)];
    while let Some((index, position, mut instead)) = pending.pop() {
        if let Some(fate) = blocks[index].stmts[position..].iter().find_map(|stmt| {
            instead &= matches!(&stmt.kind, StmtKind::Ret { .. })
                || !result
                    .instead
                    .is_some_and(|other| vlk_ir::ir::visit::statement_reads_register(stmt, other));
            // A pop into it may only free the stack.
            instead |= matches!(&stmt.kind, StmtKind::Assign { dest, value, .. }
                if Some(dest.index) == result.instead
                    && !matches!(value, Expr::Load { addr, .. }
                        if matches!(addr.as_ref(), Expr::Reg { .. })));
            event(stmt, result.register, handed)
        }) {
            let other = instead && fate == Fate::Returned;
            worst = worst.max(if other { Fate::Unused } else { fate });
        } else if successors[index].is_empty() {
            // A block that ends without a successor runs into unknown code.
            return Fate::Read;
        } else {
            let unseen = successors[index]
                .iter()
                .filter(|next| seen.insert((**next, instead)));
            pending.extend(unseen.map(|next| (*next, 0, instead)));
        }
    }
    worst
}

/// Leaves no value in a register that held where a jump through a table goes, for each of
/// `held`, a block and its register, where nothing reads it after the jump but the returns
/// it may still be in and calls not known to take it: no program returns the address of
/// one of its cases or passes it on.
pub(super) fn forget_jump_targets(
    image: &Image,
    blocks: &mut [Block],
    held: &[(usize, RegisterIndex)],
) {
    if held.is_empty() {
        return;
    }
    let successors = vlk_ir::ir::cfg::Cfg::normal(blocks).successors;
    for &(block, register) in held {
        let jump = blocks[block].stmts.len() - 1;
        forget_unread(image, blocks, &successors, (block, jump), register);
    }
}

/// Leaves no value in `register` at `from`, a block and a position in it, where nothing after
/// it reads the register but returns and calls not known to take it.
pub(super) fn forget_unread(
    image: &Image,
    blocks: &mut [Block],
    successors: &vlk_ir::ir::cfg::Lists<usize>,
    from: (usize, usize),
    register: RegisterIndex,
) {
    let result = Followed {
        register,
        instead: None,
    };
    // A call that counts the floats it passes there sets the count itself.
    let mut handed = |call: &Stmt| match &call.kind {
        StmtKind::Call(call)
            if crate::lift::counts_floats_in(call.convention) == Some(register) =>
        {
            Fate::Unused
        }
        _ if crate::lift::called(image, call)
            .and_then(|target| named_callee(image, target).arguments)
            .is_some_and(|named| named.registers().any(|taken| taken == register)) =>
        {
            Fate::Read
        }
        _ => Fate::Unused,
    };
    if fate(blocks, successors, from, result, &mut handed) == Fate::Read {
        return;
    }
    let forgotten = Stmt::assign(
        vlk_ir::ir::RegRef {
            index: register,
            width: vlk_arch::arch::pointer_bits(image.isa),
        },
        Expr::apply(Operation::Undefined, Vec::new()),
    );
    blocks[from.0].stmts.insert(from.1, forgotten);
}

/// Whether `register` is an argument register of a call, or where it counts the floats it
/// passes; and whether it is the first of its kind or that count.
fn passed_in(stmt: &Stmt, register: RegisterIndex) -> (bool, bool) {
    let Some(Call { convention, .. }) = stmt.call() else {
        return (false, false);
    };
    let counts = crate::lift::counts_floats_in(*convention) == Some(register);
    let places = [convention.arguments(), convention.float_arguments()]
        .map(|registers| registers.iter().position(|each| *each == register));
    (
        counts || places.iter().any(Option::is_some),
        counts || places.contains(&Some(0)),
    )
}

fn event(
    stmt: &Stmt,
    register: RegisterIndex,
    handed: &mut dyn FnMut(&Stmt) -> Fate,
) -> Option<Fate> {
    let reads = |expr: &Expr| vlk_ir::ir::visit::reads_register(expr, register);
    match stmt {
        Stmt {
            kind: StmtKind::Assign { dest, value, .. },
            ..
        } if dest.index == register => {
            // A write of the low bits keeps the rest without reading it.
            if let Some((_, written)) = partial_write(value, register) {
                return reads(written).then_some(Fate::Read);
            }
            Some(if reads(value) {
                Fate::Read
            } else {
                Fate::Unused
            })
        }
        Stmt {
            kind: StmtKind::Ret { .. },
            ..
        } => Some(Fate::Returned),
        Stmt {
            kind: StmtKind::Trap(_),
            ..
        }
        | Stmt {
            kind: StmtKind::ExceptionReturn,
            ..
        } => Some(Fate::Unused),
        Stmt {
            kind: StmtKind::Unsupported { .. },
            ..
        } => {
            if vlk_ir::ir::visit::unsupported_reads(stmt, register) == Some(true) {
                Some(Fate::Read)
            } else {
                vlk_ir::ir::visit::statement_writes_register(stmt, register).then_some(Fate::Unused)
            }
        }
        // A call whose arguments are unknown may take the result as one,
        // where the register also passes one.
        Stmt {
            kind: StmtKind::Call(call),
            ..
        } if call.args.is_none() && passed_in(stmt, register).0 => match handed(stmt) {
            // It leaves the value where it was.
            Fate::Returned => None,
            fate => Some(fate),
        },
        Stmt {
            kind: StmtKind::Call(_),
            ..
        } => {
            if vlk_ir::ir::visit::statement_reads_register(stmt, register) {
                Some(Fate::Read)
            } else if vlk_ir::ir::visit::statement_writes_register(stmt, register) {
                Some(Fate::Unused)
            } else {
                None
            }
        }
        other => other
            .operands()
            .into_iter()
            .any(reads)
            .then_some(Fate::Read),
    }
}

pub(crate) mod cleared;
pub(crate) mod kept;
pub(crate) mod left;
pub(crate) mod left_alone;
pub(crate) mod registers;
pub(crate) use registers::{first_integer_read, float_members, result_registers};
mod returned;
pub(crate) use returned::{
    Beside, addresses_memory, leaves, leaves_extension, leaves_unread, left_beside, left_by_call,
    reaches, returns_entry,
};

#[cfg(test)]
mod tests;
