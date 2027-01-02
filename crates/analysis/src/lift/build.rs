use std::collections::BTreeSet;

use rustc_hash::{FxHashMap, FxHashSet};

use vlk_base::error::LiftError;
use vlk_base::target::Isa;
use vlk_ir::ir::{Block, Expr, Stmt, StmtKind, visit};
use vlk_loader::loader::Image;
use vlk_program::program::Program;
use vlk_types::types::CallKind;

use super::carry::{self, Carried, Exit, drop_unread_compare_operands, finish_block};
use super::execution::{self, Mode};
use super::machine::{Decoded, Machine};
use super::{Summaries, calls, constants, exits, origins, rounding};

/// Fills in what an instruction's statements leave open: the registers an unsupported
/// instruction may write and read, and unknown flags where the lifter did not say.
fn finish_instruction<M: Machine>(machine: &mut M, instruction: &M::Instruction, from: usize) {
    let from = from.min(machine.out().stmts.len());
    let open = |stmt: &Stmt| matches!(&stmt.kind, StmtKind::Unsupported { writes: None, .. });
    if let Some(first) = machine.out().stmts[from..].iter().position(open) {
        let changed = machine.written(instruction);
        let out = machine.out();
        for mut stmt in out.stmts.split_off(from + first) {
            if let StmtKind::Unsupported { writes, .. } = &mut stmt.kind
                && writes.is_none()
            {
                writes.clone_from(&changed);
                // Flags the instruction set itself read what it left.
                if !out.flags.written {
                    out.push_writing(stmt);
                    continue;
                }
            }
            out.stmts.push(stmt);
        }
    }
    let unsupported = machine.out().stmts[from..]
        .iter()
        .any(|stmt| matches!(&stmt.kind, StmtKind::Unsupported { .. }));
    if unsupported {
        let used = machine.used(instruction);
        for stmt in &mut machine.out().stmts[from..] {
            if let StmtKind::Unsupported { reads, .. } = &mut stmt.kind {
                reads.clone_from(&used);
            }
        }
    }
    let sets = machine.sets_flags(instruction);
    let reads = machine.reads_flags(instruction);
    let state = &mut machine.out().flags;
    // Flags the instruction sets in a way not modelled are unknown.
    if sets && !state.written {
        state.pending = None;
    }
    state.touched |= sets || state.written || (unsupported && !reads);
}

/// Lets `stmts`, which the instruction at `range` became, go to or use the place that stands
/// for what a relocation puts there that was not applied. Returns what to say where they
/// cannot; `flags` tells whether the instruction sets flags, whose operands are not among them.
fn unresolved(
    image: &Image,
    range: std::ops::Range<u64>,
    stmts: &mut [Stmt],
    flags: bool,
) -> Option<String> {
    let start = range.start;
    let (at, relocation) = image.unresolved_relocations.range(range).next()?;
    let place = [start, *at]
        .iter()
        .find_map(|at| image.relocations.get(at).copied());
    let branches = stmts.iter().any(|stmt| match &stmt.kind {
        StmtKind::Br { target, .. }
        | StmtKind::Brif { target, .. }
        | StmtKind::BrifFlags { target, .. } => place == Some(*target),
        StmtKind::Call(call) => place.is_some() && call.target == place,
        _ => false,
    });
    if branches || !flags && place.is_some_and(|place| uses_place(stmts, place)) {
        return None;
    }
    let relocation = vlk_base::text::in_comment(relocation);
    Some(format!("relocation not applied at 0x{at:x}: {relocation}"))
}

/// Makes `place` the address that `stmts` form, or read or write at, unless they do more.
fn uses_place(stmts: &mut [Stmt], place: u64) -> bool {
    let mut registers = 0;
    let simple = stmts.iter().all(|stmt| match &stmt.kind {
        StmtKind::Assign { dest, .. } => {
            registers += usize::from(!vlk_ir::ir::is_temp(dest.index));
            true
        }
        // A constant may be what the relocation gives, as may the address.
        StmtKind::Store { value, .. } => !matches!(value, Expr::Const(..)),
        _ => false,
    });
    if stmts.is_empty() || !simple || registers > 1 {
        return false;
    }
    for stmt in stmts {
        match &mut stmt.kind {
            StmtKind::Assign { value, .. } => {
                if !loads_at(value, place) {
                    *value = Expr::address(place);
                }
            }
            StmtKind::Store { addr, value, .. } => {
                *addr = Expr::address(place);
                loads_at(value, place);
            }
            _ => {}
        }
    }
    true
}

/// Makes `place` the address of the loads in `value`, and says whether it has any.
fn loads_at(value: &mut Expr, place: u64) -> bool {
    if let Expr::Load { addr, .. } = value {
        **addr = Expr::address(place);
        return true;
    }
    let mut any = false;
    for child in visit::children_mut(value) {
        any |= loads_at(child, place);
    }
    any
}

fn begin<M: Machine>(machine: &mut M, calls: &mut calls::Calls, carried: &Carried, address: u64) {
    calls.enter(address, carried.constants.get(&address));
    let state = &mut machine.out().flags;
    state.pending = carried.entry.get(&address).map(|(_, flags)| flags.clone());
    state.touched = false;
    state.wanted.set(0);
    machine.enter_block();
}

fn end<M: Machine>(
    machine: &mut M,
    (isa, mode): (Isa, Mode),
    start: u64,
    mut stmts: Vec<Stmt>,
    carried: &Carried,
    exits: &mut FxHashMap<u64, Exit>,
) -> Block {
    let state = &machine.out().flags;
    let mut exit = Exit {
        flags: state.pending.clone(),
        touched: state.touched,
        wanted: state.wanted.get(),
    };
    if matches!(
        mode,
        Mode::Execution {
            returns_flags: true
        }
    ) && let Some(Stmt {
        kind: StmtKind::Ret { .. },
        ..
    }) = stmts.last()
    {
        match exit
            .flags
            .as_ref()
            .and_then(|flags| carry::leave(flags, isa))
        {
            Some(values) => drop(stmts.splice(stmts.len() - 1..stmts.len() - 1, values)),
            None => exit.wanted = super::flags::ALL,
        }
    }
    finish_block(exit, isa, start, stmts, carried, exits)
}

/// Whether the last of `blocks` ends in a branch that goes on past it when it is not taken.
fn branch_runs_on(blocks: &[Block]) -> bool {
    let last = blocks.last().and_then(|block| block.stmts.last());
    last.is_some_and(|stmt| stmt.targets().next().is_some()) && vlk_ir::ir::cfg::runs_on(last)
}

/// The address closest before `end` at which neither code nor a block begins.
fn unused_before<I>(
    end: u64,
    decoded: &[Decoded<I>],
    targets: &FxHashSet<u64>,
    blocks: &[Block],
) -> u64 {
    let used = |at: &u64| {
        targets.contains(at)
            || decoded.iter().any(|d| d.pc == *at)
            || blocks.iter().any(|block| block.start == *at)
    };
    (0..end).rev().find(|at| !used(at)).unwrap_or(end)
}

/// What a function is lifted for, and with what knowledge of the rest of the program.
#[derive(Clone, Copy)]
pub(super) struct Request<'a> {
    pub(super) program: &'a Program,
    pub(super) summaries: Summaries<'a>,
    /// Block starts the branches alone do not show.
    pub(super) extra_targets: &'a FxHashSet<u64>,
    pub(super) mode: Mode,
}

pub(super) type Decoder<'a, I> = &'a dyn Fn(&[u8], u64) -> (Vec<Decoded<I>>, Option<String>);

/// The function's blocks, lifted again with the code its branches out
/// continue in, which is no tail call, until no more such code turns up.
pub(super) fn lift_continuing<M: Machine>(
    request: Request<'_>,
    machine: impl Fn() -> M,
    addr: u64,
    bytes: &[u8],
    decode: Decoder<'_, M::Instruction>,
) -> Result<Vec<Block>, LiftError> {
    let image = request.program.image();
    let mut pulled = exits::ContinuedCode::new();
    let mut targets = request.extra_targets.clone();
    loop {
        let decoder = machine();
        let (mut decoded, mut stop, outside) =
            decode_with_fragments(image, &decoder, addr, bytes, decode, &pulled);
        if !outside.is_empty()
            && follow_jumps(
                image,
                &decoder,
                addr,
                &decoded,
                outside,
                decode,
                &mut pulled,
            )
        {
            (decoded, stop, _) =
                decode_with_fragments(image, &decoder, addr, bytes, decode, &pulled);
        }
        let known_targets = Request {
            extra_targets: &targets,
            ..request
        };
        let mut built = build_carrying(known_targets, &machine, addr, &decoded, stop, &pulled)?;
        let known = (pulled.len(), targets.len());
        targets.extend(built.jumps);
        pulled.extend(built.pulled);
        if known == (pulled.len(), targets.len()) {
            match request.mode {
                Mode::Analysis => machine().finish(&mut built.blocks),
                Mode::Execution { .. } => execution::drop_unknown_results(&mut built.blocks),
            }
            return Ok(built.blocks);
        }
    }
}

/// The function's instructions, followed by those of the code `pulled`
/// names and of every fragment split off it, such as a cold part, that its
/// branches reach, and where its jumps lead outside all of these but to no function's start.
fn decode_with_fragments<M: Machine>(
    image: &Image,
    machine: &M,
    addr: u64,
    bytes: &[u8],
    decode: Decoder<'_, M::Instruction>,
    pulled: &exits::ContinuedCode,
) -> (Vec<Decoded<M::Instruction>>, Option<String>, BTreeSet<u64>) {
    let (mut decoded, stop) = decode(bytes, addr);
    let own = addr..addr.saturating_add(bytes.len() as u64);
    // Several branches into one body each pull the rest of it.
    let mut known: FxHashSet<u64> = FxHashSet::default();
    if !pulled.is_empty() {
        known.extend(decoded.iter().map(|d| d.pc));
    }
    for (start, size) in pulled {
        if known.contains(start) {
            continue;
        }
        if let Some(bytes) = image.read_vaddr(*start, *size) {
            let code = decode(bytes, *start).0;
            decoded.extend(code.into_iter().filter(|d| known.insert(d.pc)));
        }
    }
    let mut included = FxHashSet::default();
    let mut outside = BTreeSet::new();
    let mut scanned = 0;
    while scanned < decoded.len() {
        let reached: Vec<(u64, u64)> = decoded[scanned..]
            .iter()
            .filter_map(|d| Some((d, machine.branch_target(&d.instruction, d.pc)?)))
            .filter(|(_, target)| !image.functions.contains_key(target))
            .filter_map(|(d, target)| {
                let fragment = image.fragment_at(target);
                if fragment.is_none() && !own.contains(&target) {
                    outside.extend(machine.jump_target(&d.instruction, d.pc));
                }
                fragment
            })
            .filter(|(start, _)| included.insert(*start))
            .collect();
        scanned = decoded.len();
        for (start, size) in reached {
            if let Some(bytes) = image.read_vaddr(start, size) {
                decoded.extend(decode(bytes, start).0);
            }
        }
    }
    if !outside.is_empty() && !pulled.is_empty() {
        known.extend(decoded.iter().map(|d| d.pc));
        outside.retain(|target| !known.contains(target));
    }
    (decoded, stop, outside)
}

/// Adds to `pulled` the code in the bodies of other functions that the jumps of the function at
/// `function`, which is `decoded`, lead to from `pending` on, one through another. A jump to
/// the start of a function depends on the stack and is left to the lift. Says whether any was
/// added.
fn follow_jumps<M: Machine>(
    image: &Image,
    machine: &M,
    function: u64,
    decoded: &[Decoded<M::Instruction>],
    mut pending: BTreeSet<u64>,
    decode: Decoder<'_, M::Instruction>,
    pulled: &mut exits::ContinuedCode,
) -> bool {
    let before = pulled.len();
    let mut known: FxHashSet<u64> = decoded.iter().map(|d| d.pc).collect();
    while let Some(target) = pending.pop_first() {
        if known.contains(&target) || image.functions.contains_key(&target) {
            continue;
        }
        let fragment = image.fragment_at(target);
        let code = fragment.or_else(|| exits::continued(image, function, target));
        let Some((start, size)) = code else {
            continue;
        };
        // From a later place in the same body on, the code is known.
        let mut later = pulled.range(start + 1..start.saturating_add(size));
        let unknown = later.next().map_or(size, |(next, _)| next - start);
        if fragment.is_none() {
            pulled.insert(start, size);
        }
        let bytes = image.read_vaddr(start, unknown).unwrap_or_default();
        for d in decode(bytes, start).0 {
            if known.insert(d.pc) {
                pending.extend(machine.jump_target(&d.instruction, d.pc));
            }
        }
    }
    pulled.len() > before
}

/// Lifts once to find the blocks that read unknown flags, the constants registers hold
/// and the rounding modes, then again with what is found until the flags the blocks
/// leave are those the blocks after them began with. Where the first lift shows more
/// code than `pulled` and the targets hold, it is lifted with that instead.
fn build_carrying<M: Machine>(
    request: Request<'_>,
    machine: impl Fn() -> M,
    start: u64,
    decoded: &[Decoded<M::Instruction>],
    stop: Option<String>,
    pulled: &exits::ContinuedCode,
) -> Result<Built, LiftError> {
    let image = request.program.image();
    let extra_targets = request.extra_targets;
    let mut carried = Carried::default();
    let mut first = true;
    loop {
        let built = build(request, machine(), start, decoded, stop.clone(), &carried)?;
        let more = built.pulled.keys().any(|start| !pulled.contains_key(start))
            || built
                .jumps
                .iter()
                .any(|target| !extra_targets.contains(target));
        if first && more {
            return Ok(built);
        }
        let blocks = &built.blocks;
        let mut next = carry::flags(image.isa, blocks, &built.exits, extra_targets, &carried);
        let mut news = false;
        if first {
            // Constants matter to a second lift only where a call through a
            // register is left that they may resolve.
            let rules = machine().rules();
            if rules.folds || calls::may_be_settled(image, blocks, &rules) {
                next.constants = constants::entries(image, blocks, extra_targets, &rules);
                news = if rules.folds {
                    !next.constants.is_empty()
                } else {
                    calls::settled_by(&next.constants, image, blocks, &rules)
                };
            }
            next.controls = rounding::controls(image.isa, blocks, extra_targets);
            news |= !next.controls.is_empty();
        } else {
            next.constants = std::mem::take(&mut carried.constants);
            next.controls = std::mem::take(&mut carried.controls);
        }
        if next.passes_as(&carried) && !news {
            return Ok(built);
        }
        carried = next;
        first = false;
    }
}

struct Built {
    blocks: Vec<Block>,
    exits: FxHashMap<u64, Exit>,
    /// The code outside the function that its branches go on in.
    pulled: exits::ContinuedCode,
    /// The targets of resolved jumps that begin no block.
    jumps: Vec<u64>,
}

fn build<M: Machine>(
    request: Request<'_>,
    mut machine: M,
    start: u64,
    decoded: &[Decoded<M::Instruction>],
    stop: Option<String>,
    carried: &Carried,
) -> Result<Built, LiftError> {
    let Request {
        program,
        summaries,
        extra_targets,
        mode,
    } = request;
    let image = program.image();
    let mut ends = FxHashMap::default();
    let mut passed: FxHashMap<u64, u64> = FxHashMap::default();
    if decoded.is_empty() {
        return Err(LiftError::NoInstructions);
    }
    let mut targets: FxHashSet<u64> = decoded
        .iter()
        .filter_map(|d| machine.branch_target(&d.instruction, d.pc))
        .collect();
    targets.extend(extra_targets);
    // Code pulled in from the middle of an instruction runs on into code listed before it.
    let following = decoded.iter().skip(1).map(|d| Some(d.pc)).chain([None]);
    targets.extend(
        decoded
            .iter()
            .zip(following)
            .filter(|(d, following)| Some(d.next) != *following)
            .map(|(d, _)| d.next),
    );

    let mut exits = FxHashMap::with_capacity_and_hasher(targets.len(), Default::default());
    let mut blocks = Vec::new();
    let mut block_start = start;
    let mut pending = Vec::new();
    let mut expected = start;
    let rules = machine.rules();
    machine.prepare(decoded, extra_targets, &|target| {
        !summaries(image.reached(target)).noreturn
    });
    let mut calls = calls::Calls::new(rules.clone(), start);
    begin(&mut machine, &mut calls, carried, start);
    for d in decoded {
        // A fragment follows the code before it in the list, not in memory:
        // code running off the end goes on at the next address.
        if d.pc != expected {
            pending.append(&mut machine.out().stmts);
            if block_start == expected && pending.is_empty() && branch_runs_on(&blocks) {
                block_start = unused_before(expected, decoded, &targets, &blocks);
                begin(&mut machine, &mut calls, carried, block_start);
            }
            if block_start != expected || !pending.is_empty() {
                pending.push(Stmt::branch(expected));
                let stmts = std::mem::take(&mut pending);
                blocks.push(end(
                    &mut machine,
                    (image.isa, mode),
                    block_start,
                    stmts,
                    carried,
                    &mut exits,
                ));
            }
            block_start = d.pc;
            begin(&mut machine, &mut calls, carried, block_start);
        }
        expected = d.next;
        if d.pc != block_start && targets.contains(&d.pc) {
            pending.append(&mut machine.out().stmts);
            // Instructions without statements, such as padding, leave no block unless they
            // set flags a later block may read or a jump table lands on them.
            if pending.is_empty()
                && !machine.out().flags.touched
                && !extra_targets.contains(&block_start)
            {
                passed.insert(block_start, d.pc);
            } else {
                let stmts = std::mem::take(&mut pending);
                blocks.push(end(
                    &mut machine,
                    (image.isa, mode),
                    block_start,
                    stmts,
                    carried,
                    &mut exits,
                ));
            }
            block_start = d.pc;
            begin(&mut machine, &mut calls, carried, block_start);
        }
        let from = machine.out().stmts.len();
        machine.out().flags.written = false;
        let origin = machine.origin(&d.instruction, d.pc);
        machine.out().control = carried.controls.get(&origin).copied().unwrap_or_default();
        if mode != Mode::Analysis {
            machine.out().stmts.push(execution::marker(d.pc));
        }
        let first = machine.out().stmts.len();
        let mut ended = machine.step(&d.instruction, d.pc);
        let out = machine.out();
        let flags = out.flags.written;
        let new = out.stmts.get_mut(first..).unwrap_or_default();
        if let Some(note) = unresolved(image, d.pc..d.next, new, flags) {
            machine.out().give_up(first, note);
            machine.take_extra_blocks();
            ended = false;
        }
        finish_instruction(&mut machine, &d.instruction, from);
        let facts = (mode != Mode::Analysis).then(|| execution::Facts::of(&machine, d));
        let out = machine.out();
        let new = from.min(out.stmts.len());
        // Flags of an earlier instruction were marked by it.
        let flags = out.flags.pending.as_mut().filter(|_| out.flags.written);
        origins::mark(image, d.pc, d.next, &mut out.stmts[new..], flags);
        let stmts = &mut out.stmts;
        ended |= calls.settle(program, summaries, stmts, from);
        // What runs has the flags as the function that was called left them.
        if mode != Mode::Analysis
            && matches!(image.isa, Isa::I386 | Isa::X86_64)
            && out.flags.pending.is_none()
            && (stmts.iter().skip(from).filter_map(Stmt::call))
                .any(|call| call.kind == CallKind::Invoke)
        {
            out.flags.pending = Some(carry::received(0, 0));
            out.flags.touched = true;
        }
        // Each statement names its instruction; a temporary's assignment
        // and the mark of an instruction's address do not.
        let from = from.min(stmts.len());
        if let Some(facts) = &facts {
            facts.note(&mut stmts[from..]);
        }
        for stmt in &mut stmts[from..] {
            if !matches!(&mut stmt.kind, StmtKind::Assign { dest, .. }
                if vlk_ir::ir::is_temp(dest.index) || dest.index == execution::ADDRESS)
            {
                stmt.at = Some(origin);
            }
        }
        if ended {
            pending.append(&mut machine.out().stmts);
            ends.insert(block_start, d.pc);
            let stmts = std::mem::take(&mut pending);
            blocks.push(end(
                &mut machine,
                (image.isa, mode),
                block_start,
                stmts,
                carried,
                &mut exits,
            ));
            for (mut extra, exit) in machine.take_extra_blocks() {
                if mode != Mode::Analysis {
                    extra.stmts.insert(0, execution::marker(d.pc));
                }
                calls.enter(extra.start, carried.constants.get(&extra.start));
                calls.settle(program, summaries, &mut extra.stmts, 0);
                if let Some(facts) = &facts {
                    facts.note(&mut extra.stmts);
                }
                blocks.push(finish_block(
                    exit,
                    image.isa,
                    extra.start,
                    extra.stmts,
                    carried,
                    &mut exits,
                ));
            }
            block_start = d.next;
            begin(&mut machine, &mut calls, carried, block_start);
        }
    }
    pending.append(&mut machine.out().stmts);
    if let Some(text) = stop {
        pending.push(Stmt::unsupported(text));
    } else if decoded.iter().any(|d| d.pc == expected) {
        if block_start == expected && pending.is_empty() && branch_runs_on(&blocks) {
            block_start = unused_before(expected, decoded, &targets, &blocks);
            begin(&mut machine, &mut calls, carried, block_start);
        }
        if block_start != expected || !pending.is_empty() {
            pending.push(Stmt::branch(expected));
        }
    }
    // A function that only passes over its bytes still runs through one block.
    if !pending.is_empty() || blocks.is_empty() {
        blocks.push(end(
            &mut machine,
            (image.isa, mode),
            block_start,
            pending,
            carried,
            &mut exits,
        ));
    }
    // Code that ends in a call, with nothing after it, never returns from it.
    if let Some(last) = blocks.last_mut()
        && matches!(
            last.stmts.last(),
            Some(Stmt {
                kind: StmtKind::Call(_),
                ..
            })
        )
    {
        last.stmts.push(Stmt::trap());
    }
    if !passed.is_empty() {
        for stmt in blocks.iter_mut().flat_map(|block| &mut block.stmts) {
            if let StmtKind::Br { target, .. }
            | StmtKind::Brif { target, .. }
            | StmtKind::BrifFlags { target, .. } = &mut stmt.kind
            {
                while let Some(next) = passed.get(target) {
                    *target = *next;
                }
            }
        }
    }
    let mut jumps = machine.resolve_jumps(program, &mut blocks, decoded);
    jumps.retain(|target| blocks.iter().all(|block| block.start != *target));
    let pulled = exits::resolve_exits(program, summaries, start, &mut blocks, &ends, expected);
    super::formats::split_shared_calls(image, &rules, summaries, extra_targets, &mut blocks);
    calls::keep_registers_over_thread_locals(image, &rules, extra_targets, &mut blocks);
    // Code that runs takes its arguments from the registers and the stack itself.
    if mode == Mode::Analysis {
        super::messages::mark(image, &rules, extra_targets, &mut blocks);
        calls::count_formats(
            program,
            summaries,
            super::convention_of(program, start),
            &rules,
            extra_targets,
            &mut blocks,
        );
        machine.place_arguments(summaries, start, &mut blocks);
        if image.isa == Isa::Arm32 {
            let convention = super::convention_of(program, start);
            super::choices::forget_unchosen(convention, image.float_abi, &mut blocks);
            super::arm32::complete_choices(&mut blocks);
        }
    }
    drop_unread_compare_operands(&mut blocks);
    Ok(Built {
        blocks,
        exits,
        pulled,
        jumps,
    })
}

#[cfg(test)]
mod tests;
