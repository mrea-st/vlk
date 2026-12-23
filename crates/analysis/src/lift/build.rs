use rustc_hash::{FxHashMap, FxHashSet};

use vlk_base::error::LiftError;
use vlk_base::target::Isa;
use vlk_ir::ir::{Block, Call, Stmt, StmtKind};
use vlk_loader::loader::Image;
use vlk_program::program::Program;

use super::carry::{self, Carried, Exit, drop_unread_compare_operands, finish_block};
use super::execution::{self, Mode};
use super::machine::{Decoded, Machine};
use super::{Summaries, calls, constants, exits, origins};

/// Fills in what an instruction's statements leave open: the registers an unsupported
/// instruction may write, and unknown flags where the lifter did not say.
fn finish_instruction<M: Machine>(machine: &mut M, instruction: &M::Instruction, from: usize) {
    let from = from.min(machine.out().stmts.len());
    let open = |stmt: &Stmt| matches!(&stmt.kind, StmtKind::Unsupported { writes: None, .. });
    if machine.out().stmts[from..].iter().any(open)
        && let Some(changed) = machine.written(instruction)
    {
        for stmt in &mut machine.out().stmts[from..] {
            if let StmtKind::Unsupported { writes, .. } = &mut stmt.kind
                && writes.is_none()
            {
                *writes = Some(changed.clone());
            }
        }
    }
    let unsupported = machine.out().stmts[from..]
        .iter()
        .any(|stmt| matches!(&stmt.kind, StmtKind::Unsupported { .. }));
    let sets = machine.sets_flags(instruction);
    let reads = machine.reads_flags(instruction);
    let state = &mut machine.out().flags;
    // Flags the instruction sets in a way not modelled are unknown.
    if sets && !state.written {
        state.pending = None;
    }
    state.touched |= sets || state.written || (unsupported && !reads);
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
    isa: Isa,
    start: u64,
    stmts: Vec<Stmt>,
    carried: &Carried,
    exits: &mut FxHashMap<u64, Exit>,
) -> Block {
    let state = &machine.out().flags;
    let exit = Exit {
        flags: state.pending.clone(),
        touched: state.touched,
        wanted: state.wanted.get(),
    };
    finish_block(exit, isa, start, stmts, carried, exits)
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
        let (decoded, stop) =
            decode_with_fragments(image, &machine(), addr, bytes, decode, &pulled);
        let known_targets = Request {
            extra_targets: &targets,
            ..request
        };
        let mut built = build_carrying(known_targets, &machine, addr, &decoded, stop)?;
        let known = (pulled.len(), targets.len());
        targets.extend(built.jumps);
        pulled.extend(built.pulled);
        if known == (pulled.len(), targets.len()) {
            match request.mode {
                Mode::Analysis => machine().finish(&mut built.blocks),
                Mode::Execution => execution::drop_unknown_results(&mut built.blocks),
            }
            return Ok(built.blocks);
        }
    }
}

/// The function's instructions, followed by those of the code `pulled`
/// names and of every fragment split off it, such as a cold part, that its
/// branches reach.
fn decode_with_fragments<M: Machine>(
    image: &Image,
    machine: &M,
    addr: u64,
    bytes: &[u8],
    decode: Decoder<'_, M::Instruction>,
    pulled: &exits::ContinuedCode,
) -> (Vec<Decoded<M::Instruction>>, Option<String>) {
    let (mut decoded, stop) = decode(bytes, addr);
    for (start, size) in pulled {
        if let Some(bytes) = image.read_vaddr(*start, *size) {
            decoded.extend(decode(bytes, *start).0);
        }
    }
    let mut included = FxHashSet::default();
    let mut scanned = 0;
    while scanned < decoded.len() {
        let reached: Vec<(u64, u64)> = decoded[scanned..]
            .iter()
            .filter_map(|d| machine.branch_target(&d.instruction, d.pc))
            .filter(|target| !image.functions.contains_key(target))
            .filter_map(|target| image.fragment_at(target))
            .filter(|(start, _)| included.insert(*start))
            .collect();
        scanned = decoded.len();
        for (start, size) in reached {
            if let Some(bytes) = image.read_vaddr(start, size) {
                decoded.extend(decode(bytes, start).0);
            }
        }
    }
    (decoded, stop)
}

/// Lifts once to find the blocks that read unknown flags and the constants registers
/// hold, then again with what is found until the flags the blocks leave are those the
/// blocks after them began with.
fn build_carrying<M: Machine>(
    request: Request<'_>,
    machine: impl Fn() -> M,
    start: u64,
    decoded: &[Decoded<M::Instruction>],
    stop: Option<String>,
) -> Result<Built, LiftError> {
    let image = request.program.image();
    let extra_targets = request.extra_targets;
    let mut carried = Carried::default();
    let mut first = true;
    loop {
        let built = build(request, machine(), start, decoded, stop.clone(), &carried)?;
        let blocks = &built.blocks;
        let mut next = carry::flags(image.isa, blocks, &built.exits, extra_targets, &carried);
        if first {
            // Constants matter to a second lift only where a call through a
            // register is left that they may resolve.
            let through = |stmt: &Stmt| {
                matches!(
                    &stmt.kind,
                    StmtKind::Call(Call {
                        target: None,
                        through: Some(_),
                        ..
                    })
                )
            };
            let rules = machine().rules();
            if rules.folds || blocks.iter().any(|block| block.stmts.iter().any(through)) {
                next.constants = constants::entries(image, blocks, extra_targets, &rules);
            }
        } else {
            next.constants = std::mem::take(&mut carried.constants);
        }
        if next.passes_as(&carried) && (!first || next.constants.is_empty()) {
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
    let mut exits = FxHashMap::default();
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

    let mut blocks = Vec::new();
    let mut block_start = start;
    let mut pending = Vec::new();
    let mut expected = start;
    let rules = machine.rules();
    machine.prepare(decoded, extra_targets, &|target| {
        !summaries(target).noreturn
    });
    let mut calls = calls::Calls::new(rules.clone(), start);
    begin(&mut machine, &mut calls, carried, start);
    for d in decoded {
        // A fragment follows the code before it in the list, not in memory:
        // code running off the end goes on at the next address.
        if d.pc != expected {
            pending.append(&mut machine.out().stmts);
            if block_start != expected || !pending.is_empty() {
                pending.push(Stmt::branch(expected));
                let stmts = std::mem::take(&mut pending);
                blocks.push(end(
                    &mut machine,
                    image.isa,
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
                    image.isa,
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
        if mode == Mode::Execution {
            machine.out().stmts.push(execution::marker(d.pc));
        }
        let mut ended = machine.step(&d.instruction, d.pc);
        let origin = machine.origin(&d.instruction, d.pc);
        finish_instruction(&mut machine, &d.instruction, from);
        let facts = (mode == Mode::Execution).then(|| execution::Facts::of(&machine, d));
        let out = machine.out();
        let new = from.min(out.stmts.len());
        // Flags of an earlier instruction were marked by it.
        let flags = out.flags.pending.as_mut().filter(|_| out.flags.written);
        origins::mark(image, d.pc, d.next, &mut out.stmts[new..], flags);
        let stmts = &mut out.stmts;
        ended |= calls.settle(program, summaries, stmts, from);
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
                stmt.set_origin(Some(origin));
            }
        }
        if ended {
            pending.append(&mut machine.out().stmts);
            ends.insert(block_start, d.pc);
            let stmts = std::mem::take(&mut pending);
            blocks.push(end(
                &mut machine,
                image.isa,
                block_start,
                stmts,
                carried,
                &mut exits,
            ));
            for (mut extra, exit) in machine.take_extra_blocks() {
                if mode == Mode::Execution {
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
    }
    if !pending.is_empty() {
        blocks.push(end(
            &mut machine,
            image.isa,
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
    let mut jumps = machine.resolve_jumps(program, &mut blocks, decoded);
    jumps.retain(|target| blocks.iter().all(|block| block.start != *target));
    let pulled = exits::resolve_exits(program, summaries, start, &mut blocks, &ends);
    super::formats::split_shared_calls(summaries, extra_targets, &mut blocks);
    calls::count_formats(
        program,
        summaries,
        super::convention_of(program, start),
        &rules,
        extra_targets,
        &mut blocks,
    );
    // Code that runs takes its arguments from the stack itself.
    if image.isa == Isa::I386 && mode == Mode::Analysis {
        // What a pointer's type says of a call is not known here.
        let named = |target: Option<u64>| {
            let target = target?;
            let convention = super::convention_of(program, target);
            let taken = summaries(target).arguments;
            Some(taken.map_or(0, |arguments| arguments.counted(convention)))
        };
        let own = super::convention_of(program, start);
        let size = image
            .functions
            .get(&start)
            .and_then(|function| function.size);
        let pads = image.landing_pads_of(start..start.saturating_add(size.unwrap_or(0)));
        crate::analysis::call_arguments::place_stacked(image.isa, own, &pads, named, &mut blocks);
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
