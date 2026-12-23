//! Whether callers read what a function returns: its own body cannot tell a `void`
//! function from one that returns the register's value.

use rustc_hash::{FxHashMap, FxHashSet};

use vlk_arch::arch::RETURN;
use vlk_base::target::Isa;
use vlk_ir::ir::{Block, Call, Expr, Stmt, StmtKind};
use vlk_loader::loader::Image;
use vlk_program::program::Program;

pub(crate) fn ignored_by_callers(program: &Program, addr: u64) -> bool {
    let Some(blocks) = body(program, addr) else {
        return false;
    };
    if returns_value(&blocks) || callers(program, addr).is_empty() {
        return false;
    }
    !reads(program, addr, &mut FxHashSet::default()).0
}

/// Go only: its functions return several values in registers. The furthest result
/// register a path after a call reads counts with every one before it.
pub(crate) fn further_results(program: &Program, addr: u64) -> usize {
    further(program, addr, PASSED_ON)
}

const PASSED_ON: u8 = 2;

/// The integer registers the results of a Go function fill, where the binary
/// states them: its debug information, or the method table of a type for
/// one of the type's methods.
pub(crate) fn stated_results(image: &Image, addr: u64) -> Option<usize> {
    if !image.go_code(addr) {
        return None;
    }
    vlk_loader::loader::dwarf::go_results::result_registers(image, addr).or_else(|| {
        image
            .go_types
            .get_or_init(|| vlk_loader::loader::go::types::read(image))
            .methods
            .get(&addr)
            .copied()
            .flatten()
    })
}

fn further(program: &Program, addr: u64, passes: u8) -> usize {
    let image = program.image();
    if let Some(results) = stated_results(image, addr) {
        return results.saturating_sub(1);
    }
    let facts = &program.facts().further_results;
    facts.get((addr, passes)).unwrap_or_else(|| {
        let (found, returned) = read_further_results(program, addr, passes);
        // With no caller returning them, following more of them finds the same.
        let settled = if returned {
            passes..=passes
        } else {
            0..=PASSED_ON
        };
        facts.extend(settled.map(|passes| ((addr, passes), found)));
        found
    })
}

/// The functions `ir` calls directly that return a float, with its type.
/// A function of the image with a known prototype is left to that.
pub(crate) fn callee_float_returns(
    program: &Program,
    ir: &vlk_ir::ir::FunctionIr,
) -> std::collections::BTreeMap<u64, vlk_types::types::CType> {
    let image = program.image();
    let mut found = std::collections::BTreeMap::new();
    for stmt in ir.blocks.iter().flat_map(|block| &block.stmts) {
        let Some(target) = crate::lift::called(image, stmt) else {
            continue;
        };
        let known = image.functions.contains_key(&target)
            || super::import_arguments::undeclared(image, target);
        if found.contains_key(&target) || !known || image.go_code(target) {
            continue;
        }
        let name = match super::summary::summary(program, target).float_return {
            4 => "float",
            8 => "double",
            super::x87_result::EXTENDED_BYTES => "long double",
            _ => continue,
        };
        found.insert(target, vlk_types::types::CType::Named(name.to_owned()));
    }
    found
}

pub fn callee_results(
    program: &Program,
    ir: &vlk_ir::ir::FunctionIr,
) -> std::collections::BTreeMap<u64, usize> {
    let image = program.image();
    let mut found = std::collections::BTreeMap::new();
    for stmt in ir.blocks.iter().flat_map(|block| &block.stmts) {
        if let StmtKind::Call(Call {
            target: Some(target),
            through: None,
            ..
        }) = &stmt.kind
            && !found.contains_key(target)
            && crate::lift::language_convention(image, *target).several_results()
        {
            let further = further_results(program, *target);
            if further > 0 {
                found.insert(*target, further + 1);
            }
        }
    }
    found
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

fn declared(image: &Image, addr: u64) -> bool {
    let Some(function) = image.functions.get(&addr) else {
        return true;
    };
    function.is_import_stub()
        || vlk_loader::loader::dwarf::function_types(image, addr)
            .is_some_and(|types| types.ret.is_some())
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
) -> Vec<u16> {
    let go = convention.go_registers();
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
                || (go && summary.arity.is_some_and(|arity| *position < arity))
        })
        .map(|(_, register)| register)
        .skip(1)
        .collect()
}

struct ResultReads<'a> {
    program: &'a Program,
    addr: u64,
    results: &'a [u16],
    passed_on: bool,
    passes: u8,
    furthest: usize,
    returned: bool,
}

impl ResultReads<'_> {
    fn follow(
        &mut self,
        caller: u64,
        blocks: &[Block],
        successors: &[Vec<usize>],
        first: usize,
        from: usize,
    ) {
        let all = (1u32 << self.results.len()) - 1;
        // Go keeps no value in a register over a call, so what a
        // path from this one reads before anything writes it is
        // what the callee left there.
        let mut reached: FxHashMap<usize, u32> = FxHashMap::default();
        let mut work = vec![(first, from, all)];
        while let Some((index, from, mut pending)) = work.pop() {
            for stmt in &blocks[index].stmts[from..] {
                // A write barrier reads none of them and writes
                // only where it leaves its buffer.
                let barrier = matches!(
                    &stmt.kind,
                    StmtKind::Call(Call { convention, .. }) if convention.go_write_barrier()
                );
                // Another call writes them all; a return passes on those the caller
                // returns. A callee takes from here the arguments it reads, which
                // for Go are those its arguments list. Elsewhere they are found
                // from its body, so another call to the function itself would
                // only repeat what is being decided.
                if let StmtKind::Call(Call {
                    target: Some(callee),
                    through: None,
                    convention,
                    ..
                }) = &stmt.kind
                    && (if convention.go_registers() {
                        vlk_loader::loader::go::argument_registers(self.program.image(), *callee)
                            .is_some()
                    } else {
                        *callee != self.addr
                    })
                    && let summary = super::summary::summary(self.program, *callee)
                    && let Some(taken) = summary.arity
                {
                    for (position, register) in self.results.iter().enumerate() {
                        if pending & (1 << position) != 0
                            && convention.arguments()[..taken.min(convention.arguments().len())]
                                .contains(register)
                            && summary
                                .inputs
                                .is_none_or(|inputs| inputs.contains(*register))
                        {
                            self.furthest = self.furthest.max(position + 1);
                        }
                    }
                }
                let passed = match &stmt.kind {
                    StmtKind::Call(_) if barrier => None,
                    StmtKind::Call(_) | StmtKind::Unsupported { .. } => Some(0),
                    StmtKind::Ret { .. } if !self.passed_on => Some(0),
                    StmtKind::Ret { .. } => {
                        self.returned = true;
                        match self.passes.checked_sub(1) {
                            Some(passes) => Some(further(self.program, caller, passes) + 1),
                            None => Some(0),
                        }
                    }
                    _ => None,
                };
                if let Some(passed) = passed {
                    for position in 0..self.results.len() {
                        if pending & (1 << position) != 0 && position + 1 < passed {
                            self.furthest = self.furthest.max(position + 1);
                        }
                    }
                    pending = 0;
                    break;
                }
                let mut read = FxHashSet::default();
                if !barrier {
                    for operand in stmt.operands() {
                        value_reads(operand, &mut read);
                    }
                }
                // Writing part of a register keeps bits nobody
                // reads; so does a bit scan, which leaves it as
                // it was only where the code makes no use of it.
                if let StmtKind::Assign { dest, value, .. } = &stmt.kind
                    && (partial_write_of(value, dest.index)
                        || super::signature::scan_source(value, dest.index).is_some())
                {
                    read.remove(&dest.index);
                }
                let written = vlk_ir::ir::visit::statement_writes(stmt);
                for (position, register) in self.results.iter().enumerate() {
                    if pending & (1 << position) == 0 {
                        continue;
                    }
                    if read.contains(register) {
                        self.furthest = self.furthest.max(position + 1);
                        pending &= !(1 << position);
                    } else if written.contains(register) {
                        pending &= !(1 << position);
                    }
                }
                if pending == 0 {
                    break;
                }
            }
            pending &= !((1u32 << self.furthest) - 1);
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
}

fn read_further_results(program: &Program, addr: u64, passes: u8) -> (usize, bool) {
    let image = program.image();
    let convention = crate::lift::language_convention(image, addr);
    if !convention.several_results() {
        return (0, false);
    }
    let go = convention.go_registers();
    if assembly(image, addr) {
        return (0, false);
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
        return (0, false);
    }
    let summary = summary.unwrap_or_default();
    let results = further_result_registers(convention, &summary);
    // No more than it sets itself or takes as arguments, which it may
    // return as it got them: what else it returns with as it was on entry
    // is no result of its own.
    let Some(own) = body(program, addr) else {
        return (0, false);
    };
    // Elsewhere a function may leave the second register unset where its
    // value has no second word, as an absent slice has none.
    let (first, taken) = if go {
        (convention.results()[0], summary.arity.unwrap_or(0))
    } else {
        (
            RETURN,
            usize::from(convention.arguments().contains(&RETURN)),
        )
    };
    let registers: Vec<u16> = std::iter::once(first)
        .chain(results.iter().copied())
        .collect();
    let mut active = FxHashSet::from_iter([addr]);
    let set = returned::set_on_every_path(
        &own,
        &registers,
        taken,
        &mut |call| returned::callee_results(program, call, &mut active).0,
        &mut |call| returned::never_returns(program, call),
    )
    .saturating_sub(1);
    // A caller that returns without reading it tells less: there the
    // function has to set the register itself, on every path.
    let passed_on = go || set >= results.len();
    let results = if go {
        &results[..set.min(results.len())]
    } else {
        &results[..]
    };
    if results.is_empty() {
        return (0, false);
    }
    let mut search = ResultReads {
        program,
        addr,
        results,
        passed_on,
        passes,
        furthest: 0,
        returned: false,
    };
    for &caller in callers(program, addr).iter() {
        let Some(blocks) = body(program, caller) else {
            continue;
        };
        let successors = vlk_ir::ir::cfg::Cfg::normal(&blocks).successors;
        for (first, block) in blocks.iter().enumerate() {
            for (at, stmt) in block.stmts.iter().enumerate() {
                if matches!(&stmt.kind, StmtKind::Call(Call { target: Some(target), convention, .. })
                    if *target == addr && convention.several_results())
                {
                    search.follow(caller, &blocks, &successors, first, at + 1);
                }
            }
        }
    }
    let (furthest, returned) = (search.furthest, search.returned);
    // Looked up last: few functions get this far.
    if furthest > 0
        && !go
        && (ruled_out(&super::summary::summary(program, addr)) || declared(image, addr))
    {
        return (0, returned);
    }
    (furthest, returned)
}

/// The registers whose values `expr` depends on: a register compared with
/// or subtracted from itself, as `sbb` of a register and itself does to
/// spread the carry, is none.
fn value_reads(expr: &Expr, into: &mut FxHashSet<u16>) {
    match expr {
        Expr::Reg { index, .. } => {
            into.insert(*index);
        }
        Expr::Select {
            lhs,
            rhs,
            then,
            els,
            ..
        } if lhs == rhs => {
            value_reads(then, into);
            value_reads(els, into);
        }
        Expr::Bin {
            op: vlk_ir::ir::BinOp::Sub | vlk_ir::ir::BinOp::Xor,
            lhs,
            rhs,
        } if lhs == rhs => {}
        _ => {
            for child in vlk_ir::ir::visit::children(expr) {
                value_reads(child, into);
            }
        }
    }
}

fn partial_write_of(value: &Expr, register: u16) -> bool {
    let Expr::Bin {
        op: vlk_ir::ir::BinOp::Or,
        lhs,
        rhs,
    } = value
    else {
        return false;
    };
    let kept = matches!(lhs.as_ref(), Expr::Bin {
        op: vlk_ir::ir::BinOp::And,
        lhs: inner,
        rhs: mask,
    } if matches!(inner.as_ref(), Expr::Reg { index, .. } if *index == register)
        && matches!(mask.as_ref(), Expr::Const(_)));
    let mut rest = FxHashSet::default();
    vlk_ir::ir::visit::collect_reads(rhs, &mut rest);
    kept && !rest.contains(&register)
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
        taken.min(1),
        &mut |call| returned::callee_results(program, call, &mut active).0,
        &mut |call| returned::never_returns(program, call),
    ) == 0
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Fate {
    Unused,
    Returned,
    Read,
}

/// The body without its callees' summaries, which would take lifting
/// everything they reach: a call then names no arguments.
#[expect(
    clippy::rc_buffer,
    reason = "Shared blocks retain Vec ownership so an unshared lift can be taken without cloning its blocks."
)]
pub(super) fn body(program: &Program, addr: u64) -> Option<std::sync::Arc<Vec<Block>>> {
    let image = program.image();
    let Some(value) = image.functions.get(&addr) else {
        return None;
    };
    if value.is_import_stub() {
        return None;
    }
    super::summary::body(program, addr, &|_| vlk_program::program::Summary::default())
}

/// Whether some caller of `addr` reads its result, and whether the answer
/// leaned on a function still being decided, which `active` holds; such an
/// answer is not kept.
fn reads(program: &Program, addr: u64, active: &mut FxHashSet<u64>) -> (bool, bool) {
    // A cycle of calls passing the result on reads it only if something
    // outside the cycle does.
    program
        .facts()
        .result_reads
        .decide(addr, active, false, |active| {
            let mut provisional = false;
            let mut read = false;
            for &caller in callers(program, addr).iter() {
                let Some(blocks) = body(program, caller) else {
                    read = true;
                    break;
                };
                let successors = vlk_ir::ir::cfg::Cfg::normal(&blocks).successors;
                let mut returned = false;
                for (index, block) in blocks.iter().enumerate() {
                    for (position, stmt) in block.stmts.iter().enumerate() {
                        if let StmtKind::Call(Call {
                            target: Some(target),
                            ..
                        }) = &stmt.kind
                            && *target == addr
                        {
                            match fate(
                                &blocks,
                                &successors,
                                index,
                                position + 1,
                                &mut FxHashMap::default(),
                            ) {
                                Fate::Read => read = true,
                                Fate::Returned => returned = true,
                                Fate::Unused => {}
                            }
                        }
                    }
                }
                if read {
                    break;
                }
                // A result passed on to the caller's return is read when the caller
                // returns a value: an explicit assignment, one its own callers read,
                // or, without callers, any value its body leaves in the register.
                // A caller declared to return a float or nothing returns no value in
                // the register.
                let declared_other =
                    vlk_loader::loader::dwarf::function_types(program.image(), caller)
                        .and_then(|types| types.ret)
                        .is_some_and(|ret| {
                            ret == vlk_types::types::CType::Void || ret.precision().is_some()
                        });
                if returned && !declared_other {
                    let returns_value = if returns_value(&blocks) {
                        true
                    } else if callers(program, caller).is_empty() {
                        writes_result(&blocks)
                    } else {
                        let (value, leaned) = reads(program, caller, active);
                        provisional |= leaned;
                        value
                    };
                    if returns_value {
                        read = true;
                        break;
                    }
                }
            }
            (read, provisional && !read)
        })
}

/// The functions that call or jump to the one at `addr`, in order.
pub fn callers(program: &Program, addr: u64) -> std::sync::Arc<[u64]> {
    program.facts().callers.get_or(addr, || {
        let image = program.image();
        let index = program.facts().branches_to.get_or_init(|| branches(image));
        let callers: std::collections::BTreeSet<u64> = index
            .get(&addr)
            .into_iter()
            .flatten()
            .filter_map(|site| {
                let (start, function) = image.functions.range(..=*site).next_back()?;
                let size = function.size.unwrap_or(super::UNKNOWN_SIZE);
                (*site < start.saturating_add(size)).then_some(*start)
            })
            .filter(|caller| *caller != addr)
            .collect();
        callers.into_iter().collect()
    })
}

fn branches(image: &Image) -> FxHashMap<u64, Vec<u64>> {
    let mut out: FxHashMap<u64, Vec<u64>> = FxHashMap::default();
    for section in image.sections.iter().filter(|section| section.executable) {
        let Some(bytes) = image.read_vaddr(section.vaddr, section.size) else {
            continue;
        };
        match image.isa {
            Isa::I386 | Isa::X86_64 => {
                for at in 0..bytes.len().saturating_sub(4) {
                    // A call or jump through a slot the linker fills
                    // with the address of a function.
                    if image.isa == Isa::X86_64
                        && bytes[at] == 0xff
                        && matches!(bytes[at + 1], 0x15 | 0x25)
                        && let Some(displacement) = bytes.get(at + 2..at + 6)
                    {
                        let displacement =
                            i32::from_le_bytes(displacement.try_into().expect("four bytes"));
                        let site = section.vaddr + at as u64;
                        let slot = site
                            .wrapping_add(6)
                            .wrapping_add(displacement as i64 as u64);
                        if let Some(vlk_loader::loader::Pointer::Address(target)) =
                            image.read_pointer(slot)
                            && image.functions.contains_key(&target)
                        {
                            out.entry(target).or_default().push(site);
                        } else if image.imports.contains_key(&slot) {
                            out.entry(slot).or_default().push(site);
                        }
                        continue;
                    }
                    // A conditional jump to a function, as its last call.
                    if bytes[at] == 0x0f
                        && bytes[at + 1] & 0xf0 == 0x80
                        && let Some(displacement) = bytes.get(at + 2..at + 6)
                    {
                        let displacement =
                            i32::from_le_bytes(displacement.try_into().expect("four bytes"));
                        let site = section.vaddr + at as u64;
                        let target = site
                            .wrapping_add(6)
                            .wrapping_add(displacement as i64 as u64);
                        if image.functions.contains_key(&target) {
                            out.entry(target).or_default().push(site);
                        }
                        continue;
                    }
                    if !matches!(bytes[at], 0xe8 | 0xe9) {
                        continue;
                    }
                    let displacement =
                        i32::from_le_bytes(bytes[at + 1..at + 5].try_into().expect("four bytes"));
                    let site = section.vaddr + at as u64;
                    let target = site
                        .wrapping_add(5)
                        .wrapping_add(displacement as i64 as u64);
                    out.entry(target).or_default().push(site);
                }
            }
            Isa::AArch64 => {
                for (word, chunk) in bytes.as_chunks::<4>().0.iter().enumerate() {
                    let instruction = u32::from_le_bytes(*chunk);
                    // B and BL.
                    if instruction & 0x7c00_0000 != 0x1400_0000 {
                        continue;
                    }
                    let offset = ((instruction << 6) as i32 >> 4) as i64;
                    let site = section.vaddr + word as u64 * 4;
                    out.entry(site.wrapping_add(offset as u64))
                        .or_default()
                        .push(site);
                }
            }
            Isa::RiscV32 | Isa::RiscV64 => {
                for (site, target) in crate::lift::riscv64::direct_transfers(
                    bytes,
                    section.vaddr,
                    crate::lift::riscv64::decode::Xlen::of(image.isa),
                ) {
                    out.entry(target).or_default().push(site);
                }
            }
            Isa::Mips32 | Isa::Mips64 => {
                for (site, target) in crate::lift::mips32::direct_transfers(
                    bytes,
                    section.vaddr,
                    crate::lift::mips32::decode::Variant::of(image),
                )
                .into_iter()
                .filter(|(site, _)| !image.outside_calls.contains_key(site))
                {
                    out.entry(target).or_default().push(site);
                }
                for (word, chunk) in bytes.as_chunks::<4>().0.iter().enumerate() {
                    // lw or ld of t9 from the table of addresses, before a
                    // call through it.
                    let instruction = image.value(chunk) as u32;
                    if let Some(table) = image.global_pointer
                        && matches!(instruction >> 16, 0x8f99 | 0xdf99)
                        && let slot = table.wrapping_add_signed(i64::from(instruction as i16))
                        && let Some(vlk_loader::loader::Pointer::Address(target)) =
                            image.read_pointer(slot)
                        && image.functions.contains_key(&target)
                    {
                        let site = section.vaddr + word as u64 * 4;
                        out.entry(target).or_default().push(site);
                    }
                }
            }
            Isa::PowerPc | Isa::PowerPc64 => {
                for (site, target) in crate::lift::powerpc::direct_transfers(
                    bytes,
                    section.vaddr,
                    crate::lift::powerpc::Variant::of(image),
                ) {
                    out.entry(target).or_default().push(site);
                }
            }
            Isa::Arm32 => {
                for (site, target) in
                    crate::lift::arm32_direct_transfers(image, bytes, section.vaddr)
                {
                    out.entry(target).or_default().push(site);
                }
            }
            Isa::Wasm32 | Isa::Unsupported => {}
        }
    }
    if image.isa.mips() {
        for (site, target) in crate::lift::mips32::function_loads(image) {
            out.entry(target).or_default().push(site);
        }
    }
    for (site, target) in &image.relocations {
        out.entry(*target).or_default().push(*site);
    }
    for (stub, target) in &image.local_stubs {
        if let Some(sites) = out.remove(stub) {
            out.entry(*target).or_default().extend(sites);
        }
    }
    out
}

fn writes_result(blocks: &[Block]) -> bool {
    blocks.iter().flat_map(|block| &block.stmts).any(|stmt| {
        matches!(&stmt.kind, StmtKind::Assign { dest, .. } if dest.index == RETURN)
            || matches!(&stmt.kind, StmtKind::Call(_))
    })
}

/// Whether a path returns a constant or assigns a value used only by its
/// return. Known callers may discard a result even though others can use it.
fn returns_value(blocks: &[Block]) -> bool {
    let predecessors = vlk_ir::ir::cfg::Cfg::normal(blocks).predecessors;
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
    let mut seen = FxHashSet::default();
    while let Some((index, mut used)) = pending.pop() {
        if !seen.insert((index, used)) {
            continue;
        }
        let mut defined = false;
        for stmt in blocks[index].stmts.iter().rev() {
            if matches!(&stmt.kind, StmtKind::Ret { .. }) {
                continue;
            }
            let (written, read) = vlk_ir::ir::visit::statement_registers(stmt);
            if written.contains(&RETURN) {
                if matches!(&stmt.kind, StmtKind::Assign { value, .. }
                    if !used || matches!(value, Expr::Const(_)))
                {
                    return true;
                }
                defined = true;
                break;
            }
            used |= read.contains(&RETURN);
        }
        if !defined {
            for previous in &predecessors[index] {
                pending.push((*previous, used));
            }
        }
    }
    false
}

fn fate(
    blocks: &[Block],
    successors: &[Vec<usize>],
    index: usize,
    position: usize,
    memo: &mut FxHashMap<usize, Fate>,
) -> Fate {
    for stmt in &blocks[index].stmts[position..] {
        if let Some(fate) = event(stmt) {
            return fate;
        }
    }
    let mut worst = Fate::Unused;
    for &next in &successors[index] {
        let fate = match memo.get(&next) {
            Some(fate) => *fate,
            None => {
                // A loop back to a block under way adds nothing new.
                memo.insert(next, Fate::Unused);
                let fate = fate(blocks, successors, next, 0, memo);
                memo.insert(next, fate);
                fate
            }
        };
        worst = worst.max(fate);
    }
    // A block that ends without a successor runs into unknown code.
    if successors[index].is_empty()
        && !matches!(
            blocks[index].stmts.last(),
            Some(
                Stmt {
                    kind: StmtKind::Trap,
                    ..
                } | Stmt {
                    kind: StmtKind::ExceptionReturn,
                    ..
                } | Stmt {
                    kind: StmtKind::Ret { .. },
                    ..
                }
            )
        )
    {
        return Fate::Read;
    }
    worst
}

fn first_argument(stmt: &Stmt) -> u16 {
    match &stmt.kind {
        StmtKind::Call(Call { convention, .. }) => {
            convention.arguments().first().copied().unwrap_or(u16::MAX)
        }
        _ => u16::MAX,
    }
}

fn event(stmt: &Stmt) -> Option<Fate> {
    let reads = |expr: &Expr| {
        let mut read = rustc_hash::FxHashSet::default();
        vlk_ir::ir::visit::collect_reads(expr, &mut read);
        read.contains(&RETURN)
    };
    match stmt {
        Stmt {
            kind: StmtKind::Assign { dest, value, .. },
            ..
        } if dest.index == RETURN => {
            // A write of the low bits keeps the rest without reading it.
            if let Expr::Bin { lhs, rhs, .. } = value
                && let Expr::Bin { lhs: kept, .. } = lhs.as_ref()
                && matches!(kept.as_ref(), Expr::Reg { index, .. } if *index == RETURN)
            {
                return reads(rhs).then_some(Fate::Read);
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
            kind: StmtKind::Trap,
            ..
        }
        | Stmt {
            kind: StmtKind::ExceptionReturn,
            ..
        } => Some(Fate::Unused),
        Stmt {
            kind: StmtKind::Unsupported { .. },
            ..
        } => Some(Fate::Read),
        // A call whose arguments are unknown may take the result as one,
        // where the return register is also the first argument.
        Stmt {
            kind: StmtKind::Call(Call { args: None, .. }),
            ..
        } if RETURN == first_argument(stmt) => Some(Fate::Read),
        Stmt {
            kind: StmtKind::Call(_),
            ..
        } => {
            let (written, read) = vlk_ir::ir::visit::statement_registers(stmt);
            if read.contains(&RETURN) {
                Some(Fate::Read)
            } else if written.contains(&RETURN) {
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

pub(crate) mod left;
mod returned;

#[cfg(test)]
mod tests;
