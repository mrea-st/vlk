use std::ops::Range;

use rustc_hash::{FxHashMap, FxHashSet};
use vlk_arch::arch::RegisterIndex;
use vlk_base::target::Isa;
use vlk_ir::ir::cfg::{Cfg, Forward, Place};
use vlk_ir::ir::{Block, Call, Expr, Operation, Select, Stmt, StmtKind, StringsCompared};
use vlk_prototypes::prototypes::preferred;
use vlk_types::types::{Access, CType, Convention, Param, Precision, Registers};

use super::call_arguments::Taken;
use crate::registers::RegisterMap;
use crate::types::pointer_return::CalleePrototypeLookup;
use crate::types::variables::unwrapped;

mod paths;
mod stack;
mod strings;

use stack::{StackFrame, stack_arguments};

#[derive(Debug, Clone, PartialEq)]
pub struct Signature {
    pub params: Vec<Param>,
    /// The argument registers the body reads that are none of them, since calls of the
    /// function show that they hold nothing.
    pub unset: Vec<RegisterIndex>,
    pub inputs: Option<vlk_types::types::Registers>,
    /// Argument registers actually read, excluding unchanged implicit results.
    pub(super) arguments: vlk_types::types::Registers,
    /// Those of them that only a return reads: the function may return an argument as it
    /// got it, or nothing.
    pub(super) only_returned: vlk_types::types::Registers,
    /// Nothing tells whether it takes a first argument, which the parameters leave out.
    pub(super) first_unsettled: bool,
    /// Those that only calls read, with the block and the statement of each.
    pub(super) only_passed: Vec<(RegisterIndex, Vec<(usize, usize)>)>,
    pub ret: CType,
    pub accesses: Vec<Access>,
    /// Argument registers a signed comparison reads: the parameter is signed.
    pub signed: FxHashSet<RegisterIndex>,
    /// The 8-byte arguments past the registers, by offset from the stack
    /// pointer on entry.
    pub stack: Vec<i64>,
    pub stack_widths: Vec<u8>,
    pub stack_pointees: Vec<Option<u8>>,
    /// The results past the stack arguments that a function of Go's
    /// assembly ABI writes in its caller's frame: offset from the stack
    /// pointer on entry, and width.
    pub stack_results: Vec<(i64, u8)>,
    /// The bytes those and the stack arguments take, where every access to them is known.
    pub stack_bytes: Option<u32>,
    pub indirect_result: bool,
    /// The stack arguments come while argument registers are left free:
    /// they are one structure passed by value.
    pub aggregate: bool,
    /// The stack arguments that start an x87 extended value.
    pub stack_extended: Vec<i64>,
    /// The first two stack words are one argument of 16 bytes.
    pub stack_pair: bool,
    /// The body reads arguments further up the stack than `stack` could list.
    pub stack_unknown: bool,
    /// The first stack argument whose address the body keeps or hands on.
    pub stack_reached: Option<usize>,
}

/// The new bits of `r = (r & keep) | value`, a write of part of a register
/// that keeps the rest: the kept bits are no input.
fn partial_write_source(value: &Expr, dest: RegisterIndex) -> &Expr {
    vlk_ir::ir::visit::partial_write(value, dest).map_or(value, |(_, written)| written)
}

/// What a scan for the lowest or highest set bit of `x` computes, when
/// `value` is `x == 0 ? register : f(scan(x))`: the scan leaves the
/// register as it was only where the code makes no use of it.
pub(super) fn scan_source(value: &Expr, register: RegisterIndex) -> Option<&Expr> {
    fn scans(expr: &Expr, of: &Expr) -> bool {
        match expr {
            Expr::Apply {
                op:
                    vlk_ir::ir::Operation::CountTrailingZeros(_)
                    | vlk_ir::ir::Operation::CountLeadingZeros(_),
                args,
            } => args.first() == Some(of),
            Expr::Bin { lhs, rhs, .. } => {
                (scans(lhs, of) && matches!(rhs.as_ref(), Expr::Const(..)))
                    || (scans(rhs, of) && matches!(lhs.as_ref(), Expr::Const(..)))
            }
            _ => false,
        }
    }
    let Some(Select {
        cond: vlk_ir::ir::Cond::Eq,
        lhs,
        rhs,
        then,
        els,
        ..
    }) = value.as_select()
    else {
        return None;
    };
    (matches!(rhs, Expr::Const(0, _))
        && matches!(then, Expr::Reg { index, .. } if *index == register)
        && scans(els, lhs))
    .then_some(els)
}

/// What an assignment of `value` to `dest` reads. A write of part of a register, and
/// a scan that finds no bit, leave it as it was without reading it.
pub(super) fn assigned_source(value: &Expr, dest: RegisterIndex) -> &Expr {
    scan_source(value, dest).unwrap_or_else(|| partial_write_source(value, dest))
}

fn signed_cond(cond: vlk_ir::ir::Cond) -> bool {
    matches!(
        cond,
        vlk_ir::ir::Cond::Lt | vlk_ir::ir::Cond::Gt | vlk_ir::ir::Cond::Le | vlk_ir::ir::Cond::Ge
    )
}

fn note_signed_cond(
    cond: vlk_ir::ir::Cond,
    operands: &[&Expr],
    signed: &mut FxHashSet<RegisterIndex>,
) {
    if !signed_cond(cond) {
        return;
    }
    for expr in operands {
        vlk_ir::ir::visit::collect_reads(expr, signed);
    }
}

fn signed_in_expr(expr: &Expr, signed: &mut FxHashSet<RegisterIndex>) {
    match expr {
        Expr::Bin { op, lhs, rhs, .. } => {
            match op {
                vlk_ir::ir::BinOp::DivS | vlk_ir::ir::BinOp::ModS => {
                    vlk_ir::ir::visit::collect_reads(lhs, signed);
                    vlk_ir::ir::visit::collect_reads(rhs, signed);
                }
                vlk_ir::ir::BinOp::Sar => vlk_ir::ir::visit::collect_reads(lhs, signed),
                _ => {}
            }
            signed_in_expr(lhs, signed);
            signed_in_expr(rhs, signed);
        }
        Expr::Load { addr, .. } => signed_in_expr(addr, signed),
        Expr::SignExtend { value, .. } => signed_in_expr(value, signed),
        Expr::Select(select) => {
            let Select {
                cond,
                lhs,
                rhs,
                then,
                els,
                ..
            } = &**select;
            note_signed_cond(*cond, &[lhs, rhs], signed);
            signed_in_expr(lhs, signed);
            signed_in_expr(rhs, signed);
            signed_in_expr(then, signed);
            signed_in_expr(els, signed);
        }
        Expr::Apply { op, args } => {
            // Converting a signed integer to a float reads it as signed.
            if let vlk_ir::ir::Operation::IntToFloat {
                signed: true, bits, ..
            } = op
            {
                for arg in args {
                    // One extended with zeros first is read without a sign.
                    if vlk_ir::ir::semantics::width(arg) >= u32::from(*bits) {
                        vlk_ir::ir::visit::collect_reads(arg, signed);
                    }
                }
            }
            for arg in args {
                signed_in_expr(arg, signed);
            }
        }
        Expr::Reg { .. } | Expr::Const(..) => {}
    }
}

/// What a statement does to the registers that are needed after it.
struct Effects {
    /// Where [`Flow::registers`] holds those it writes and those it reads.
    writes: Range<usize>,
    reads: Range<usize>,
    returns: bool,
    /// Whether it only sets a register, which may be needed for nothing.
    sets: bool,
    /// Whether nothing reads what it stores.
    overwritten: bool,
}

/// The effects of the statements of each block on the registers some statement reads or
/// the convention returns results in, each a number.
struct Flow {
    effects: Vec<Vec<Effects>>,
    registers: Vec<usize>,
    results: Vec<usize>,
    /// How many words a set of the registers takes, a bit for each.
    words: usize,
}

impl Flow {
    fn of(blocks: &[Block], isa: Isa, convention: Convention) -> Self {
        let mut numbers = RegisterMap::default();
        let mut count = 0usize;
        let mut number = |register: RegisterIndex| {
            *numbers.or_insert_with(register, || {
                count += 1;
                count - 1
            })
        };
        let results = convention.results().iter().copied().map(&mut number);
        let results = results.collect();
        for stmt in blocks.iter().flat_map(|block| &block.stmts) {
            vlk_ir::ir::visit::for_each_read(stmt, |register| {
                number(register);
            });
        }
        let vector = |register| vlk_arch::arch::vector_half(isa, register).is_some();
        let mut registers = Vec::new();
        let mut effects_of = |stmts: &[Stmt], position: usize| {
            let stmt = &stmts[position];
            let start = registers.len();
            let assigns = matches!(&stmt.kind, StmtKind::Assign { .. });
            let mut vectors = false;
            vlk_ir::ir::visit::for_each_write(stmt, |register| {
                vectors |= assigns && vector(register);
                registers.extend(numbers.get(register));
            });
            let written = registers.len();
            vlk_ir::ir::visit::for_each_read(stmt, |register| {
                vectors |= assigns && vector(register);
                registers.extend(numbers.get(register));
            });
            Effects {
                writes: start..written,
                reads: written..registers.len(),
                returns: matches!(&stmt.kind, StmtKind::Ret { .. }),
                sets: matches!(&stmt.kind, StmtKind::Assign { value, .. }
                if !vectors
                    && !vlk_ir::ir::frame::reads_outside_frame(
                        value,
                        vlk_arch::arch::stack_pointer(isa),
                    )),
                overwritten: overwritten(stmts, position),
            }
        };
        let effects = blocks
            .iter()
            .map(|block| {
                (0..block.stmts.len())
                    .map(|position| effects_of(&block.stmts, position))
                    .collect()
            })
            .collect();
        Self {
            effects,
            registers,
            results,
            words: count.div_ceil(64),
        }
    }

    /// Goes from after a statement to before it, and tells whether it is needed.
    /// `unwound` are the sets its landing pads need.
    fn step<'a>(
        &self,
        effects: &Effects,
        unwound: impl Iterator<Item = &'a Vec<u64>>,
        live: &mut [u64],
    ) -> bool {
        let place = |register: usize| (register / 64, 1u64 << (register % 64));
        // The raw return may name only the first integer result.
        if effects.returns {
            for (word, bit) in self.results.iter().copied().map(place) {
                live[word] |= bit;
            }
        }
        let written = || self.registers[effects.writes.clone()].iter().copied();
        let unread = effects.sets
            && !written()
                .map(place)
                .any(|(word, bit)| live[word] & bit != 0);
        if unread || effects.overwritten {
            return false;
        }
        for entry in unwound {
            join(live, entry);
        }
        for (word, bit) in written().map(place) {
            live[word] &= !bit;
        }
        let read = self.registers[effects.reads.clone()].iter().copied();
        for (word, bit) in read.map(place) {
            live[word] |= bit;
        }
        true
    }
}

fn join(held: &mut [u64], other: &[u64]) {
    for (held, other) in held.iter_mut().zip(other) {
        *held |= other;
    }
}

/// Assignments whose values can reach an observable use, none where every one is taken
/// to. Unresolved control flow, exception entries and vector values stay conservative:
/// undeclared aggregate results can use further vector registers.
fn needed_assignments(
    blocks: &[Block],
    cfg: &Cfg,
    isa: Isa,
    convention: Convention,
) -> Option<Vec<Vec<bool>>> {
    if !matches!(
        convention,
        Convention::SysV
            | Convention::Win64
            | Convention::Aapcs64
            | Convention::AppleArm64
            | Convention::WindowsArm64
            | Convention::Lp64
            | Convention::Ilp32
            | Convention::N64
    ) {
        return None;
    }
    let flow = Flow::of(blocks, isa, convention);
    // Goes from the end of a block to its start, and shows whether each statement is needed.
    let walk = |entries: &[Vec<u64>], index: usize, live: &mut [u64], see: &mut dyn FnMut(bool)| {
        for next in cfg.branches(index) {
            join(live, &entries[*next]);
        }
        for (position, effects) in flow.effects[index].iter().enumerate().rev() {
            let unwound = cfg.unwinds[index]
                .iter()
                .filter(|unwind| unwind.position == position)
                .map(|unwind| &entries[unwind.pad]);
            see(flow.step(effects, unwound, live));
        }
    };
    let none = vec![0; flow.words];
    let entries = vlk_ir::ir::cfg::backward(cfg, &none, |index, known, live| {
        walk(known, index, live, &mut |_| {});
    });
    let needed = (0..blocks.len()).map(|index| {
        let mut needed = Vec::with_capacity(blocks[index].stmts.len());
        walk(&entries, index, &mut none.clone(), &mut |each| {
            needed.push(each)
        });
        needed.reverse();
        needed
    });
    Some(needed.collect())
}

/// Whether the store at `position` is stored over again before anything
/// can read it: the block stores as much to the same address next, with
/// no load, call or change to the address between.
fn overwritten(stmts: &[Stmt], position: usize) -> bool {
    use vlk_ir::ir::visit::reads_memory;
    let Some(Stmt {
        kind: StmtKind::Store { addr, width, .. },
        ..
    }) = stmts.get(position)
    else {
        return false;
    };
    let mut address = FxHashSet::default();
    vlk_ir::ir::visit::collect_reads(addr, &mut address);
    for stmt in &stmts[position + 1..] {
        match &stmt.kind {
            StmtKind::Store {
                addr: next,
                width: next_width,
                value,
                ..
            } => {
                if reads_memory(next) || reads_memory(value) {
                    return false;
                }
                if next == addr && next_width >= width {
                    return true;
                }
            }
            StmtKind::Assign { dest, value, .. } => {
                if reads_memory(value) || address.contains(&dest.index) {
                    return false;
                }
            }
            _ => return false,
        }
    }
    false
}

#[cfg(test)]
fn recover(blocks: &[Block], isa: Isa, convention: Convention, go: bool) -> Signature {
    recover_with(blocks, &[], isa, convention, go, &|_| None)
}

/// The registers outside the convention whose value on entry the code uses: of a vector
/// register its low half, as a write of that half reads the other only to keep it.
fn outside_inputs(
    blocks: &[Block],
    landing_pads: &[(u64, Vec<(u64, u64)>)],
    isa: Isa,
    convention: Convention,
) -> Vec<RegisterIndex> {
    let mut ir = vlk_ir::ir::FunctionIr::new(isa, convention, blocks.to_vec());
    ir.code.landing_pads = landing_pads.to_vec();
    crate::passes::frame_slots::settle(&mut ir);
    let demands = crate::ssa::entry_demands(&ir, &[]).unwrap_or_default();
    let used = |register: &RegisterIndex| {
        let bits = demands.get(register).copied().unwrap_or(0);
        bits & 0xffff_ffff != 0
    };
    let outside = convention.outside_arguments().iter().copied();
    outside.filter(used).collect()
}

/// The signature of `function` from its body `blocks`. A function known
/// only from calls to it, or an i386 function that shows no parameter
/// otherwise, also gets the registers it reads as parameters.
pub(super) fn recover_for(
    program: &vlk_program::program::Program,
    function: &vlk_loader::loader::Function,
    blocks: &[Block],
    landing_pads: &[(u64, Vec<(u64, u64)>)],
    summaries: crate::lift::Summaries<'_>,
) -> Signature {
    let image = program.image();
    let takes_single = |stmt: &Stmt, register: RegisterIndex| {
        let Some(Call {
            target, through, ..
        }) = stmt.call()
        else {
            return false;
        };
        let callee = match (target, through) {
            (_, Some(through)) => crate::lift::import_called(image, through),
            (Some(target), None) => Some(summaries(*target)),
            (None, None) => None,
        };
        let arguments = callee.and_then(|callee| callee.arguments);
        arguments.is_some_and(|arguments| arguments.singles().any(|single| single == register))
    };
    let convention = crate::lift::convention_of(program, function.addr);
    let stored = crate::lift::only_stored(program, function.addr);
    let unset = |register, handed| {
        if handed {
            super::import_arguments::handed_unset(program, function.addr, register)
                || register == vlk_arch::arch::RETURN
                    && super::results::left_alone::passes_nothing(program, function.addr)
        } else {
            super::import_arguments::left_unset(program, function.addr, register)
        }
    };
    let set = |register| {
        super::import_arguments::set_by_callers(program, function.addr, register) == (true, true)
    };
    let taken = |stmt: &Stmt| {
        let call = stmt.call()?;
        if call.formatted {
            return super::call_arguments::listed_on_stack(image.isa, call).map(Taken::Bytes);
        }
        let arguments = summaries(call.target?).arguments?;
        if arguments.source == vlk_program::program::Source::Calls {
            return None;
        }
        let words = arguments.stack(call.convention);
        let named = words.map(|(at, bytes)| at + i64::from(bytes)).max();
        let named = named.unwrap_or(0);
        Some(if arguments.further.is_some() {
            Taken::Further(named)
        } else {
            Taken::Bytes(named)
        })
    };
    let mut signature = recover_in(
        blocks,
        landing_pads,
        image.isa,
        convention,
        crate::lift::write_barrier_arguments(image, function.addr)
            .unwrap_or_else(|| convention.arguments()),
        image.go_code(function.addr),
        &|stmt| vlk_prototypes::prototypes::called(image, stmt),
        &takes_single,
        stored,
        &unset,
        &set,
        &taken,
        &super::results::kept::returned_arguments(program, function.addr),
    );
    let outside = convention.outside_arguments();
    let mut registers: Vec<RegisterIndex> = Vec::new();
    if function
        .sources
        .contains(&vlk_loader::loader::NameSource::Call)
        || (image.isa == Isa::I386 && signature.params.is_empty() && signature.stack.is_empty())
    {
        registers.extend(match image.isa {
            Isa::X86_64 => 0..16,
            Isa::I386 => 0..8,
            _ => 0..0,
        });
        registers.retain(|register| *register != vlk_arch::arch::stack_pointer(image.isa));
    }
    if signature
        .inputs
        .is_some_and(|inputs| outside.iter().any(|register| inputs.contains(*register)))
    {
        registers.extend(outside_inputs(blocks, landing_pads, image.isa, convention));
    }
    if !registers.is_empty() {
        add_register_parameters(
            &mut signature,
            &registers,
            blocks,
            landing_pads,
            image.isa,
            convention,
            &|stmt| vlk_prototypes::prototypes::called(image, stmt),
            stored,
        );
    }
    // At a fixed address a datum is named by its place, and a parameter added to it is an
    // index.
    if !image.relocated.complete {
        for access in &mut signature.accesses {
            let field = |(offset, _): &(u64, _)| image.section_at(*offset).is_none();
            access.fields.retain(field);
        }
        signature
            .accesses
            .retain(|access| !access.fields.is_empty());
    }
    if let Some(ty) = image
        .wasm
        .as_ref()
        .and_then(|module| module.type_at(function.addr))
    {
        follow_wasm_type(&mut signature, ty);
    }
    if image.go_code(function.addr)
        && function
            .name
            .as_deref()
            .is_some_and(vlk_loader::loader::go::pointer_method)
        && let Some(receiver) = convention.arguments().first()
        && let Some(param) = signature
            .params
            .iter_mut()
            .find(|param| param.index == *receiver)
        && param
            .ty
            .integer()
            .is_some_and(|(bits, _)| bits == u32::from(vlk_arch::arch::pointer_bits(image.isa)))
    {
        param.ty = CType::pointer_to(CType::Void);
    }
    // The program's entry and an exception handler are not called with the
    // convention's arguments: what they read on the stack is no argument
    // after the registers.
    let called = image.entry != Some(function.addr)
        && !blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .any(|stmt| matches!(&stmt.kind, StmtKind::ExceptionReturn));
    if called {
        declare_registers_before_stack(&mut signature, image.isa, convention);
    }
    let arguments = convention.arguments();
    let declared = |register: &&RegisterIndex| {
        signature
            .params
            .iter()
            .any(|param| param.index == **register)
    };
    let declared = arguments.iter().take_while(declared).count();
    for (position, register) in arguments.iter().enumerate().skip(declared) {
        if !super::import_arguments::ignored_parameter(program, function.addr, *register) {
            break;
        }
        declare_registers(&mut signature, image.isa, &[*register], |param| {
            arguments[..position].contains(&param.index)
        });
    }
    let read = signature.params.iter().map(|param| param.index).collect();
    if let Some(named) =
        super::import_arguments::named_registers(image, function, convention, &read)
    {
        let arguments = convention.arguments();
        let floats = convention.float_arguments();
        let declared = arguments
            .iter()
            .rposition(|register| {
                signature
                    .params
                    .iter()
                    .any(|param| param.index == *register)
            })
            .map_or(0, |last| last + 1);
        for (position, register) in arguments.iter().enumerate().skip(declared) {
            if !named.contains(register) {
                continue;
            }
            let before = &arguments[..position];
            // The places before it that no integer takes are those of floats.
            let floats = match convention {
                Convention::Elfv2 => {
                    let left = before.iter().filter(|other| !named.contains(other));
                    &floats[..left.count().min(floats.len())]
                }
                _ if convention.counts_floats_with_integers() => {
                    &floats[..position.min(floats.len())]
                }
                _ => &[],
            };
            declare_registers(&mut signature, image.isa, &[*register], |param| {
                before.contains(&param.index) || floats.contains(&param.index)
            });
        }
    }
    signature
}

/// These conventions pass an argument on the stack only once the general
/// argument registers are taken, or, where floating-point ones have their
/// own registers, once those are: a stack argument while some of the
/// floating-point registers are free comes after every general one, even
/// one the body never reads. Under n64 and on Windows x64 every argument has
/// its place in either kind, and the stack follows the last place. Under o32 the
/// floats in registers come first and leave the general ones of their words unused.
pub(super) fn declare_registers_before_stack(
    signature: &mut Signature,
    isa: Isa,
    convention: Convention,
) {
    let arguments = convention.arguments();
    let floats = convention.float_arguments();
    let declared = |register: &RegisterIndex| {
        signature
            .params
            .iter()
            .any(|param| param.index == *register)
    };
    let every_float = !floats.is_empty() && floats.iter().all(declared);
    let follows = match convention {
        Convention::Lp64
        | Convention::Ilp32
        | Convention::O32
        | Convention::N64
        | Convention::Win64
        | Convention::Elfv2 => true,
        Convention::Aapcs32
        | Convention::AppleArm32
        | Convention::Aapcs64
        | Convention::AppleArm64
        | Convention::WindowsArm64
        | Convention::PowerPc => !every_float,
        _ => false,
    };
    let leading = |param: &Param| convention == Convention::O32 && floats.contains(&param.index);
    let leading_words =
        signature
            .params
            .iter()
            .filter(|param| leading(param))
            .fold(0usize, |words, param| {
                let taken =
                    usize::from(param.ty.precision() == Some(vlk_types::types::Precision::Double))
                        + 1;
                words.next_multiple_of(taken) + taken
            });
    let count = arguments
        .iter()
        .rposition(declared)
        .map_or(0, |last| last + 1)
        .max(leading_words.min(arguments.len()));
    if signature.stack.is_empty() || !follows || count == arguments.len() {
        return;
    }
    // Under AAPCS64 an argument of two doublewords, a structure or a
    // 128-bit integer, that finds only x7 left goes to the stack whole and
    // leaves x7 unused: the stack's first argument is that one.
    if matches!(
        convention,
        Convention::Aapcs64 | Convention::AppleArm64 | Convention::WindowsArm64
    ) && count + 1 == arguments.len()
        && signature.stack.starts_with(&[0, 8])
    {
        signature.stack_pair = true;
        return;
    }
    // A register left out to align a pair has no parameter.
    declare_registers(signature, isa, &arguments[count..], |param| {
        arguments[..count].contains(&param.index) || leading(param)
    });
}

/// Declares a parameter in each of `registers`, which the body does not read, after those
/// that come `before`.
fn declare_registers(
    signature: &mut Signature,
    isa: Isa,
    registers: &[RegisterIndex],
    before: impl Fn(&Param) -> bool,
) {
    let held = signature
        .params
        .iter()
        .rposition(before)
        .map_or(0, |last| last + 1);
    let floats = signature.params.split_off(held);
    signature
        .params
        .extend(registers.iter().map(|register| Param {
            index: *register,
            name: String::new(),
            ty: register_word(isa),
        }));
    signature.params.extend(floats);
    for (position, param) in signature.params.iter_mut().enumerate() {
        param.name = format!("a{position}");
    }
}

/// A WebAssembly function takes and returns what its type says, whether or
/// not its body reads every parameter; the body still tells an integer
/// from a pointer.
fn follow_wasm_type(signature: &mut Signature, ty: &vlk_loader::loader::wasm::FuncType) {
    use vlk_loader::loader::wasm::ValType;
    let declared = |value: ValType, inferred: Option<&CType>| match value {
        ValType::F32 => CType::Named("float".to_owned()),
        ValType::F64 => CType::Named("double".to_owned()),
        _ => {
            let bytes = value.bits() / 8;
            match inferred {
                Some(inferred @ CType::Pointer(_)) if bytes == 4 => inferred.clone(),
                Some(inferred @ CType::Int { bytes: size, .. }) if *size == bytes => {
                    inferred.clone()
                }
                _ => CType::Int {
                    bytes,
                    signed: true,
                },
            }
        }
    };
    let passed = ValType::in_registers(&ty.params);
    let params = passed
        .iter()
        .enumerate()
        .map(|(position, value)| {
            let index = position as RegisterIndex;
            let inferred = signature.params.iter().find(|param| param.index == index);
            Param {
                index,
                name: format!("a{position}"),
                ty: declared(*value, inferred.map(|param| &param.ty)),
            }
        })
        .collect();
    signature.params = params;
    for position in 0..passed.len() {
        signature.arguments.insert(position as RegisterIndex);
    }
    signature.ret = match ValType::in_registers(&ty.results).as_slice() {
        [] => CType::Void,
        [value] => declared(*value, Some(&signature.ret)),
        _ => signature.ret.clone(),
    };
}

/// Whether the body reads what `register` holds on entry only to store it: nothing reads
/// the value then.
fn only_stores(inputs: &RegisterInputs, blocks: &[Block], register: RegisterIndex) -> bool {
    inputs.read_at[&register].iter().all(|(block, position)| {
        let StmtKind::Store { addr, .. } = &blocks[*block].stmts[*position].kind else {
            return false;
        };
        let mut address = FxHashSet::default();
        vlk_ir::ir::visit::collect_reads(addr, &mut address);
        !address.contains(&register)
    })
}

/// Takes from `inputs` the registers in `stored` that the body reads only to store.
fn drop_stored(inputs: &mut RegisterInputs, blocks: &[Block], stored: Registers) {
    let dropped: Vec<RegisterIndex> = inputs
        .inputs
        .iter()
        .copied()
        .filter(|register| stored.contains(*register) && only_stores(inputs, blocks, *register))
        .collect();
    inputs.remove(dropped);
}

/// Takes from `inputs` the registers whose value on entry nobody set. A compiler stores what a
/// register happens to hold where the source leaves a value unset, or returns it where it is
/// one of `results`: such a register follows one that nothing reads, or is a vector register
/// that the body only stores, with its upper half, which is not the caller's to set for a
/// float. The calls have to show it `unset`, unless each instruction that stores it stores
/// registers in a row and the one before it is no argument either. A register the body only
/// hands to the functions it calls may hold nothing as well, where the calls show it. Gives
/// the registers it drops.
fn drop_unset(
    inputs: &mut RegisterInputs,
    blocks: &[Block],
    arguments: &[RegisterIndex],
    float_arguments: &[RegisterIndex],
    results: &[RegisterIndex],
    unset: &dyn Fn(RegisterIndex, bool) -> bool,
) -> Vec<RegisterIndex> {
    let unread_before = |registers: &[RegisterIndex], register: RegisterIndex| {
        registers
            .windows(2)
            .find(|pair| pair[1] == register && !inputs.inputs.contains(&pair[0]))
            .map(|pair| pair[0])
    };
    let mut dropped: Vec<RegisterIndex> = inputs
        .inputs
        .iter()
        .copied()
        .filter(|register| {
            let read_at = &inputs.read_at[register];
            if only_handed(blocks, read_at, *register) {
                return unset(*register, true);
            }
            let Some(stores) = stored_at(blocks, read_at, *register) else {
                return results.contains(register)
                    && unread_before(arguments, *register).is_some()
                    && unset(*register, false);
            };
            let whole = |registers: &[RegisterIndex]| {
                stores.iter().all(|(block, position)| {
                    stored_whole(&blocks[*block].stmts, *position, registers)
                })
            };
            if let Some(before) = unread_before(float_arguments, *register)
                && whole(&[before, *register])
            {
                return true;
            }
            (float_arguments.contains(register) && whole(&[*register])
                || unread_before(arguments, *register).is_some())
                && unset(*register, false)
        })
        .collect();
    dropped.sort_unstable();
    inputs.remove(dropped.iter().copied());
    dropped
}

/// Whether each of the statements `read_at` is a call that names `register` itself as an
/// argument.
fn only_handed(blocks: &[Block], read_at: &[(usize, usize)], register: RegisterIndex) -> bool {
    let itself = |arg: &Expr| matches!(arg, Expr::Reg { index, .. } if *index == register);
    let hands = |(block, position): &(usize, usize)| {
        let call = blocks[*block].stmts[*position].call();
        let mut args = call.into_iter().flat_map(|call| call.args.iter().flatten());
        args.any(itself)
    };
    !read_at.is_empty() && read_at.iter().all(hands)
}

/// Takes from `inputs` the registers that the body only pushes to keep the stack aligned,
/// unless each call has `set` one: what a function does not use may still be passed to it.
fn drop_padding(
    inputs: &mut RegisterInputs,
    blocks: &[Block],
    landing_pads: &[(u64, Vec<(u64, u64)>)],
    isa: Isa,
    convention: Convention,
    set: &dyn Fn(RegisterIndex) -> bool,
    taken: &dyn Fn(&Stmt) -> Option<Taken>,
) {
    let padding = super::call_arguments::padding(isa, convention, landing_pads, blocks, taken);
    let dropped: Vec<RegisterIndex> = inputs
        .inputs
        .iter()
        .copied()
        .filter(|register| {
            stored_at(blocks, &inputs.read_at[register], *register)
                .is_some_and(|stores| stores.iter().all(|store| padding.contains(store)))
                && !set(*register)
        })
        .collect();
    inputs.remove(dropped);
}

/// Where the body stores what `register` holds on entry, if of the statements `read_at`
/// none does anything else with it. A call that names no arguments does not tell that it
/// passes the register on.
fn stored_at(
    blocks: &[Block],
    read_at: &[(usize, usize)],
    register: RegisterIndex,
) -> Option<Vec<(usize, usize)>> {
    let mut stores = Vec::new();
    for &(block, position) in read_at {
        let stmt = &blocks[block].stmts[position];
        let reads = |expr: &Expr| {
            let mut read = FxHashSet::default();
            vlk_ir::ir::visit::collect_reads(expr, &mut read);
            read.contains(&register)
        };
        match &stmt.kind {
            StmtKind::Store { addr, .. } if !reads(addr) => stores.push((block, position)),
            StmtKind::Call(_) if !stmt.operands().into_iter().any(reads) => {}
            _ => return None,
        }
    }
    (!stores.is_empty()).then_some(stores)
}

/// Whether the instruction of the statement at `position` stores both halves of each of
/// the vector registers whose low halves are `registers`.
pub(super) fn stored_whole(stmts: &[Stmt], position: usize, registers: &[RegisterIndex]) -> bool {
    let Stmt {
        at: Some(at),
        kind: StmtKind::Store { .. },
    } = &stmts[position]
    else {
        return false;
    };
    let mut together = FxHashSet::default();
    for stmt in stmts.iter().filter(|stmt| stmt.at == Some(*at)) {
        if let StmtKind::Store { value, .. } = &stmt.kind {
            vlk_ir::ir::visit::collect_reads(value, &mut together);
        }
    }
    registers
        .iter()
        .all(|low| together.contains(low) && together.contains(&(low + 1)))
}

#[expect(
    clippy::too_many_arguments,
    reason = "The registers a body reads depend on its blocks, its convention and the prototypes of the functions it calls together."
)]
fn add_register_parameters(
    signature: &mut Signature,
    registers: &[RegisterIndex],
    blocks: &[Block],
    landing_pads: &[(u64, Vec<(u64, u64)>)],
    isa: Isa,
    convention: Convention,
    callees: CalleePrototypeLookup<'_>,
    stored: Registers,
) {
    let mut ir = vlk_ir::ir::FunctionIr::new(isa, convention, blocks.to_vec());
    ir.code.landing_pads = landing_pads.to_vec();
    crate::passes::frame_slots::settle(&mut ir);
    let mut recovered = register_inputs(
        &ir.code.blocks,
        landing_pads,
        isa,
        convention,
        false,
        registers,
        &[],
        callees,
        &|_, _| false,
        &[],
    );
    if !recovered.known_inputs {
        return;
    }
    drop_stored(&mut recovered, &ir.code.blocks, stored);
    // A function that never returns saves the registers it has to keep and never restores them.
    let sp = vlk_arch::arch::stack_pointer(isa);
    let saved = |register: RegisterIndex| {
        let stores = stored_at(&ir.code.blocks, &recovered.read_at[&register], register);
        !convention.clobbered().contains(register)
            && stores.is_some_and(|stores| {
                stores.iter().all(|(block, position)| {
                    matches!(&ir.code.blocks[*block].stmts[*position].kind,
                        StmtKind::Store { addr, .. }
                            if crate::passes::register_saves::slot(addr, sp).is_some())
                })
            })
    };
    // A result register returned as it came, and read nowhere else, tells
    // of no argument: the function may as well return nothing.
    let passed_through = |register: RegisterIndex| {
        convention.results().contains(&register)
            && !convention.arguments().contains(&register)
            && !ir.code.blocks.iter().flat_map(|block| &block.stmts).any(|stmt| {
                !matches!(&stmt.kind, StmtKind::Ret { value: Expr::Reg { index, .. }, .. } if *index == register)
                    && vlk_ir::ir::visit::statement_reads_register(stmt, register)
            })
    };
    for &register in registers {
        if !recovered.inputs.contains(&register)
            || passed_through(register)
            || saved(register)
            || signature.params.iter().any(|param| param.index == register)
        {
            continue;
        }
        signature.params.push(Param {
            index: register,
            name: format!("a{}", signature.params.len()),
            ty: match vlk_arch::arch::vector_half(isa, register) {
                Some(_) if recovered.wide_inputs.contains(&register) => {
                    CType::Named("double".to_owned())
                }
                Some(_) => CType::Named("float".to_owned()),
                None => register_word(isa),
            },
        });
        signature.arguments.insert(register);
    }
    let others = signature
        .inputs
        .unwrap_or_default()
        .difference(registers.iter().copied().collect());
    signature.inputs = Some(others.union(recovered.incoming));
    let (signed, accesses) =
        parameter_types(&ir.code.blocks, isa, &|_| None, &mut signature.params);
    signature.signed.extend(signed);
    signature.accesses = accesses;
}

pub fn recover_with(
    blocks: &[Block],
    landing_pads: &[(u64, Vec<(u64, u64)>)],
    isa: Isa,
    convention: Convention,
    go: bool,
    callees: CalleePrototypeLookup<'_>,
) -> Signature {
    recover_in(
        blocks,
        landing_pads,
        isa,
        convention,
        convention.arguments(),
        go,
        callees,
        &|_, _| false,
        Registers::default(),
        &|_, _| false,
        &|_| false,
        &|_| None,
        &[],
    )
}

/// Whether the body reads none of `registers` as it is on entry other than to save it. A
/// variadic function saves every floating-point argument register to its register save area.
/// A store to the memory a call reads as an argument passes the register on instead.
fn only_saved(blocks: &[Block], registers: &[RegisterIndex]) -> bool {
    let passed: Vec<&Expr> = blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .filter_map(|stmt| match &stmt.kind {
            StmtKind::Call(call) => call.args.as_ref(),
            _ => None,
        })
        .flatten()
        .filter_map(|arg| match arg {
            Expr::Load { addr, .. } => Some(addr.as_ref()),
            _ => None,
        })
        .collect();
    let saves: Vec<(usize, usize)> = blocks
        .iter()
        .enumerate()
        .flat_map(|(index, block)| {
            let stmts = block.stmts.iter().enumerate();
            stmts.map(move |(at, stmt)| ((index, at), stmt))
        })
        .filter(|(_, stmt)| {
            matches!(&stmt.kind, StmtKind::Store { addr, value: Expr::Reg { .. }, .. }
                if !passed.contains(&addr))
        })
        .map(|(at, _)| at)
        .collect();
    !crate::passes::register_saves::read_besides(blocks, &Cfg::normal(blocks), &saves, registers)
}

/// `takes_single` tells whether a call takes a float of single precision in a register,
/// and `stored` are the registers whose value on entry the body stores and never reads. Of
/// another, `unset` tells whether the calls show that nothing passes one there, and `set`
/// whether each puts something there for it alone. `taken` gives what a call takes from the
/// stack. In the registers of `returned` the function returns what it finds there.
#[expect(
    clippy::too_many_arguments,
    reason = "The registers a body reads depend on its blocks, its convention and the prototypes of the functions it calls together."
)]
fn recover_in(
    blocks: &[Block],
    landing_pads: &[(u64, Vec<(u64, u64)>)],
    isa: Isa,
    convention: Convention,
    arguments: &[RegisterIndex],
    go: bool,
    callees: CalleePrototypeLookup<'_>,
    takes_single: &dyn Fn(&Stmt, RegisterIndex) -> bool,
    stored: Registers,
    unset: &dyn Fn(RegisterIndex, bool) -> bool,
    set: &dyn Fn(RegisterIndex) -> bool,
    taken: &dyn Fn(&Stmt) -> Option<Taken>,
    returned: &[(RegisterIndex, Option<Precision>)],
) -> Signature {
    let (arguments, float_arguments) = match isa {
        Isa::Unsupported => (&[][..], &[][..]),
        _ => (arguments, convention.float_arguments()),
    };
    let mut recovered = register_inputs(
        blocks,
        landing_pads,
        isa,
        convention,
        go,
        arguments,
        float_arguments,
        callees,
        takes_single,
        returned,
    );
    drop_stored(&mut recovered, blocks, stored);
    let unset = drop_unset(
        &mut recovered,
        blocks,
        arguments,
        float_arguments,
        convention.integer_results(),
        unset,
    );
    drop_padding(
        &mut recovered,
        blocks,
        landing_pads,
        isa,
        convention,
        set,
        taken,
    );
    let RegisterInputs {
        inputs,
        read_at,
        incoming,
        wide_inputs,
        known_inputs,
    } = recovered;
    // Arguments are passed in order, so every register before the last one
    // the body reads is a parameter too, even one only passed on.
    let count = arguments
        .iter()
        .rposition(|register| inputs.contains(register))
        .map_or(0, |last| last + 1);
    let mut params: Vec<Param> = arguments[..count]
        .iter()
        .enumerate()
        .map(|(position, register)| Param {
            index: *register,
            name: format!("a{position}"),
            ty: register_word(isa),
        })
        .collect();
    // The floating-point arguments follow, a float where only the low 32
    // bits are read.
    let float_count = float_arguments
        .iter()
        .rposition(|register| inputs.contains(register))
        .map_or(0, |last| last + 1);
    let float_count = if convention.counts_floats_apart()
        && float_count == float_arguments.len()
        && only_saved(blocks, float_arguments)
    {
        0
    } else {
        float_count
    };
    // Under the Windows x64 and n64 conventions each argument has a place, and takes the
    // general or the float register of that place.
    let positional = matches!(convention, Convention::Win64 | Convention::N64);
    // Of the two registers of a place, one that calls only hand on holds what was left there.
    let used = |register: RegisterIndex| {
        read_at[&register].iter().any(|(block, position)| {
            let stmt = &blocks[*block].stmts[*position];
            let call = matches!(&stmt.kind, StmtKind::Call(_));
            stmt.operands().into_iter().any(|operand| {
                !(call && matches!(vlk_ir::ir::visit::low_word(operand), Expr::Reg { .. }))
                    && vlk_ir::ir::visit::reads_register(operand, register)
            })
        })
    };
    let left = |position: usize| !used(arguments[position]) && used(float_arguments[position]);
    if positional {
        for (position, register) in arguments.iter().enumerate().take(float_count).skip(count) {
            params.push(Param {
                index: *register,
                name: format!("a{position}"),
                ty: register_word(isa),
            });
        }
    }
    let mut places = convention.float_positions(float_count, |register| inputs.contains(&register));
    for (position, register) in float_arguments[..float_count].iter().enumerate() {
        if positional && !inputs.contains(register) {
            continue;
        }
        let narrow = !wide_inputs.contains(register);
        let in_order = places.next().filter(|place| *place < params.len());
        let position = in_order.unwrap_or(position);
        let shared = in_order.is_some()
            || positional && (!inputs.contains(&arguments[position]) || left(position));
        let param = Param {
            index: *register,
            name: format!("a{}", if shared { position } else { params.len() }),
            ty: CType::Named(if narrow { "float" } else { "double" }.to_owned()),
        };
        if shared {
            params[position] = param;
        } else {
            params.push(param);
        }
    }
    // Under o32 the leading float arguments take the place of the general
    // registers their words would fill, and come first.
    if convention == Convention::O32 && float_count > 0 {
        let mut covered = Vec::new();
        let mut words = 0;
        for register in &float_arguments[..float_count] {
            let double = wide_inputs.contains(register);
            if double {
                words = (words + 1) & !1;
            }
            covered.extend(arguments.iter().skip(words).take(1 + usize::from(double)));
            words += 1 + usize::from(double);
        }
        params.retain(|param| !covered.contains(&param.index) || inputs.contains(&param.index));
        params.sort_by_key(|param| !float_arguments.contains(&param.index));
        for (position, param) in params.iter_mut().enumerate() {
            param.name = format!("a{position}");
        }
    }
    // A Go function value's code reads its closure's context.
    if let Some(register) = convention.closure()
        && inputs.contains(&register)
    {
        params.push(Param {
            index: register,
            name: "closure".to_owned(),
            ty: CType::pointer_to(CType::Void),
        });
    }

    // The address a caller passes for a result returned in memory, which
    // its calls pass last.
    if let Some(register) = convention.indirect_result()
        && inputs.contains(&register)
    {
        params.push(Param {
            index: register,
            name: format!("a{}", params.len()),
            ty: register_word(isa),
        });
    }

    let (signed_args, accesses) = parameter_types(blocks, isa, callees, &mut params);
    let ret = vlk_ir::ir::cfg::own_return(blocks).map_or(CType::U64, expression_type);

    let registers_full = arguments
        .iter()
        .all(|register| params.iter().any(|param| param.index == *register));
    let frame = match (registers_full, isa) {
        (_, Isa::AArch64 | Isa::Arm32)
            if matches!(
                convention,
                Convention::Aapcs64
                    | Convention::AppleArm64
                    | Convention::WindowsArm64
                    | Convention::Aapcs32
                    | Convention::AppleArm32
                    | Convention::GoArm64
                    | Convention::GoAbi0Arm64
            ) =>
        {
            stack_arguments(blocks, landing_pads, isa, convention)
        }
        (
            _,
            Isa::I386
            | Isa::RiscV32
            | Isa::RiscV64
            | Isa::Mips32
            | Isa::Mips64
            | Isa::PowerPc
            | Isa::PowerPc64,
        ) => stack_arguments(blocks, landing_pads, isa, convention),
        (true, Isa::X86_64) => stack_arguments(blocks, landing_pads, isa, convention),
        (false, Isa::X86_64)
            if matches!(
                convention,
                Convention::SysV | Convention::Win64 | Convention::GoAmd64
            ) =>
        {
            stack_arguments(blocks, landing_pads, isa, convention)
        }
        _ => StackFrame::default(),
    };
    let stack = frame.offsets;
    let aggregate = convention == Convention::SysV && !registers_full && !stack.is_empty();

    let returns = |(block, position): &(usize, usize)| {
        matches!(&blocks[*block].stmts[*position].kind, StmtKind::Ret { .. })
    };
    let calls = |(block, position): &(usize, usize)| {
        matches!(&blocks[*block].stmts[*position].kind, StmtKind::Call(_))
    };
    Signature {
        params,
        unset,
        first_unsettled: false,
        inputs: known_inputs.then_some(incoming),
        only_passed: read_at
            .iter()
            .filter(|(_, places)| places.iter().all(calls))
            .map(|(register, places)| (*register, places.clone()))
            .collect(),
        only_returned: read_at
            .iter()
            .filter(|(_, places)| places.iter().all(returns))
            .map(|(register, _)| *register)
            .collect(),
        arguments: arguments
            .iter()
            .chain(float_arguments)
            .copied()
            .filter(|register| inputs.contains(register))
            .collect(),
        ret,
        accesses,
        signed: signed_args,
        stack,
        stack_widths: frame.widths,
        // Only where every argument is on the stack: a variable a stack
        // argument past the registers is copied to keeps an integer type.
        // Go's runtime metadata types its arguments.
        stack_pointees: if matches!(convention, Convention::Cdecl | Convention::Stdcall) {
            frame.pointees
        } else {
            Vec::new()
        },
        stack_results: frame.results,
        stack_bytes: frame.bytes,
        stack_extended: frame.extended,
        stack_pair: false,
        stack_unknown: frame.unknown,
        stack_reached: frame.reached,
        indirect_result: convention
            .indirect_result()
            .is_some_and(|register| inputs.contains(&register)),
        aggregate,
    }
}

fn parameter_types(
    blocks: &[Block],
    isa: Isa,
    callees: CalleePrototypeLookup<'_>,
    params: &mut [Param],
) -> (FxHashSet<RegisterIndex>, Vec<Access>) {
    if params.is_empty() {
        return Default::default();
    }
    // Which argument each register derives from through copies and base-preserving
    // arithmetic. A register written once has one origin everywhere; one written more
    // often only from its write to the end of the block.
    let mut definitions: FxHashMap<RegisterIndex, usize> = FxHashMap::default();
    for stmt in blocks.iter().flat_map(|block| &block.stmts) {
        match &stmt.kind {
            StmtKind::Assign { dest, .. } => *definitions.entry(dest.index).or_default() += 1,
            StmtKind::Call(_) | StmtKind::Machine { .. } => {
                vlk_ir::ir::visit::for_each_write(stmt, |register| {
                    *definitions.entry(register).or_default() += 2;
                });
            }
            _ => {}
        }
    }
    let entry_origins: Held = params
        .iter()
        .map(|param| (param.index, param.index))
        .collect();
    let pointer = vlk_arch::arch::pointer_bytes(isa);
    let cfg = vlk_ir::ir::cfg::Cfg::normal(blocks);
    let settle = |exact: bool| {
        let mut origins = Origins {
            entry: entry_origins.clone(),
            global: entry_origins
                .iter()
                .filter(|(register, _)| !definitions.contains_key(register))
                .collect(),
            slots: FxHashMap::default(),
            definitions: definitions.clone(),
            sp: vlk_arch::arch::stack_pointer(isa),
            pointer,
            exact,
        };
        origins.slots = origins.saved(blocks, &cfg);
        let entry = origins.settle(blocks, &cfg);
        (origins, entry)
    };
    let (origins, entry) = settle(false);

    let mut vector_reads: FxHashMap<RegisterIndex, Option<u8>> = FxHashMap::default();
    for stmt in blocks.iter().flat_map(|block| &block.stmts) {
        for value in stmt.operands() {
            vector_operands(value, &mut vector_reads);
        }
    }
    // The first general-register access through a pointer argument gives its element,
    // else the first vector one read as floats or lanes; a vector's high half says nothing.
    let mut pointer_elements: FxHashMap<RegisterIndex, (bool, CType)> = FxHashMap::default();
    let note = |addr: &Expr,
                width: u8,
                register: Option<RegisterIndex>,
                read_as: Option<Option<u8>>,
                origin: &Held,
                elements: &mut FxHashMap<RegisterIndex, (bool, CType)>| {
        let Some(param) = Some(addr)
            .filter(|addr| !origins.counts_from_table(addr, origin))
            .and_then(|addr| base_register(addr, pointer))
            .and_then(|base| origin.get(base))
            .or_else(|| origins.slot_origin(addr))
        else {
            return;
        };
        let held = read_as.or_else(|| register.and_then(|index| vector_reads.get(&index).copied()));
        let (float, element) =
            match register.and_then(|index| vlk_arch::arch::vector_half(isa, index)) {
                Some(true) => return,
                Some(false) => match held {
                    Some(None) if matches!(width, 4 | 8) => (
                        true,
                        CType::Named(if width == 4 { "float" } else { "double" }.to_owned()),
                    ),
                    Some(Some(lane)) => (true, CType::int(lane, false)),
                    _ => return,
                },
                None => (false, CType::int(width, false)),
            };
        match elements.get(&param) {
            Some((false, _)) => {}
            Some((true, _)) if float => {}
            _ => {
                elements.insert(param, (float, element));
            }
        }
    };
    let note_integer_loads =
        |value: &Expr, origin: &Held, elements: &mut FxHashMap<RegisterIndex, (bool, CType)>| {
            let mut nested = Vec::new();
            integer_loads(value, &mut nested);
            for (addr, width) in nested {
                note(addr, width, None, None, origin, elements);
            }
        };
    let mut code_pointers: FxHashSet<RegisterIndex> = FxHashSet::default();
    // Arguments stored through, which no prototype's const may claim.
    let mut stored: FxHashSet<RegisterIndex> = FxHashSet::default();
    origins.visit(blocks, &entry, &mut |_, _, stmt, origin| {
        if let StmtKind::Store { addr, .. } = &stmt.kind
            && let Some(target) =
                base_origin(addr, origin, &origins).or_else(|| origins.slot_origin(addr))
        {
            stored.insert(target);
        }
        match &stmt.kind {
            StmtKind::Assign { dest, value, .. } => {
                if let Some((addr, width)) = load_of(value) {
                    note(
                        addr,
                        width,
                        Some(dest.index),
                        None,
                        origin,
                        &mut pointer_elements,
                    );
                } else {
                    note_integer_loads(value, origin, &mut pointer_elements);
                }
                let mut operands = Vec::new();
                operation_loads(value, &mut operands);
                for (op, addr, width) in operands {
                    let read_as = vector_operand_type(op);
                    if read_as != Some(None)
                        || op.argument_precision().map(|p| u32::from(p.bits()))
                            == Some(u32::from(width) * 8)
                    {
                        note(
                            addr,
                            width,
                            Some(dest.index),
                            read_as,
                            origin,
                            &mut pointer_elements,
                        );
                    }
                }
            }
            StmtKind::Machine { .. } => {
                if let Some((addr, accessed)) = stmt.machine_memory() {
                    note(
                        addr,
                        accessed.element,
                        None,
                        None,
                        origin,
                        &mut pointer_elements,
                    );
                }
            }
            StmtKind::Store {
                addr, width, value, ..
            } => {
                let register = match value {
                    Expr::Reg { index, .. } => Some(*index),
                    Expr::Bin { lhs, .. } => match lhs.as_ref() {
                        Expr::Reg { index, .. } => Some(*index),
                        _ => None,
                    },
                    _ => None,
                };
                note(addr, *width, register, None, origin, &mut pointer_elements);
            }
            StmtKind::Brif { lhs, rhs, .. } => {
                for value in [lhs, rhs] {
                    note_integer_loads(value, origin, &mut pointer_elements);
                }
            }
            StmtKind::Ret { value, .. } => {
                note_integer_loads(value, origin, &mut pointer_elements);
            }
            // An argument the code calls or jumps through points at code.
            StmtKind::Call(_) | StmtKind::BrIndirect { .. } => {
                if let Some(Expr::Reg { index, .. }) = stmt.through()
                    && let Some(param) = origin.get(*index)
                {
                    code_pointers.insert(param);
                }
            }
            _ => {}
        }
    });
    for param in params.iter_mut() {
        if let Some((_, element)) = pointer_elements.get(&param.index) {
            param.ty = CType::pointer_to(element.clone());
        } else if code_pointers.contains(&param.index) {
            param.ty = CType::pointer_to(CType::Void);
        }
    }
    let (copied, copied_entry) = settle(true);
    let offered = prototype_types(blocks, (&copied, &copied_entry), callees);
    for param in params.iter_mut() {
        if let Some(ty) = offered.get(&param.index) {
            crate::analysis::typing::settle_param(param, ty);
        }
    }
    let byte_pointer = CType::pointer_to(CType::int(1, false));
    let text = if params.iter().any(|param| param.ty == byte_pointer) {
        let mut collector = strings::Collector::new(blocks, callees, &origins);
        origins.visit(blocks, &entry, &mut |block, position, stmt, origin| {
            collector.visit(block, position, stmt, origin, &origins);
        });
        collector.finish()
    } else {
        strings::Text::default()
    };
    for param in params.iter_mut() {
        if param.ty == byte_pointer
            && text.strings.contains(&param.index)
            && !text.wide.contains(&param.index)
        {
            let element = if text.written.contains(&param.index) {
                "char"
            } else {
                "const char"
            };
            param.ty = CType::pointer_to(CType::Named(element.to_owned()));
        } else if stored.contains(&param.index)
            && let CType::Pointer(target) = &mut param.ty
            && let CType::Named(name) = target.as_mut()
            && let Some(mutable) = name.strip_prefix("const ")
        {
            *name = mutable.to_owned();
        }
    }

    (
        signed_parameters(blocks, &origins, &entry),
        parameter_accesses(blocks, &cfg, params, &copied),
    )
}

fn signed_parameters(
    blocks: &[Block],
    origins: &Origins,
    entry: &[Option<Held>],
) -> FxHashSet<RegisterIndex> {
    let mut signed_args: FxHashSet<RegisterIndex> = FxHashSet::default();
    origins.visit(blocks, entry, &mut |_, _, stmt, origin| {
        let mut signed: FxHashSet<RegisterIndex> = FxHashSet::default();
        match &stmt.kind {
            StmtKind::Brif { cond, lhs, rhs, .. } => {
                note_signed_cond(*cond, &[lhs, rhs], &mut signed);
            }
            _ => {
                for value in stmt.operands() {
                    signed_in_expr(value, &mut signed);
                }
            }
        }
        signed_args.extend(
            signed
                .iter()
                .filter_map(|register| origin.get(*register))
                .filter(|param| *param != DATUM),
        );
    });

    signed_args
}

/// The fields read and written through each parameter, counted from the argument
/// itself.
fn parameter_accesses(
    blocks: &[Block],
    cfg: &vlk_ir::ir::cfg::Cfg,
    params: &[Param],
    copied: &Origins,
) -> Vec<Access> {
    let mut offsets: FxHashMap<RegisterIndex, std::collections::BTreeMap<u64, u8>> =
        FxHashMap::default();
    copied.visit_on_some_way(blocks, cfg, &mut |_, _, stmt, origin| {
        let access = match &stmt.kind {
            StmtKind::Assign { value, .. } => load_of(value),
            StmtKind::Store { addr, width, .. } => Some((addr, *width)),
            _ => None,
        };
        if let Some((addr, width)) = access
            && let Some((base, offset)) = split_address(addr)
            && let Some(param) = origin.get(base)
        {
            offsets
                .entry(param)
                .or_default()
                .entry(offset)
                .or_insert(width);
        }
    });
    params
        .iter()
        .filter_map(|param| {
            let fields = offsets.get(&param.index)?;
            Some(Access {
                register: param.index,
                fields: fields
                    .iter()
                    .map(|(offset, width)| (*offset, CType::int(*width, false)))
                    .collect(),
            })
        })
        .collect()
}

struct RegisterInputs {
    inputs: FxHashSet<RegisterIndex>,
    /// The block and position of each statement that reads one of them as the caller
    /// left it.
    read_at: FxHashMap<RegisterIndex, Vec<(usize, usize)>>,
    incoming: vlk_types::types::Registers,
    wide_inputs: FxHashSet<RegisterIndex>,
    known_inputs: bool,
}

impl RegisterInputs {
    fn remove(&mut self, registers: impl IntoIterator<Item = RegisterIndex>) {
        for register in registers {
            self.inputs.remove(&register);
            self.incoming.remove(register);
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "The registers a body reads depend on its blocks, its convention and the prototypes of the functions it calls together."
)]
fn register_inputs(
    blocks: &[Block],
    landing_pads: &[(u64, Vec<(u64, u64)>)],
    isa: Isa,
    convention: Convention,
    go: bool,
    arguments: &[RegisterIndex],
    float_arguments: &[RegisterIndex],
    callees: CalleePrototypeLookup<'_>,
    takes_single: &dyn Fn(&Stmt, RegisterIndex) -> bool,
    returned: &[(RegisterIndex, Option<Precision>)],
) -> RegisterInputs {
    // AArch64's indirect result register is no argument, but whether the
    // body reads it says whether the function returns through memory.
    let indirect = (isa == Isa::AArch64).then_some(8);
    let universe: Registers = arguments
        .iter()
        .chain(float_arguments)
        .copied()
        .chain(indirect)
        .chain(convention.closure())
        .collect();

    let returns_argument = !results_take_first_arguments(convention)
        && convention.platform() != Convention::Aapcs32
        && arguments.contains(&vlk_arch::arch::RETURN);
    let effects = blocks.iter().flat_map(|block| &block.stmts).any(|stmt| {
        matches!(&stmt.kind, StmtKind::Store { .. } | StmtKind::Call(_))
            || stmt.machine_access() != vlk_ir::ir::MachineAccess::None
    });
    let mut inputs: FxHashSet<RegisterIndex> = FxHashSet::default();
    let mut read_at: FxHashMap<RegisterIndex, Vec<(usize, usize)>> = FxHashMap::default();
    let mut incoming = vlk_types::types::Registers::default();
    let mut wide_inputs: FxHashSet<RegisterIndex> = FxHashSet::default();
    let mut copies: Vec<(RegisterIndex, (usize, usize))> = Vec::new();
    let known_inputs =
        vlk_ir::ir::cfg::closed(blocks, landing_pads, vlk_ir::ir::cfg::Closure::Branches);
    let cfg = if known_inputs {
        Cfg::new(blocks, landing_pads)
    } else {
        Cfg::normal(blocks)
    };
    let writes: Vec<Vec<Registers>> = blocks
        .iter()
        .map(|block| {
            let stmts = block.stmts.iter();
            stmts
                .map(|stmt| written_by(stmt, float_arguments, go))
                .collect()
        })
        .collect();
    let needed = known_inputs
        .then(|| needed_assignments(blocks, &cfg, isa, convention))
        .flatten();
    // A register read before it is written is an argument.
    let followed = if known_inputs {
        cfg.unwinds.items().is_empty()
    } else {
        landing_pads.is_empty()
            && vlk_ir::ir::cfg::closed(blocks, landing_pads, vlk_ir::ir::cfg::Closure::Named)
    };
    let entry = followed
        .then(|| paths::definite_writes(blocks, &cfg, &writes))
        .flatten()
        .unwrap_or_else(|| {
            let mut writes = Writes {
                writes: &writes,
                lost: convention.clobbered(),
            };
            let start = [(0, Registers::default())];
            vlk_ir::ir::cfg::forward_on_known_ways(&mut writes, blocks, &cfg, start)
                .into_iter()
                .map(|entry| Some(entry.unwrap_or(universe)))
                .collect()
        });
    let mut used = FxHashSet::default();
    for (index, block) in blocks.iter().enumerate() {
        let Some(mut written) = entry[index] else {
            continue;
        };
        for (position, stmt) in block.stmts.iter().enumerate() {
            // What is left in a result register after a call may be there for no caller.
            let left_by_call =
                matches!(&stmt.kind, StmtKind::Ret { .. }) && written.contains(CALLED);
            // Results can pass incoming values through without an explicit read.
            if known_inputs && matches!(&stmt.kind, StmtKind::Ret { .. }) && !left_by_call {
                let returned = returned.iter().map(|(register, _)| register);
                for register in convention.results().iter().chain(returned) {
                    if !written.contains(*register) {
                        incoming.insert(*register);
                    }
                }
            }
            let needed = needed.as_ref().is_none_or(|needed| needed[index][position]);
            if known_inputs && needed && !left_by_call {
                vlk_ir::ir::visit::for_each_read(stmt, |register| {
                    if !written.contains(register) {
                        incoming.insert(register);
                    }
                });
            }
            used.clear();
            match &stmt.kind {
                StmtKind::Machine { .. }
                | StmtKind::Brif { .. }
                | StmtKind::BrIndirect { .. }
                | StmtKind::Switch { .. } => {
                    for value in stmt.operands() {
                        vlk_ir::ir::visit::collect_reads(value, &mut used);
                    }
                }
                StmtKind::Assign { dest, value, .. } => {
                    if needed {
                        vlk_ir::ir::visit::collect_reads(
                            assigned_source(value, dest.index),
                            &mut used,
                        );
                    }
                }
                StmtKind::Store { addr, value, .. } => {
                    if needed {
                        vlk_ir::ir::visit::collect_reads(addr, &mut used);
                        vlk_ir::ir::visit::collect_reads(value, &mut used);
                    }
                }
                // AAPCS64 can return an unchanged first argument even when
                // the function has effects. Other conventions keep the
                // void-return heuristic for such functions.
                // A further result left as it came in is no word of the
                // result, as an absent slice has no length: only the first
                // tells of an argument.
                StmtKind::Ret {
                    value:
                        Expr::Apply {
                            op: vlk_ir::ir::Operation::Results,
                            args,
                        },
                    ..
                } if !convention.go_registers()
                    && (results_take_first_arguments(convention)
                        || !(returns_argument && effects)) =>
                {
                    if let Some(first) = args.first() {
                        vlk_ir::ir::visit::collect_reads(first, &mut used);
                    }
                }
                StmtKind::Ret { value, .. }
                    if results_take_first_arguments(convention)
                        || !(returns_argument && effects) =>
                {
                    vlk_ir::ir::visit::collect_reads(value, &mut used)
                }
                // The first of several results may be the argument the
                // function leaves alone; the others it returns are read,
                // where results come back in the registers of arguments.
                StmtKind::Ret {
                    value:
                        Expr::Apply {
                            op: vlk_ir::ir::Operation::Results,
                            args,
                        },
                    ..
                } if convention.go_registers() => {
                    for value in args.iter().skip(1) {
                        vlk_ir::ir::visit::collect_reads(value, &mut used);
                    }
                }
                StmtKind::Ret { .. } => {}
                StmtKind::Call(call) => {
                    let Call {
                        kind,
                        convention: called,
                        through,
                        args,
                        ..
                    } = &**call;
                    for value in through.iter().chain(args.iter().flatten()) {
                        vlk_ir::ir::visit::collect_reads(value, &mut used);
                    }
                    // A call with unknown arguments gets the argument registers up to the last
                    // one the block sets; earlier ones it does not set hold the function's own.
                    if *kind != vlk_types::types::CallKind::Syscall && args.is_none() && !go {
                        inherited_call_arguments(
                            block,
                            position,
                            *called,
                            through.as_ref(),
                            super::call_arguments::variadic_fixed_arguments(callees(stmt)),
                            &mut used,
                        );
                    }
                    // A system call reads its number and that call's arguments; where the block
                    // does not set the number, the function passes on its own: every register.
                    if *kind == vlk_types::types::CallKind::Syscall && args.is_none() {
                        system_call_reads(
                            blocks,
                            block,
                            position,
                            &cfg.predecessors[index],
                            (isa, *called),
                            &mut used,
                        );
                    }
                    for (output, source) in stmt.preserved_output_sources() {
                        let dest = stmt.call_outputs()[output].dest;
                        if dest.index == source && dest.width == 64 {
                            continue;
                        }
                        used.insert(source);
                        if !written.contains(source) && dest.width > 32 {
                            wide_inputs.insert(source);
                        }
                    }
                }
                StmtKind::Unsupported { reads, .. } => used.extend(reads.iter().flatten()),
                _ => {}
            }
            if matches!(&stmt.kind, StmtKind::Ret { .. }) {
                for (register, precision) in returned {
                    used.insert(*register);
                    if !written.contains(*register) && *precision != Some(Precision::Single) {
                        wide_inputs.insert(*register);
                    }
                }
            }
            for register in used.drain() {
                if !written.contains(register) && !left_by_call {
                    inputs.insert(register);
                    read_at.entry(register).or_default().push((index, position));
                    // A write of the low bits keeps the rest without reading it.
                    let operands = match &stmt.kind {
                        StmtKind::Assign { dest, value, .. } => {
                            vec![assigned_source(value, dest.index)]
                        }
                        _ => stmt.operands().into_iter().collect(),
                    };
                    let handed = |value: &Expr| matches!(value, Expr::Reg { index, .. } if *index == register);
                    if operands.into_iter().any(|value| {
                        crate::ssa::read_for(value, register, u64::MAX)
                            .is_some_and(|read| read >> 32 != 0)
                            && !(handed(value) && takes_single(stmt, register))
                    }) {
                        if whole_copy(stmt).is_some() && float_arguments.contains(&register) {
                            copies.push((register, (index, position)));
                        } else {
                            wide_inputs.insert(register);
                        }
                    }
                }
            }
            written = written.union(writes[index][position]);
        }
    }
    for (register, copy) in copies {
        if !wide_inputs.contains(&register)
            && !(known_inputs
                && read_as_words(blocks, &cfg, &writes, convention, takes_single, copy))
        {
            wide_inputs.insert(register);
        }
    }

    RegisterInputs {
        inputs,
        read_at,
        incoming,
        wide_inputs,
        known_inputs,
    }
}

/// The registers `stmt` copies from and to where it copies a whole one.
fn whole_copy(stmt: &Stmt) -> Option<(RegisterIndex, RegisterIndex)> {
    match &stmt.kind {
        StmtKind::Assign {
            dest: vlk_ir::ir::RegRef { index, width: 64 },
            value:
                Expr::Reg {
                    index: source,
                    width: 64,
                },
            ..
        } => Some((*source, *index)),
        _ => None,
    }
}

/// Whether nothing reads more than the low 32 bits of what the copy at `start` sets, as of a
/// float that is kept in another register. `writes` are the registers each statement writes.
fn read_as_words(
    blocks: &[Block],
    cfg: &Cfg,
    writes: &[Vec<Registers>],
    convention: Convention,
    takes_single: &dyn Fn(&Stmt, RegisterIndex) -> bool,
    start: (usize, usize),
) -> bool {
    let mut entered = vec![Registers::default(); blocks.len()];
    let Some((_, copy)) =
        whole_copy(&blocks[start.0].stmts[start.1]).filter(|(_, copy)| *copy < Registers::LIMIT)
    else {
        return false;
    };
    let mut pending = vec![(start.0, start.1 + 1, Registers::from_iter([copy]))];
    while let Some((index, from, mut held)) = pending.pop() {
        let mut unwound = held;
        for (stmt, written) in blocks[index].stmts.iter().zip(&writes[index]).skip(from) {
            let mut copied = None;
            for register in held.iter() {
                match whole_copy(stmt) {
                    Some((source, dest)) if source == register => copied = Some(dest),
                    _ if reads_past_word(stmt, register, convention, takes_single) => return false,
                    _ => {}
                }
            }
            held = held.difference(*written);
            if let Some(copy) = copied {
                if copy >= Registers::LIMIT {
                    return false;
                }
                held.insert(copy);
            }
            unwound = unwound.union(held);
        }
        let branches = cfg.branches(index).iter().map(|next| (next, held));
        let pads = cfg.landing_pads(index).iter().map(|pad| (pad, unwound));
        for (next, held) in branches.chain(pads) {
            let known = entered[*next];
            entered[*next] = known.union(held);
            if entered[*next] != known {
                pending.push((*next, 0, entered[*next]));
            }
        }
    }
    true
}

/// Whether `stmt` may read more than the low 32 bits of `register`.
fn reads_past_word(
    stmt: &Stmt,
    register: RegisterIndex,
    convention: Convention,
    takes_single: &dyn Fn(&Stmt, RegisterIndex) -> bool,
) -> bool {
    match &stmt.kind {
        StmtKind::Unsupported { .. } => return true,
        StmtKind::Ret { .. } if convention.results().contains(&register) => return true,
        StmtKind::Call(call)
            if call.args.is_none() && call.convention.float_arguments().contains(&register) =>
        {
            return true;
        }
        _ => {}
    }
    let kept = |(output, source): (usize, RegisterIndex)| {
        let dest = stmt.call_outputs()[output].dest;
        source == register && dest.index != source && dest.width > 32
    };
    stmt.preserved_output_sources().into_iter().any(kept)
        || crate::ssa::needed_by(stmt, register) >> 32 != 0
            && !(stmt.operands().into_iter().all(|operand| {
                matches!(operand, Expr::Reg { .. })
                    || !vlk_ir::ir::visit::reads_register(operand, register)
            }) && takes_single(stmt, register))
}

/// Whether the convention is one of 64-bit Arm or RISC-V, whose results come back in the
/// registers of the first arguments.
pub(super) fn results_take_first_arguments(convention: Convention) -> bool {
    matches!(
        convention,
        Convention::Aapcs64
            | Convention::AppleArm64
            | Convention::WindowsArm64
            | Convention::Lp64
            | Convention::Ilp32
    )
}

/// Stands among the registers written for a call before: no convention whose results come
/// back in the registers of arguments has a register of this number.
const CALLED: RegisterIndex = Registers::LIMIT - 1;

fn call_writes(stmt: &Stmt, go: bool) -> Registers {
    // A compiler that knows the callee leaves arguments in the registers it keeps, also
    // those the convention lets it change. Go's does not.
    let mut written = Registers::default();
    let Some(Call { convention, .. }) = stmt.call() else {
        return written;
    };
    vlk_ir::ir::visit::for_each_write(stmt, |register| written.insert(register));
    if results_take_first_arguments(*convention) {
        written.insert(CALLED);
    }
    if go {
        let mut clobbered = convention.clobbered();
        for output in stmt.call_outputs() {
            clobbered.remove(output.register);
        }
        written = written.union(clobbered);
    }
    for (output, source) in stmt.preserved_output_sources() {
        let dest = stmt.call_outputs()[output].dest;
        if dest.index == source && dest.width == 64 {
            written.remove(source);
        }
    }
    written
}

/// The registers that hold no argument once `stmt` has run.
fn written_by(stmt: &Stmt, float_arguments: &[RegisterIndex], go: bool) -> Registers {
    match &stmt.kind {
        StmtKind::Call(_) => call_writes(stmt, go),
        // Unsupported instructions are mostly vector ones, which
        // may write any floating-point register.
        StmtKind::Unsupported { writes, .. } => {
            let fresh = |register: &&RegisterIndex| {
                vlk_ir::ir::visit::unsupported_reads(stmt, **register) == Some(false)
            };
            let named = writes.iter().flatten().filter(fresh);
            float_arguments.iter().chain(named).copied().collect()
        }
        _ => {
            let mut written = Registers::default();
            vlk_ir::ir::visit::for_each_write(stmt, |register| written.insert(register));
            written
        }
    }
}

/// The registers written on every path to a statement.
struct Writes<'a> {
    /// Those each statement of each block writes.
    writes: &'a [Vec<Registers>],
    /// Those a call may change: unwinding restores only the others.
    lost: Registers,
}

impl Forward for Writes<'_> {
    type State = Registers;

    fn step(&mut self, written: &mut Registers, at: Place, _: &Stmt) {
        *written = written.union(self.writes[at.block][at.position]);
    }

    fn join(&self, known: &mut Registers, other: &Registers, _: usize) -> bool {
        let both = known.intersection(*other);
        vlk_ir::ir::cfg::replace(known, both)
    }

    fn unwind(&mut self, written: &mut Registers, _: Place, _: &Stmt) {
        *written = written.union(self.lost);
    }
}

fn inherited_call_arguments(
    block: &Block,
    position: usize,
    called: Convention,
    through: Option<&Expr>,
    fixed: usize,
    used: &mut FxHashSet<RegisterIndex>,
) {
    let registers = called.arguments();
    let since = block.stmts[..position]
        .iter()
        .rposition(|earlier| matches!(&earlier.kind, StmtKind::Call(_)))
        .map_or(0, |call| call + 1);
    let mut set = Registers::default();
    let mut read = FxHashSet::default();
    for earlier in &block.stmts[since..position] {
        for operand in earlier.operands() {
            vlk_ir::ir::visit::collect_used(operand, &mut read);
        }
        for register in read.drain() {
            set.remove(register);
        }
        vlk_ir::ir::visit::for_each_write(earlier, |register| set.insert(register));
    }
    if let Some(through) = through {
        super::call_arguments::collect_used_by_target(through, &mut read);
        for register in read {
            set.remove(register);
        }
    }
    if let Some(last) = registers
        .iter()
        .rposition(|register| set.contains(*register))
    {
        used.extend(&registers[..last]);
    }
    used.extend(&registers[..fixed.min(registers.len())]);
}

fn system_call_reads(
    blocks: &[Block],
    block: &Block,
    position: usize,
    predecessors: &[usize],
    (isa, called): (Isa, Convention),
    used: &mut FxHashSet<RegisterIndex>,
) {
    let registers = called.arguments();
    // What the last of `stmts` that sets the register puts there, where that is a number.
    let last = |stmts: &[Stmt], register: RegisterIndex| {
        stmts.iter().rev().find_map(|earlier| match &earlier.kind {
            StmtKind::Assign { dest, value, .. } if dest.index == register => Some(match value {
                Expr::Const(number, _) => Some(*number),
                _ => None,
            }),
            _ => None,
        })
    };
    let before = &block.stmts[..position];
    let number = registers.first().and_then(|first| last(before, *first));
    let operation = registers.get(2).and_then(|register| {
        last(before, *register).unwrap_or_else(|| {
            // The operation may be set in the blocks before:
            // then all of them set it alike.
            let mut set = predecessors
                .iter()
                .map(|other| last(&blocks[*other].stmts, *register).flatten());
            let first = set.next()??;
            set.all(|other| other == Some(first)).then_some(first)
        })
    });
    match number {
        Some(Some(number)) => used.extend(
            crate::lift::system_calls::system_call_arguments(isa, called, number, operation)
                .into_iter()
                .flatten(),
        ),
        Some(None) => {}
        None if registers.first().is_some_and(|first| {
            blocks
                .iter()
                .flat_map(|block| &block.stmts)
                .any(|other| matches!(&other.kind, StmtKind::Assign { dest, .. } if dest.index == *first))
        }) => {}
        None => used.extend(registers),
    }
}

/// A parameter handed on unchanged where a callee takes a pointer is one.
/// `pointers` gives which argument positions of a callee are pointers.
pub fn hand_on_pointers(
    blocks: &[Block],
    isa: Isa,
    params: &mut [Param],
    pointers: &dyn Fn(u64) -> u32,
) {
    let handed = handed_on(blocks, isa, params, pointers);
    for param in params {
        if handed.iter().any(|handed| handed.param == param.index) && may_be_pointer(param, isa) {
            param.ty = CType::pointer_to(CType::Void);
        }
    }
}

/// Whether nothing but what it is handed on to can tell that `param` is a pointer.
fn may_be_pointer(param: &Param, isa: Isa) -> bool {
    let bits = u32::from(vlk_arch::arch::pointer_bits(isa));
    !param.ty.is_pointer() && param.ty.integer().is_some_and(|(held, _)| held == bits)
}

/// Whether `param` points at bytes that may be text.
fn may_be_text(param: &Param) -> bool {
    param.ty == CType::pointer_to(CType::int(1, false))
        || param.ty == CType::pointer_to(CType::Void)
}

/// A byte or untyped pointer argument handed on where a callee reads a C string
/// points at characters; the callee may write through it.
pub fn hand_on_strings(
    blocks: &[Block],
    isa: Isa,
    params: &mut [Param],
    strings: &dyn Fn(u64) -> u32,
) {
    if !params.iter().any(may_be_text) {
        return;
    }
    let handed = handed_on(blocks, isa, params, strings);
    for param in params {
        if handed.iter().any(|handed| handed.param == param.index) && may_be_text(param) {
            param.ty = CType::pointer_to(CType::Named("char".to_owned()));
        }
    }
}

/// Whether a type points at characters.
pub fn reads_string(ty: &CType) -> bool {
    matches!(ty, CType::Pointer(target)
        if target.is_plain_char())
}

/// An argument of a call that is a parameter of the caller, unchanged.
pub struct HandedOn {
    pub param: RegisterIndex,
    pub callee: u64,
    pub position: usize,
}

/// The parameters handed on that only who takes them may tell to be pointers or text.
pub fn handed_on_untyped(
    blocks: &[Block],
    isa: Isa,
    params: &[Param],
    positions: &dyn Fn(u64) -> u32,
) -> Vec<HandedOn> {
    let untyped = |param: &&Param| may_be_pointer(param, isa) || may_be_text(param);
    let untyped: Vec<Param> = params.iter().filter(untyped).cloned().collect();
    handed_on(blocks, isa, &untyped, positions)
}

/// The arguments handed on at the positions `bits_of` gives for each callee.
fn handed_on(
    blocks: &[Block],
    isa: Isa,
    params: &[Param],
    bits_of: &dyn Fn(u64) -> u32,
) -> Vec<HandedOn> {
    let mut handed = Vec::new();
    let takes = |stmt: &Stmt| {
        let target = stmt.call().and_then(|call| call.target);
        target.is_some_and(|target| bits_of(target) != 0)
    };
    if params.is_empty() || !blocks.iter().flat_map(|block| &block.stmts).any(takes) {
        return handed;
    }
    let mut definitions: FxHashMap<RegisterIndex, usize> = FxHashMap::default();
    for stmt in blocks.iter().flat_map(|block| &block.stmts) {
        vlk_ir::ir::visit::for_each_write(stmt, |register| {
            *definitions.entry(register).or_default() += 1;
        });
    }
    let entry: Held = params
        .iter()
        .map(|param| (param.index, param.index))
        .collect();
    let mut origins = Origins {
        global: entry
            .iter()
            .filter(|(register, _)| !definitions.contains_key(register))
            .collect(),
        entry,
        slots: FxHashMap::default(),
        definitions,
        sp: vlk_arch::arch::stack_pointer(isa),
        pointer: vlk_arch::arch::pointer_bytes(isa),
        exact: true,
    };
    let entry = origins.settle(blocks, &vlk_ir::ir::cfg::Cfg::normal(blocks));
    origins.visit(blocks, &entry, &mut |_, _, stmt, origin| {
        let Some(Call {
            target: Some(target),
            args,
            convention,
            ..
        }) = stmt.call()
        else {
            return;
        };
        let bits = bits_of(*target);
        if bits == 0 {
            return;
        }
        let arguments: Vec<Expr> = match args {
            Some(args) => args.clone(),
            None => convention
                .arguments()
                .iter()
                .map(|register| Expr::reg(*register, 64))
                .collect(),
        };
        for (position, arg) in arguments.iter().enumerate().take(32) {
            if bits & 1 << position == 0 {
                continue;
            }
            let param = match register_of(unwrapped(arg, origins.pointer)) {
                Some(index) => origin.get(index),
                None => origins.held_in_slot(arg),
            };
            handed.extend(param.filter(|param| *param != DATUM).map(|param| HandedOn {
                param,
                callee: *target,
                position,
            }));
        }
    });
    handed
}

fn prototype_types(
    blocks: &[Block],
    (origins, entry): (&Origins, &[Option<Held>]),
    callees: CalleePrototypeLookup<'_>,
) -> FxHashMap<RegisterIndex, CType> {
    let mut offered: FxHashMap<RegisterIndex, CType> = FxHashMap::default();
    origins.visit(blocks, entry, &mut |_, _, stmt, origin| {
        let Some(Call {
            args, convention, ..
        }) = stmt.call()
        else {
            return;
        };
        let Some(prototype) = callees(stmt) else {
            return;
        };
        // A variadic call's arguments are counted later; its fixed ones are
        // in the first argument registers.
        let passed: Vec<(RegisterIndex, &CType)> = match args {
            Some(args) => args
                .iter()
                .zip(prototype.passed_params())
                .filter_map(|(arg, ty)| match arg {
                    Expr::Reg { index, .. } if !ty.is_sse_float() => Some((*index, ty)),
                    _ => None,
                })
                .collect(),
            None => convention
                .arguments()
                .iter()
                .copied()
                .zip(prototype.integer_params())
                .collect(),
        };
        for (register, ty) in passed {
            let Some(param) = origin.get(register) else {
                continue;
            };
            let ty = match offered.remove(&param) {
                Some(first) => preferred(first, ty),
                None => ty.clone(),
            };
            offered.insert(param, ty);
        }
    });
    offered
}

/// What an integer argument register holds before its uses say more: a word
/// on a machine whose registers are 32 bits wide, where a wider value takes a
/// pair.
fn register_word(isa: Isa) -> CType {
    if vlk_arch::arch::register_pairs(isa) {
        CType::U32
    } else {
        CType::U64
    }
}

fn expression_type(expr: &Expr) -> CType {
    match expr {
        Expr::SignExtend { width, .. } => CType::int(*width, true),
        Expr::Load { width, signed, .. } => CType::int(*width, *signed),
        Expr::Bin {
            op: vlk_ir::ir::BinOp::And,
            lhs,
            ..
        } => expression_type(lhs),
        Expr::Select(select) => expression_type(&select.then),
        _ => CType::U64,
    }
}

/// The register `expr` counts from, and how far past it. One added to the address of a
/// datum is an index.
fn split_address(expr: &Expr) -> Option<(RegisterIndex, u64)> {
    if matches!(expr, Expr::Bin { rhs, .. } if rhs.is_address()) {
        return None;
    }
    match vlk_ir::ir::memory::split_offset(expr) {
        (Expr::Reg { index, .. }, offset) => Some((*index, offset as u64)),
        (base, offset) if !std::ptr::eq(base, expr) => {
            let (register, inner) = split_address(base)?;
            Some((register, inner.wrapping_add_signed(offset)))
        }
        _ => None,
    }
}

type FoundOrigins = (Held, FxHashMap<Expr, Option<RegisterIndex>>);

/// The argument each register holds.
type Held = super::sorted::Sorted<RegisterIndex, RegisterIndex>;

/// A visit of the statement at a block and position with the origins
/// before it.
type OriginVisit<'a> = dyn FnMut(usize, usize, &Stmt, &Held) + 'a;

/// Whether `key` has lost the argument it held for the second time, now or
/// in an earlier round.
fn lost_twice<K: Clone + Eq + std::hash::Hash>(
    lost: &mut FxHashMap<K, bool>,
    key: &K,
    before: Option<RegisterIndex>,
    now: Option<RegisterIndex>,
) -> bool {
    if before.is_some() && now != before {
        lost.entry(key.clone())
            .and_modify(|twice| *twice = true)
            .or_insert(false);
    }
    lost.get(key) == Some(&true)
}

/// What stands for an argument in the origins where a register holds the address of a datum,
/// or a number of bytes past it.
const DATUM: RegisterIndex = RegisterIndex::MAX;

struct Origins {
    sp: RegisterIndex,
    /// The bytes of a pointer.
    pointer: u8,
    entry: Held,
    global: Held,
    slots: FxHashMap<Expr, RegisterIndex>,
    /// How often each register is written; a call counts twice.
    definitions: FxHashMap<RegisterIndex, usize>,
    /// Only copies of an argument hold it, not values offset from it.
    exact: bool,
}

impl Origins {
    /// Walks until the origins agree with what a walk finds, and gives them on entry to
    /// each block.
    ///
    /// A walk finds no less from more, so walks that start from nothing only
    /// add. From the slots of [`saved`](Self::saved) they need not go one way: two
    /// slots stored from each other can lose and regain their argument in
    /// turn. What loses it twice stays without, which bounds the changes.
    fn settle(&mut self, blocks: &[Block], cfg: &vlk_ir::ir::cfg::Cfg) -> Vec<Option<Held>> {
        let mut lost_registers = FxHashMap::default();
        let mut lost_slots = FxHashMap::default();
        loop {
            let entry = self.entries(blocks, cfg);
            let (mut global, slots) = self.walk(blocks, &entry);
            global.retain(|register, held| {
                let before = self.global.get(register);
                !lost_twice(&mut lost_registers, &register, before, Some(held))
            });
            let slots = slots
                .into_iter()
                .filter_map(|(slot, held)| {
                    let before = self.slots.get(&slot).copied();
                    let lost = lost_twice(&mut lost_slots, &slot, before, held);
                    Some((slot, held.filter(|_| !lost)?))
                })
                .collect();
            if global == self.global && slots == self.slots {
                return entry;
            }
            self.global = global;
            self.slots = slots;
        }
    }

    /// The slots some way through the function stores an argument in, with that argument:
    /// a guess that lets a register saved and loaded anew within a loop, or a pointer
    /// moved on in its slot, keep its argument where every store agrees.
    fn saved(
        &self,
        blocks: &[Block],
        cfg: &vlk_ir::ir::cfg::Cfg,
    ) -> FxHashMap<Expr, RegisterIndex> {
        let mut saved = FxHashMap::default();
        self.visit_on_some_way(blocks, cfg, &mut |_, _, stmt, origin| {
            if let StmtKind::Store {
                addr, value, width, ..
            } = &stmt.kind
                && *width == self.pointer
                && let Some(index) = register_of(unwrapped(value, self.pointer))
                && let Some(param) = origin.get(index)
            {
                saved.entry(addr.clone()).or_insert(param);
            }
        });
        saved
    }

    /// Visits each statement with an argument each register holds on some way there.
    fn visit_on_some_way(
        &self,
        blocks: &[Block],
        cfg: &vlk_ir::ir::cfg::Cfg,
        visit: &mut OriginVisit<'_>,
    ) {
        let mut analysis = vlk_ir::ir::cfg::analysis(
            |origin: &mut Held, _, stmt| self.step(stmt, origin, None),
            |known: &mut Held, other: &Held| {
                let mut changed = false;
                for (register, param) in other.iter() {
                    if known.get(register).is_none() {
                        known.insert(register, param);
                        changed = true;
                    }
                }
                changed
            },
        );
        let entry = vlk_ir::ir::cfg::forward(&mut analysis, blocks, cfg, [(0, self.entry.clone())]);
        vlk_ir::ir::cfg::visit(&mut analysis, blocks, &entry, |origin, at, stmt| {
            visit(at.block, at.position, stmt, origin)
        });
    }

    /// Visits each statement with its origins, without collecting what
    /// spills hold.
    fn visit(&self, blocks: &[Block], entry: &[Option<Held>], visit: &mut OriginVisit<'_>) {
        let mut analysis = vlk_ir::ir::cfg::analysis(
            |origin: &mut Held, _, stmt| self.step(stmt, origin, None),
            Held::agree,
        );
        vlk_ir::ir::cfg::visit(&mut analysis, blocks, entry, |origin, at, stmt| {
            visit(at.block, at.position, stmt, origin)
        });
    }

    /// The origins on entry to each block the entry reaches.
    fn entries(&self, blocks: &[Block], cfg: &vlk_ir::ir::cfg::Cfg) -> Vec<Option<Held>> {
        if blocks.is_empty() {
            return Vec::new();
        }
        let mut start = self.global.clone();
        start.extend(self.entry.iter());
        vlk_ir::ir::cfg::forward(
            &mut vlk_ir::ir::cfg::analysis(
                |origin: &mut Held, _, stmt| self.step(stmt, origin, None),
                Held::agree,
            ),
            blocks,
            cfg,
            [(0, start)],
        )
    }

    /// What a walk from `entry` finds.
    fn walk(&self, blocks: &[Block], entry: &[Option<Held>]) -> FoundOrigins {
        let mut found = (self.global.clone(), FxHashMap::default());
        let mut analysis = vlk_ir::ir::cfg::analysis(
            |origin: &mut Held, _, stmt| {
                self.step(stmt, origin, Some(&mut found));
            },
            Held::agree,
        );
        vlk_ir::ir::cfg::visit(&mut analysis, blocks, entry, |_, _, _| {});
        drop(analysis);
        // An instruction that writes memory where no store shows it leaves
        // only the private slots of a fixed frame as they were stored.
        if blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .any(|stmt| stmt.machine_access() != vlk_ir::ir::MachineAccess::None)
        {
            if !crate::passes::memory::fixed_private_frame_blocks(blocks, self.sp) {
                found.1.clear();
            } else {
                let private: FxHashSet<_> = blocks
                    .iter()
                    .flat_map(|block| &block.stmts)
                    .filter_map(|stmt| match &stmt.kind {
                        StmtKind::Store { addr, width, .. }
                            if crate::passes::memory::private_address(addr, *width, self.sp) =>
                        {
                            Some(addr)
                        }
                        _ => None,
                    })
                    .collect();
                found.1.retain(|slot, _| private.contains(slot));
            }
        }
        found
    }

    /// The argument a frame slot holds only, read whole by `expr`.
    fn held_in_slot(&self, expr: &Expr) -> Option<RegisterIndex> {
        match expr {
            Expr::Load { addr, width, .. } if *width == self.pointer => {
                self.slots.get(addr.as_ref()).copied()
            }
            _ => None,
        }
    }

    /// Whether `expr` adds to the address of a datum a register holds, which makes what it
    /// adds an index.
    fn counts_from_table(&self, expr: &Expr, origin: &Held) -> bool {
        match unwrapped(expr, self.pointer) {
            Expr::Bin {
                op: vlk_ir::ir::BinOp::Add,
                lhs,
                rhs,
                ..
            } if matches!(rhs.as_ref(), Expr::Const(..)) => self.counts_from_table(lhs, origin),
            Expr::Bin {
                op: vlk_ir::ir::BinOp::Add,
                lhs,
                rhs,
                ..
            } => [lhs, rhs].into_iter().any(|side| {
                base_register(side, self.pointer)
                    .is_some_and(|register| origin.get(register) == Some(DATUM))
                    || self.counts_from_table(side, origin)
            }),
            _ => false,
        }
    }

    /// The argument a frame slot holds only, read whole by `expr` plus
    /// constant offsets.
    fn slot_origin(&self, expr: &Expr) -> Option<RegisterIndex> {
        match unwrapped(expr, self.pointer) {
            load @ Expr::Load { .. } => self.held_in_slot(load),
            Expr::Bin {
                op: vlk_ir::ir::BinOp::Add | vlk_ir::ir::BinOp::Sub,
                lhs,
                rhs,
                ..
            } if matches!(rhs.as_ref(), Expr::Const(..)) && !rhs.is_address() => {
                self.slot_origin(lhs)
            }
            _ => None,
        }
    }

    fn step(&self, stmt: &Stmt, origin: &mut Held, found: Option<&mut FoundOrigins>) {
        match &stmt.kind {
            StmtKind::Store {
                addr, value, width, ..
            } if *width == self.pointer => {
                if let Some((_, slots)) = found {
                    let from = match value {
                        _ if let Some(index) = register_of(unwrapped(value, self.pointer)) => {
                            origin.get(index)
                        }
                        _ if self.exact => None,
                        // The pointer the slot holds, moved on in it, as
                        // `p++` in memory.
                        Expr::Bin {
                            op: vlk_ir::ir::BinOp::Add | vlk_ir::ir::BinOp::Sub,
                            lhs,
                            rhs,
                            ..
                        } if matches!(rhs.as_ref(), Expr::Const(..))
                            && matches!(lhs.as_ref(), Expr::Load { addr: held, width, .. }
                                if **held == *addr && *width == self.pointer) =>
                        {
                            self.slots.get(addr).copied()
                        }
                        _ => None,
                    };
                    let slot = slots.entry(addr.clone()).or_insert(from);
                    if *slot != from {
                        *slot = None;
                    }
                }
            }
            StmtKind::Assign { dest, value, .. } => {
                let source = match value {
                    Expr::Load { .. } => self.held_in_slot(value),
                    _ if value.is_address() => Some(DATUM),
                    _ if self.exact => copy_origin(value, origin),
                    _ => base_origin(value, origin, self),
                };
                match source {
                    Some(source) => {
                        origin.insert(dest.index, source);
                        if let Some((global, _)) = found
                            && self.definitions.get(&dest.index) == Some(&1)
                        {
                            global.insert(dest.index, source);
                        }
                    }
                    None => {
                        origin.remove(dest.index);
                    }
                }
            }
            StmtKind::Machine { outputs, .. } => {
                for output in outputs {
                    origin.remove(output.index);
                }
            }
            StmtKind::Call(_) => {
                let preserved: Vec<_> = stmt
                    .preserved_output_sources()
                    .filter_map(|(output, source)| {
                        let dest = stmt.call_outputs()[output].dest;
                        if dest.width != 64 {
                            return None;
                        }
                        origin.get(source).map(|source| (dest.index, source))
                    })
                    .collect();
                origin.retain(|register, _| {
                    !vlk_ir::ir::visit::statement_writes_register(stmt, register)
                });
                origin.extend(preserved);
            }
            _ => {}
        }
    }
}

fn integer_loads<'e>(expr: &'e Expr, out: &mut Vec<(&'e Expr, u8)>) {
    match expr {
        Expr::Load { addr, width, .. } => out.push((addr.as_ref(), *width)),
        Expr::Apply { .. } => {}
        other => {
            for child in vlk_ir::ir::visit::children(other) {
                integer_loads(child, out);
            }
        }
    }
}

/// The loads that are arguments of an operation in `expr`, with that operation.
fn operation_loads<'e>(expr: &'e Expr, out: &mut Vec<(Operation, &'e Expr, u8)>) {
    if let Expr::Apply { op, args } = expr {
        out.extend(args.iter().filter_map(|arg| match arg {
            Expr::Load { addr, width, .. } => Some((*op, addr.as_ref(), *width)),
            _ => None,
        }));
    }
    for child in vlk_ir::ir::visit::children(expr) {
        operation_loads(child, out);
    }
}

fn copy_origin(expr: &Expr, origin: &Held) -> Option<RegisterIndex> {
    origin.get(register_of(vlk_ir::ir::visit::low_word(expr))?)
}

fn register_of(expr: &Expr) -> Option<RegisterIndex> {
    match expr {
        Expr::Reg { index, .. } => Some(*index),
        _ => None,
    }
}

fn base_origin(expr: &Expr, origin: &Held, origins: &Origins) -> Option<RegisterIndex> {
    match unwrapped(expr, origins.pointer) {
        Expr::Select(select) => base_origin(&select.then, origin, origins)
            .filter(|param| base_origin(&select.els, origin, origins) == Some(*param)),
        expr if origins.counts_from_table(expr, origin) => None,
        expr => base_register(expr, origins.pointer).and_then(|index| origin.get(index)),
    }
}

/// How an operation reads its arguments: as floats (`None`), or as lanes
/// of some bytes.
fn vector_operand_type(op: Operation) -> Option<Option<u8>> {
    match op {
        Operation::Lanes(_, bits)
        | Operation::InterleaveLow(bits)
        | Operation::InterleaveHigh(bits)
        | Operation::Widen { bits, .. }
        | Operation::Narrow(bits)
        | Operation::SignBits(bits)
        | Operation::SumLanes(bits)
        | Operation::SumLanesLong { bits, .. }
        | Operation::Pack { from: bits, .. }
        | Operation::Permute { bits, .. }
        | Operation::CompareStrings(StringsCompared { bits, .. }) => Some(Some(bits / 8)),
        Operation::MultiplyAddPairs => Some(Some(2)),
        Operation::Sha1 { .. } | Operation::Sha256 { .. } => Some(Some(4)),
        Operation::SumAbsoluteDifferences | Operation::Lookup { .. } | Operation::Aes { .. } => {
            Some(Some(1))
        }
        _ if op.argument_precision().is_some() => Some(None),
        _ => None,
    }
}

fn vector_operands(expr: &Expr, out: &mut FxHashMap<RegisterIndex, Option<u8>>) {
    if let Expr::Apply { op, args } = expr
        && let Some(held) = vector_operand_type(*op)
    {
        for arg in args {
            let register = match arg {
                Expr::Reg { index, .. } => Some(*index),
                Expr::Bin {
                    op: vlk_ir::ir::BinOp::And,
                    lhs,
                    ..
                } => match lhs.as_ref() {
                    Expr::Reg { index, .. } => Some(*index),
                    _ => None,
                },
                _ => None,
            };
            if let Some(register) = register {
                out.entry(register).or_insert(held);
            }
        }
    }
    for child in vlk_ir::ir::visit::children(expr) {
        vector_operands(child, out);
    }
}

fn base_register(expr: &Expr, pointer: u8) -> Option<RegisterIndex> {
    match unwrapped(expr, pointer) {
        Expr::Reg { index, .. } => Some(*index),
        Expr::Bin {
            op: vlk_ir::ir::BinOp::Add | vlk_ir::ir::BinOp::Sub,
            lhs,
            rhs,
            ..
        } if !rhs.is_address() => base_register(lhs, pointer),
        _ => None,
    }
}

fn load_of(expr: &Expr) -> Option<(&Expr, u8)> {
    match expr {
        Expr::Load { addr, width, .. } => Some((addr.as_ref(), *width)),
        Expr::SignExtend { value, .. } => load_of(value),
        Expr::Bin {
            op: vlk_ir::ir::BinOp::And,
            lhs,
            ..
        } => load_of(lhs),
        _ => None,
    }
}

#[cfg(test)]
mod tests;
