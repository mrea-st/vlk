//! A stack pair is joined only where at every observed call it holds the unmodified low
//! and high words of one 8-byte object. A callee merely leaving the high result register
//! defined at its return is no evidence of a second result word.

use std::sync::Arc;
use vlk_arch::arch::RegisterIndex;

use rustc_hash::{FxHashMap, FxHashSet};

use crate::analysis::results::reaches;
use vlk_base::target::Isa;
use vlk_ir::ir::cfg::Cfg;
use vlk_ir::ir::frame::{Frame, Rules};
use vlk_ir::ir::{BinOp, Call, Expr, Stmt, StmtKind};
use vlk_program::program::pairs32::{CallEvidence, Calls};
use vlk_program::program::{Program, Summary};
use vlk_types::types::Convention;

use crate::analysis::lifted::lift_unpaired;

#[derive(Clone, Copy, Debug, Default)]
pub(super) struct Evidence {
    pub pairs: u64,
    pub high_result: bool,
    /// The singles s0 to s7 that code after a call reads, alone and as
    /// halves of a double register, one bit each.
    pub float_singles: u8,
    pub float_doubles: u8,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(super) enum Address {
    Frame(i64),
    Absolute(u64),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Object {
    Memory(Address, usize),
    Load(usize),
    Input(RegisterIndex),
    Result(u64, usize),
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Value {
    #[default]
    Unknown,
    Constant(u64),
    Frame(i64),
    Whole(Object),
    Word(Object, bool),
}

#[derive(Clone, Default)]
struct State {
    registers: FxHashMap<RegisterIndex, Value>,
    stack: FxHashMap<i64, Value>,
    objects: FxHashMap<Address, usize>,
    epoch: usize,
    serial: usize,
    high_first: bool,
}

impl State {
    fn register(&self, register: RegisterIndex) -> Value {
        self.registers.get(&register).copied().unwrap_or_default()
    }

    fn load(&self, address: Value, width: u8) -> Value {
        let location = match address {
            Value::Frame(offset) => Address::Frame(offset),
            Value::Constant(address) => Address::Absolute(address),
            _ => return Value::Unknown,
        };
        if width == 4 {
            for high in [false, true] {
                let base = match location {
                    Address::Frame(offset) => offset
                        .checked_sub(if high { 4 } else { 0 })
                        .map(Address::Frame),
                    Address::Absolute(address) => address
                        .checked_sub(if high { 4 } else { 0 })
                        .map(Address::Absolute),
                };
                if let Some(base) = base
                    && let Some(version) = self.objects.get(&base)
                {
                    return Value::Word(Object::Memory(base, *version), high != self.high_first);
                }
            }
            if let Address::Frame(offset) = location {
                return self.stack.get(&offset).copied().unwrap_or_default();
            }
        }
        Value::Unknown
    }

    fn eval(&self, expr: &Expr, results: &mut FxHashSet<u64>) -> Value {
        match expr {
            Expr::Const(value, _) => Value::Constant(*value),
            Expr::Reg { index, .. } => self.register(*index),
            Expr::Load { addr, width, .. } => {
                let address = self.eval(addr, results);
                use_result(address, self.high_first, results);
                if *width == 8 {
                    return Value::Whole(Object::Load(self.serial));
                }
                self.load(address, *width)
            }
            Expr::Bin { op, lhs, rhs, .. } => {
                let left = self.eval(lhs, results);
                let right = self.eval(rhs, results);
                match (op, left, right) {
                    (BinOp::And, Value::Whole(object), Value::Constant(0xffff_ffff)) => {
                        return Value::Word(object, false);
                    }
                    (BinOp::Shr, Value::Whole(object), Value::Constant(32)) => {
                        return Value::Word(object, true);
                    }
                    (
                        BinOp::And,
                        value @ (Value::Word(..) | Value::Frame(..)),
                        Value::Constant(0xffff_ffff),
                    ) => return value,
                    (BinOp::Add, Value::Frame(offset), Value::Constant(delta)) => {
                        return offset
                            .checked_add(delta as i64)
                            .map_or(Value::Unknown, Value::Frame);
                    }
                    (BinOp::Sub, Value::Frame(offset), Value::Constant(delta)) => {
                        return offset
                            .checked_sub(delta as i64)
                            .map_or(Value::Unknown, Value::Frame);
                    }
                    (_, Value::Constant(a), Value::Constant(b)) => {
                        return match op {
                            BinOp::Add => Value::Constant(a.wrapping_add(b)),
                            BinOp::Sub => Value::Constant(a.wrapping_sub(b)),
                            BinOp::And => Value::Constant(a & b),
                            _ => Value::Unknown,
                        };
                    }
                    _ => {}
                }
                use_result(left, self.high_first, results);
                use_result(right, self.high_first, results);
                Value::Unknown
            }
            Expr::SignExtend { value, .. } => {
                let value = self.eval(value, results);
                use_result(value, self.high_first, results);
                Value::Unknown
            }
            _ => {
                for child in vlk_ir::ir::visit::children(expr) {
                    let value = self.eval(child, results);
                    use_result(value, self.high_first, results);
                }
                Value::Unknown
            }
        }
    }

    fn store(&mut self, address: Value, value: Value, width: u8) {
        // A write invalidates snapshots of typed objects, including writes through unknown pointers.
        self.epoch += 1;
        for (object, version) in &mut self.objects {
            let overlap = match (*object, address) {
                (Address::Frame(base), Value::Frame(offset)) => {
                    base.checked_add(8).is_none_or(|end| offset < end)
                        && offset
                            .checked_add(i64::from(width))
                            .is_none_or(|end| base < end)
                }
                (Address::Absolute(base), Value::Constant(offset)) => {
                    base.checked_add(8).is_none_or(|end| offset < end)
                        && offset
                            .checked_add(u64::from(width))
                            .is_none_or(|end| base < end)
                }
                (_, Value::Unknown | Value::Word(..) | Value::Whole(..)) => true,
                _ => false,
            };
            if overlap {
                *version = self.epoch;
            }
        }
        let Value::Frame(offset) = address else {
            self.stack.clear();
            return;
        };
        let Some(end) = offset.checked_add(i64::from(width)) else {
            self.stack.clear();
            return;
        };
        self.stack.retain(|slot, _| {
            *slot >= end || slot.checked_add(4).is_some_and(|last| last <= offset)
        });
        if width == 4 {
            let value = match value {
                Value::Whole(object) => Value::Word(object, false),
                value => value,
            };
            self.stack.insert(offset, value);
        } else if width == 8
            && let Value::Whole(object) = value
        {
            self.stack
                .insert(offset, Value::Word(object, self.high_first));
            if let Some(second) = offset.checked_add(4) {
                self.stack
                    .insert(second, Value::Word(object, !self.high_first));
            }
        }
    }

    fn clobber(&mut self, convention: Convention) {
        for register in convention.clobbered() {
            self.registers.remove(&register);
        }
        self.epoch += 1;
        for version in self.objects.values_mut() {
            *version = self.epoch;
        }
        self.stack.clear();
    }
}

/// Records a read of the word of a call's result held in the second result
/// register, which a 32-bit result leaves alone.
fn use_result(value: Value, high_first: bool, results: &mut FxHashSet<u64>) {
    if let Value::Word(Object::Result(target, _), high) = value
        && high != high_first
    {
        results.insert(target);
    }
}

fn pair(low: Value, high: Value) -> Option<Object> {
    match (low, high) {
        (Value::Word(a, false), Value::Word(b, true)) if a == b => Some(a),
        _ => None,
    }
}

pub(super) fn evidence(program: &Program, target: u64, depth: u8) -> Evidence {
    let Some(observed) = collect(program, target) else {
        return Evidence::default();
    };
    let mut pairs = observed.pairs;
    let sources_by_word = observed.sources.iter().enumerate();
    for (word, sources) in sources_by_word {
        if pairs & (1 << word) == 0 {
            continue;
        }
        for source in sources {
            let abi = crate::conventions::runtime::float_abi_at(program.image(), *source);
            let ret = match super::declared_types(program, *source) {
                Some((_, ret)) => Some(ret),
                None if depth > 0 && *source != target => {
                    super::inference::declaration(program, *source, depth - 1)
                        .and_then(|declaration| declaration.ret)
                }
                None => None,
            };
            if !ret.is_some_and(|ret| {
                crate::conventions::words::wide(&crate::conventions::words::passed_as(&ret, abi))
            }) {
                pairs &= !(1 << word);
                break;
            }
        }
    }
    let floats = &observed.floats;
    let (mut float_singles, mut float_doubles) = (floats.singles, floats.doubles);
    if depth > 0 {
        // A call that takes them, and a caller that returns them, reads
        // those its declaration says it takes or returns.
        for (other, left, returned) in floats
            .passed
            .iter()
            .map(|(other, left)| (other, left, false))
            .chain(
                floats
                    .returned
                    .iter()
                    .map(|(other, left)| (other, left, true)),
            )
        {
            if *other == target {
                continue;
            }
            let (singles, doubles) = float_registers(program, *other, returned, depth - 1);
            float_singles |= singles & left;
            float_doubles |= doubles & left;
        }
    }
    Evidence {
        pairs,
        high_result: observed.high_result,
        float_singles,
        float_doubles,
    }
}

/// Whether code reads the second result word of a call of `target`, which
/// `caller` calls: the callers of an address that is no function are not
/// listed.
pub(super) fn reads_high_result(program: &Program, caller: u64, target: u64) -> bool {
    collect(program, target).is_some_and(|observed| observed.high_result) || {
        let calls = calls(program, caller);
        calls.high_results.contains(&target)
            || calls.returned.contains(&target) && high_result(program, caller)
    }
}

/// Whether a caller of `target` uses its result for anything but its own, and so tells how
/// many words it reads.
pub(super) fn tell(program: &Program, target: u64) -> bool {
    crate::lift::transfers::callers(program, target)
        .iter()
        .any(|caller| {
            let calls = calls(program, *caller);
            calls.results.contains(&target) && !calls.handed_on.contains(&target)
        })
}

/// The singles s0 to s7 that the function at `address` takes its
/// arguments in, or with `result` returns its result in: alone, and as
/// halves of double registers.
fn float_registers(program: &Program, address: u64, result: bool, depth: u8) -> (u8, u8) {
    let image = program.image();
    let declaration = match super::declared_types(program, address) {
        Some((params, ret)) => Some(vlk_program::program::pairs32::Declaration {
            params,
            ret: Some(ret),
            homogeneous: None,
            list: false,
        }),
        None => super::inference::declaration(program, address, depth),
    };
    let Some(declaration) = declaration else {
        return (0, 0);
    };
    let abi = crate::conventions::runtime::float_abi_at(image, address);
    let mut found = (0u8, 0u8);
    let mut add = |first: u8, double: bool| {
        if first < 8 {
            if double {
                found.1 |= 3 << first;
            } else {
                found.0 |= 1 << first;
            }
        }
    };
    if result {
        if let Some((precision, count)) = declaration.homogeneous {
            let double = precision == vlk_types::types::Precision::Double;
            for member in 0..count {
                add(if double { member * 2 } else { member }, double);
            }
        } else if let Some(precision) = declaration.ret.as_ref().and_then(|ret| {
            crate::conventions::words::float_register(
                image.isa,
                &crate::conventions::words::passed_as(ret, abi),
            )
        }) {
            add(0, precision == vlk_types::types::Precision::Double);
        }
    } else if let Some(locations) = crate::conventions::words::locations(
        image.isa,
        crate::lift::convention_of(program, address),
        abi,
        &declaration.params,
        None,
    ) {
        for (location, pair) in locations {
            if let crate::conventions::words::Location::Float(first) = location {
                add(first, pair);
            }
        }
    }
    found
}

/// What a function begins with: the stack pointer at its frame, and the
/// 64-bit objects the debug information or the declared parameters place
/// in registers, in the frame or at fixed addresses.
fn entry_state(program: &Program, function: &vlk_loader::loader::Function) -> State {
    let image = program.image();
    let high_first = crate::conventions::words::high_first(image);
    let mut entry = State {
        high_first,
        ..State::default()
    };
    entry
        .registers
        .insert(vlk_arch::arch::stack_pointer(image.isa), Value::Frame(0));
    if let Some(types) = vlk_loader::loader::dwarf::function_types(image, function.addr) {
        for (address, ty, size) in &vlk_loader::loader::dwarf::unit_types(image, &types).globals {
            if *size == 8 && crate::conventions::words::wide(ty) {
                entry.objects.insert(Address::Absolute(*address), 0);
            }
        }
        for local in &types.locals {
            if local.size == 8 && crate::conventions::words::wide(&local.ty) {
                entry.objects.insert(Address::Frame(local.slot), 0);
            }
        }
    }
    if let Some((params, _)) = super::declared_types(program, function.addr)
        && let convention = crate::lift::convention_of(program, function.addr)
        && convention.splits_wide_arguments()
        && let Some(locations) = super::call_locations(
            program,
            Some(function.addr),
            convention,
            crate::conventions::runtime::float_abi_at(image, function.addr),
            &params,
        )
    {
        for (location, wide) in locations {
            if !wide {
                continue;
            }
            match location {
                crate::conventions::words::Location::Register(register) => {
                    entry
                        .registers
                        .insert(register, Value::Word(Object::Input(register), high_first));
                    entry.registers.insert(
                        convention.register_after(register),
                        Value::Word(Object::Input(register), !high_first),
                    );
                }
                crate::conventions::words::Location::Stack(offset) => {
                    entry.objects.insert(Address::Frame(offset), 0);
                }
                crate::conventions::words::Location::Split(..)
                | crate::conventions::words::Location::Float(_)
                | crate::conventions::words::Location::Whole(_) => {}
            }
        }
    }
    entry
}

/// The argument words of a call that begin a 64-bit value, one bit for
/// each, and for those that are another call's result the word and that
/// call.
fn argument_pairs(
    image: &vlk_loader::loader::Image,
    state: &State,
    kind: vlk_types::types::CallKind,
    convention: Convention,
) -> (u64, Vec<(RegisterIndex, u64)>) {
    let high_first = state.high_first;
    let mut pairs = 0;
    let mut sources = Vec::new();
    for word in 0..16 {
        let read = |word: RegisterIndex| {
            let registers = crate::conventions::words::register_words(convention);
            if word < registers {
                return state.register(crate::conventions::words::argument_register(
                    convention, word,
                ));
            }
            let offset =
                crate::conventions::words::stack_first(image.isa) + i64::from(word - registers) * 4;
            let Some(offset) = kind.stack_offset(image.isa, convention, offset) else {
                return Value::Unknown;
            };
            let Value::Frame(stack) = state.register(vlk_arch::arch::stack_pointer(image.isa))
            else {
                return Value::Unknown;
            };
            let Some(offset) = stack.checked_add(offset) else {
                return Value::Unknown;
            };
            state.load(Value::Frame(offset), 4)
        };
        if crate::conventions::words::pair_starts(image.isa, convention, image.float_abi) >> word
            & 1
            == 1
            && let Some(object) = if high_first {
                pair(read(word + 1), read(word))
            } else {
                pair(read(word), read(word + 1))
            }
        {
            pairs |= 1 << word;
            if let Object::Result(source, _) = object {
                sources.push((word, source));
            }
        }
    }
    (pairs, sources)
}

/// Adds what the code from `at`, just after a call, does with the singles
/// s0 to s7 the call leaves, before anything writes them: reads them, or
/// passes them on to a call or to the return of `caller`.
fn float_reads(
    blocks: &[vlk_ir::ir::Block],
    successors: &vlk_ir::ir::cfg::Lists<usize>,
    at: (usize, usize),
    caller: u64,
    reads: &mut vlk_program::program::pairs32::FloatReads,
) {
    let mut reached = FxHashMap::<usize, u8>::default();
    let mut pending = vec![(at.0, at.1, u8::MAX)];
    let mut steps = 0;
    while let Some((index, from, mut left)) = pending.pop() {
        let stmts = &blocks[index].stmts;
        for (position, stmt) in stmts.iter().enumerate().skip(from) {
            steps += 1;
            if steps > 512 {
                return;
            }
            let (written, read) = match &stmt.kind {
                StmtKind::Assign { dest, value, .. } => super::vfp::written(dest.index, value),
                _ => (0, &Expr::number(0)),
            };
            let mut found = super::vfp::reads(read);
            if !matches!(&stmt.kind, StmtKind::Assign { .. }) {
                for operand in stmt.operands() {
                    let (singles, doubles) = super::vfp::reads(operand);
                    found = (found.0 | singles, found.1 | doubles);
                }
            }
            // Both halves moved to core registers, by one instruction or two, are a double.
            let before = position.checked_sub(1).map(|before| &stmts[before]);
            for other in stmts.get(position + 1).into_iter().chain(before) {
                let other = core_moved(other);
                let halves = core_moved(stmt) | other;
                let both = halves & (halves >> 1) & 0x5555;
                if other != 0 && both != 0 {
                    let both = both | both << 1;
                    found = (found.0 & !both, found.1 | both);
                }
            }
            reads.singles |= found.0 as u8 & left;
            reads.doubles |= found.1 as u8 & left;
            left &= !(written as u8);
            match &stmt.kind {
                StmtKind::Call(call) => {
                    if let Some(target) = &call.target
                        && left != 0
                    {
                        reads.passed.push((*target, left));
                    }
                    left = 0;
                }
                StmtKind::Ret { .. } => {
                    if left != 0 {
                        reads.returned.push((caller, left));
                    }
                    left = 0;
                }
                StmtKind::Unsupported { .. } | StmtKind::Machine { .. } => left = 0,
                _ => {}
            }
            if left == 0 {
                break;
            }
        }
        if left == 0 {
            continue;
        }
        for &next in &successors[index] {
            let seen = reached.entry(next).or_default();
            let fresh = left & !*seen;
            if fresh != 0 {
                *seen |= fresh;
                pending.push((next, 0, fresh));
            }
        }
    }
}

/// The halves of double registers that `stmt` moves to a core register, one bit each.
fn core_moved(stmt: &Stmt) -> u16 {
    match &stmt.kind {
        StmtKind::Assign { dest, value } if dest.index < 16 => match value {
            Expr::Bin {
                op: BinOp::Shr,
                lhs,
                rhs,
                ..
            } if rhs.known_bits() == Some(32) => super::vfp::reads(lhs).1 & 0xaaaa,
            _ if matches!(
                vlk_ir::ir::visit::low_word(value),
                Expr::Reg { .. } | Expr::Bin { op: BinOp::Shr, .. }
            ) =>
            {
                super::vfp::reads(value).0
            }
            _ => 0,
        },
        _ => 0,
    }
}

enum Word {
    Register(RegisterIndex),
    /// From the stack pointer at the call.
    Stack(i64),
}

/// The words a call reads as the arguments its target's declaration takes:
/// both words of a pair, as the declaration names no order of them.
fn declared_argument_words(
    program: &Program,
    target: u64,
    kind: vlk_types::types::CallKind,
    convention: Convention,
) -> Vec<Word> {
    let image = program.image();
    let Some((params, _)) = super::declared_types(program, target) else {
        return Vec::new();
    };
    let abi = crate::conventions::runtime::float_abi_at(image, target);
    let Some(locations) = super::call_locations(program, Some(target), convention, abi, &params)
    else {
        return Vec::new();
    };
    let stack = |offset: i64| {
        kind.stack_offset(image.isa, convention, offset)
            .map(Word::Stack)
    };
    let mut words = Vec::new();
    for (location, pair) in locations {
        match location {
            crate::conventions::words::Location::Register(register) => {
                words.push(Word::Register(register));
                if pair {
                    words.push(Word::Register(convention.register_after(register)));
                }
            }
            crate::conventions::words::Location::Split(register, offset) => {
                words.push(Word::Register(register));
                words.extend(stack(offset));
            }
            crate::conventions::words::Location::Stack(offset) => {
                words.extend(stack(offset));
                if pair {
                    words.extend(offset.checked_add(4).and_then(stack));
                }
            }
            crate::conventions::words::Location::Float(_)
            | crate::conventions::words::Location::Whole(_) => {}
        }
    }
    words
}

/// What the calls of `target` show, from the functions that call it.
fn collect(program: &Program, target: u64) -> Option<Arc<CallEvidence>> {
    program
        .facts()
        .word_pairs
        .callers
        .get_or(target, || merged_calls(program, target))
}

fn merged_calls(program: &Program, target: u64) -> Option<Arc<CallEvidence>> {
    let image = program.image();
    let callers = crate::lift::transfers::callers(program, target);
    let mut found: Option<CallEvidence> = None;
    let mut complete = true;
    let mut observed = true;
    for caller in callers.iter() {
        let calls = calls(program, *caller);
        complete &= calls.complete;
        let Some(evidence) = calls.calls.get(&target) else {
            observed = false;
            continue;
        };
        let merged = found.get_or_insert_with(|| CallEvidence {
            pairs: evidence.pairs,
            ..CallEvidence::default()
        });
        merged.pairs &= evidence.pairs;
        for (into, from) in merged.sources.iter_mut().zip(&evidence.sources) {
            into.extend(from);
        }
        merged.floats.singles |= evidence.floats.singles;
        merged.floats.doubles |= evidence.floats.doubles;
        merged.floats.passed.extend(&evidence.floats.passed);
        merged.floats.returned.extend(&evidence.floats.returned);
    }
    found.map(|mut evidence| {
        evidence.high_result = high_result(program, target);
        let unowned = program
            .facts()
            .branches_to
            .get()
            .and_then(|index| index.get(&target))
            .is_some_and(|sites| {
                sites
                    .iter()
                    .any(|site| image.function_containing(*site).is_none())
            });
        if (crate::conventions::words::register_words(crate::lift::convention_of(program, target))
            > 0
            && !complete)
            || unowned
            || !observed
        {
            evidence.pairs = 0;
        }
        Arc::new(evidence)
    })
}

/// Whether code reads the second result word of a call of `target`, or
/// returns that result from a function whose own second word is read.
fn high_result(program: &Program, target: u64) -> bool {
    let answers = &program.facts().word_pairs.high_results;
    // The functions that return the result, each with the place of the one it calls.
    let mut returning = vec![(target, 0)];
    let mut seen = FxHashSet::from_iter([target]);
    let mut next = 0;
    while let Some(&(function, _)) = returning.get(next) {
        let known = answers.get(function);
        let callers = match known {
            Some(_) => Vec::new(),
            None => crate::lift::transfers::callers(program, function)
                .iter()
                .map(|caller| (*caller, calls(program, *caller)))
                .collect(),
        };
        if known == Some(true)
            || callers
                .iter()
                .any(|(_, calls)| calls.high_results.contains(&function))
        {
            let mut at = next;
            loop {
                let (function, called) = returning[at];
                answers.insert(function, true);
                if at == 0 {
                    return true;
                }
                at = called;
            }
        }
        for (caller, calls) in callers {
            if calls.returned.contains(&function) && seen.insert(caller) {
                returning.push((caller, next));
            }
        }
        next += 1;
    }
    answers.extend(returning.into_iter().map(|(function, _)| (function, false)));
    false
}

/// What the calls in the function at `address` show of their targets.
pub(crate) fn calls(program: &Program, address: u64) -> Arc<Calls> {
    program
        .facts()
        .word_pairs
        .calls
        .get_or(address, || Arc::new(lifted_calls(program, address)))
}

/// Whether the store at `position` writes half of a vector, which may as well hold four
/// words: its instruction stores 8 bytes more than once.
fn half_of_vector(stmts: &[Stmt], position: usize) -> bool {
    let Some(at) = stmts[position].at else {
        return false;
    };
    let same = |stmt: &&Stmt| stmt.at == Some(at);
    let (before, from) = stmts.split_at(position);
    let instruction = before.iter().rev().take_while(same);
    let wide = |stmt: &&Stmt| matches!(stmt.kind, StmtKind::Store { width: 8, .. });
    let stores = instruction.chain(from.iter().take_while(same)).filter(wide);
    stores.count() > 1
}

/// Whether `stmt` may read the first result word of a call, or None where it leaves the
/// register alone.
fn may_read_result(stmt: &Stmt) -> Option<bool> {
    use vlk_ir::ir::visit::{statement_reads_register, statement_writes_register};
    let result = vlk_arch::arch::RETURN;
    match &stmt.kind {
        StmtKind::Ret { .. } | StmtKind::Unsupported { .. } => Some(true),
        StmtKind::Call(call) => Some(call.convention.arguments().contains(&result)),
        _ if statement_reads_register(stmt, result) => Some(true),
        _ => statement_writes_register(stmt, result).then_some(false),
    }
}

/// Whether `stmt` returns with both words a call left there, of which `second` is the register
/// of the second, or None where it leaves the two alone.
fn hands_both_on(stmt: &Stmt, second: RegisterIndex) -> Option<bool> {
    use vlk_ir::ir::visit::statement_writes_register;
    match &stmt.kind {
        StmtKind::Ret { .. } => Some(true),
        StmtKind::Unsupported { .. } | StmtKind::Call(_) => Some(false),
        _ => [vlk_arch::arch::RETURN, second]
            .iter()
            .any(|register| statement_writes_register(stmt, *register))
            .then_some(false),
    }
}

fn lifted_calls(program: &Program, address: u64) -> Calls {
    let image = program.image();
    let mut out = Calls {
        complete: true,
        ..Calls::default()
    };
    let Some(function) = image.functions.get(&address) else {
        out.complete = false;
        return out;
    };
    if function.is_import_stub() {
        return out;
    }
    let Some(size) = function.size.filter(|size| *size > 0 && *size <= 0x20000) else {
        out.complete = false;
        return out;
    };
    let Ok(blocks) = lift_unpaired(program, function.addr, size, FxHashSet::default(), &|_| {
        Summary::default()
    }) else {
        out.complete = false;
        return out;
    };
    let cfg = Cfg::normal(&blocks);
    let mut reached = cfg.order().iter().flat_map(|at| &blocks[*at].stmts);
    if blocks.is_empty()
        || reached.any(|stmt| {
            matches!(
                &stmt.kind,
                StmtKind::Unsupported { .. }
                    | StmtKind::Machine { .. }
                    | StmtKind::BrIndirect { .. }
            )
        })
    {
        out.complete = false;
    }
    out.first = crate::analysis::results::left_alone::first_shown(image, address, &blocks);
    let high_first = crate::conventions::words::high_first(image);
    let entry = entry_state(program, function);
    let unknown = State {
        high_first,
        ..State::default()
    };
    let entered_again = cfg.successors.iter().flatten().any(|&next| next == 0);
    let convention = crate::lift::language_convention(image, function.addr);
    let rules = Rules::new(image.isa, convention, None);
    let frame = Frame::following(&blocks, &cfg, rules, 0..convention.first_other_register());
    let vfp = image.isa == Isa::Arm32
        && crate::conventions::runtime::float_abi_at(image, function.addr).in_registers(8);
    let successors = vfp.then_some(&cfg.successors);
    let (low, high) = crate::conventions::words::result_registers(image);
    let hands_on = |stmt: &Stmt| hands_both_on(stmt, low.max(high));
    for (index, block) in blocks.iter().enumerate() {
        // What the registers hold is known in full only as the function starts.
        let mut state = if index == 0 && !entered_again {
            entry.clone()
        } else {
            State {
                registers: (0..convention.first_other_register())
                    .filter_map(|register| {
                        let offset = frame.entry(index)?.register(register).stack()?;
                        Some((register, Value::Frame(offset)))
                    })
                    .collect(),
                objects: entry.objects.clone(),
                ..unknown.clone()
            }
        };
        for (position, stmt) in block.stmts.iter().enumerate() {
            state.serial += 1;
            match stmt {
                Stmt {
                    kind: StmtKind::Assign { dest, value, .. },
                    ..
                } => {
                    let value = state.eval(value, &mut out.high_results);
                    use_result(value, state.high_first, &mut out.high_results);
                    state.registers.insert(dest.index, value);
                }
                Stmt {
                    kind:
                        StmtKind::Store {
                            addr, value, width, ..
                        },
                    ..
                } => {
                    let address = state.eval(addr, &mut out.high_results);
                    let value = state.eval(value, &mut out.high_results);
                    use_result(value, state.high_first, &mut out.high_results);
                    let value = if image.isa == Isa::I386 && half_of_vector(&block.stmts, position)
                    {
                        Value::Unknown
                    } else {
                        value
                    };
                    state.store(address, value, *width);
                }
                Stmt {
                    kind: StmtKind::Call(call),
                    ..
                } => {
                    let Call {
                        target,
                        kind,
                        convention,
                        ..
                    } = &**call;
                    let Some(target) = target else {
                        state = unknown.clone();
                        continue;
                    };
                    for word in declared_argument_words(program, *target, *kind, *convention) {
                        let value = match word {
                            Word::Register(register) => state.register(register),
                            Word::Stack(offset) => state.load(
                                match state.register(vlk_arch::arch::stack_pointer(image.isa)) {
                                    Value::Frame(stack) => stack
                                        .checked_add(offset)
                                        .map_or(Value::Unknown, Value::Frame),
                                    _ => Value::Unknown,
                                },
                                4,
                            ),
                        };
                        use_result(value, state.high_first, &mut out.high_results);
                    }
                    let (pairs, sources) = if out.complete && convention.splits_wide_arguments() {
                        argument_pairs(image, &state, *kind, *convention)
                    } else {
                        (0, Vec::new())
                    };
                    let evidence = out
                        .calls
                        .entry(*target)
                        .and_modify(|evidence| evidence.pairs &= pairs)
                        .or_insert(CallEvidence {
                            pairs,
                            ..CallEvidence::default()
                        });
                    for (word, source) in sources {
                        evidence.sources[word as usize].push(source);
                    }
                    if let Some(successors) = successors {
                        float_reads(
                            &blocks,
                            successors,
                            (index, position + 1),
                            function.addr,
                            &mut evidence.floats,
                        );
                    }
                    if reaches(&blocks, &cfg, (index, position + 1), &may_read_result) {
                        out.results.insert(*target);
                    }
                    if reaches(&blocks, &cfg, (index, position + 1), &hands_on) {
                        out.handed_on.insert(*target);
                    }
                    state.clobber(*convention);
                    let object = Object::Result(*target, state.serial);
                    state.registers.insert(0, Value::Word(object, high_first));
                    if super::declared_types(program, *target).is_none_or(|(_, ret)| {
                        crate::conventions::words::wide(&crate::conventions::words::passed_as(
                            &ret,
                            crate::conventions::runtime::float_abi_at(image, *target),
                        ))
                    }) {
                        state.registers.insert(
                            if image.isa == Isa::I386 { 2 } else { 1 },
                            Value::Word(object, !high_first),
                        );
                    }
                }
                Stmt {
                    kind: StmtKind::Ret { .. },
                    ..
                } => {
                    let (low, high) = crate::conventions::words::result_registers(image);
                    if let Value::Word(object @ Object::Result(target, _), high) =
                        state.register(low.max(high))
                        && high != high_first
                    {
                        out.returned.insert(target);
                        if state.register(vlk_arch::arch::RETURN) == Value::Word(object, high_first)
                        {
                            out.handed_on.insert(target);
                        }
                        if super::declared_types(program, function.addr).is_some_and(|(_, ret)| {
                            crate::conventions::words::wide(&crate::conventions::words::passed_as(
                                &ret,
                                crate::conventions::runtime::float_abi_at(image, function.addr),
                            ))
                        }) {
                            out.high_results.insert(target);
                        }
                    }
                }
                Stmt {
                    kind: StmtKind::Unsupported { .. },
                    ..
                }
                | Stmt {
                    kind: StmtKind::Machine { .. },
                    ..
                } => {
                    state = unknown.clone();
                }
                other => {
                    for operand in other.operands() {
                        let value = state.eval(operand, &mut out.high_results);
                        use_result(value, state.high_first, &mut out.high_results);
                    }
                    for register in vlk_ir::ir::visit::statement_writes(other) {
                        state.registers.remove(&register);
                    }
                }
            }
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn adjacent_untyped_words_do_not_prove_an_object() {
        let mut state = State::default();
        state.stack.insert(4, Value::Constant(17));
        state.stack.insert(8, Value::Constant(23));
        assert_eq!(
            pair(
                state.load(Value::Frame(4), 4),
                state.load(Value::Frame(8), 4)
            ),
            None
        );
    }

    #[test]
    fn object_halves_must_be_read_without_an_overlapping_write() {
        let mut state = State::default();
        state.objects.insert(Address::Frame(4), 0);
        let low = state.load(Value::Frame(4), 4);
        state.store(Value::Frame(-16), Value::Constant(3), 4);
        let high = state.load(Value::Frame(8), 4);
        assert!(pair(low, high).is_some());
        for (offset, width) in [(4, 1), (7, 2), (8, 4), (0, 8)] {
            let mut changed = state.clone();
            changed.store(Value::Frame(offset), Value::Constant(3), width);
            assert_eq!(pair(low, changed.load(Value::Frame(8), 4)), None);
        }
        state.store(Value::Unknown, Value::Constant(3), 4);
        assert_eq!(pair(low, state.load(Value::Frame(8), 4)), None);
    }

    #[test]
    fn copied_words_keep_their_original_object_and_order() {
        let mut state = State::default();
        state.store(Value::Frame(-16), Value::Whole(Object::Load(1)), 8);
        let low = state.load(Value::Frame(-16), 4);
        let high = state.load(Value::Frame(-12), 4);
        assert!(pair(low, high).is_some());
        assert_eq!(pair(high, low), None);
        assert_eq!(pair(low, Value::Word(Object::Load(2), true)), None);
        state.store(Value::Frame(-13), Value::Constant(3), 1);
        assert_eq!(pair(state.load(Value::Frame(-16), 4), high), None);
    }

    #[test]
    fn an_instruction_that_stores_eight_bytes_twice_stores_a_vector() {
        let store = |at, offset| {
            let mut stmt = Stmt::store(Expr::number(offset), Expr::number(0), 8);
            stmt.at = at;
            stmt
        };
        let stmts = [
            store(Some(1), 0),
            store(Some(2), 8),
            store(Some(2), 16),
            store(Some(3), 24),
            store(None, 32),
            store(None, 40),
        ];
        let halves: Vec<bool> = (0..stmts.len())
            .map(|position| half_of_vector(&stmts, position))
            .collect();
        assert_eq!(halves, [false, true, true, false, false, false]);
    }

    #[test]
    fn calls_invalidate_vector_values_and_keep_saved_registers() {
        let mut state = State::default();
        let value = Value::Whole(Object::Load(1));
        state.registers.insert(18, value);
        state.registers.insert(3, value);
        state.clobber(Convention::Cdecl);
        assert_eq!(state.register(18), Value::Unknown);
        assert_eq!(state.register(3), value);
        state.registers.insert(64, value);
        state.registers.insert(72, value);
        state.clobber(Convention::Aapcs32);
        assert_eq!(state.register(64), Value::Unknown);
        assert_eq!(state.register(72), value);
    }
}
