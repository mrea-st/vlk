//! What the code of a program does with the data at known addresses: which each function
//! reads, writes or takes the address of, and in what form.

use std::cell::{LazyCell, OnceCell};
use std::collections::{BTreeMap, BTreeSet};

use rustc_hash::FxHashMap;
use vlk_arch::arch::RegisterIndex;
use vlk_ir::ir::cfg::{Cfg, Liveness};
use vlk_ir::ir::frame::{displacements, frame_slot};
use vlk_ir::ir::visit::{
    address_terms, children, halves, reads_register, scaled, statement_registers, unmasked,
};
use vlk_ir::ir::{BinOp, ConstantTable, Expr, FunctionIr, Operation, Stmt, StmtKind};
use vlk_types::types::{CType, Precision};

use super::shared_structures::data_after;
use crate::types::variables::{MixedAccess, variable_types};
use crate::types::widths::registers_read_narrow;

mod copies;

use copies::Reaches;

#[derive(Clone, Copy, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum Form {
    /// Its address is taken, which says nothing of its type.
    Taken,
    /// An integer of so many bytes.
    Integer(u8),
    Float(Precision),
}

impl Form {
    pub(super) fn of(width: u8, float: Option<Precision>) -> Self {
        match float {
            Some(precision) if precision.bits() == width.saturating_mul(8) => {
                Self::Float(precision)
            }
            _ => Self::Integer(width.min(8)),
        }
    }

    /// How many bytes it takes, none where only the address is known.
    pub fn width(self) -> u8 {
        match self {
            Self::Taken => 0,
            Self::Integer(width) => width,
            Self::Float(precision) => precision.bits() / 8,
        }
    }

    /// A number of its own for each form.
    pub fn key(self) -> u8 {
        match self {
            Self::Taken => 0,
            Self::Integer(width) => width,
            Self::Float(precision) => 16 + precision.bits() / 8,
        }
    }
}

#[derive(Clone, Copy, Debug, serde::Serialize, serde::Deserialize)]
pub struct Access {
    pub address: u64,
    pub form: Form,
    /// How many bytes from there it is known to reach, where it goes through an array.
    pub array: Option<u64>,
    /// How many bytes apart its indexes move it, or 0 where that is unknown or it has none.
    pub step: u64,
    /// Whether code only ever stores the same byte all over it, which may be one of several
    /// stores that fill more than this.
    pub fills: bool,
}

impl Access {
    /// How many bytes from its address it is known to reach.
    pub(super) fn bytes(&self) -> u64 {
        u64::from(self.form.width()).max(self.array.unwrap_or(0))
    }
}

/// An address outside the data that reads as the distance from the datum at `start`, unless
/// it has a name.
#[derive(
    Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, serde::Serialize, serde::Deserialize,
)]
pub struct Distance {
    pub start: u64,
    pub address: u64,
}

/// A read of `bytes` at `address` of which only the first `kept` are used.
#[derive(
    Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, serde::Serialize, serde::Deserialize,
)]
struct InPart {
    address: u64,
    bytes: u8,
    kept: u8,
}

/// Those of one function.
#[derive(Default, serde::Serialize, serde::Deserialize)]
pub(super) struct Own {
    accesses: Box<[Access]>,
    /// The reads it uses only the first bytes of, which those are in `accesses`.
    in_part: Box<[InPart]>,
    /// The addresses it passes to functions known to use so many bytes there.
    given: Box<[(u64, u64)]>,
    reaches: Reaches,
    /// The addresses of elements it computes, each by its number in the pointer flow: from
    /// where, and how many bytes apart.
    elements: Box<[(u32, (u64, u64))]>,
    distances: Box<[Distance]>,
    /// The tables of constants it reads.
    tables: Box<[ConstantTable]>,
    /// The data it accesses whose type the debug information gives: the start, the type and
    /// the size of each.
    typed: Box<[(u64, CType, u64)]>,
}

/// Those of all functions of a program, whichever of them is printed.
#[derive(Debug, Default, serde::Serialize, serde::Deserialize)]
pub struct DataAccesses {
    /// How many bytes an address takes.
    pub pointer: u8,
    /// In the order of their addresses and forms, each once.
    pub accesses: Vec<Access>,
    /// How many bytes from an address functions are known to use that are given it, or that one
    /// copy or fill takes.
    pub given: BTreeMap<u64, u64>,
    /// The reads that go on into other data, by where they are and how many bytes they read:
    /// how many are used.
    pub crossing: BTreeMap<(u64, u8), u8>,
    /// The data that are structures, each with how many bytes are known of it, in order.
    pub objects: Vec<(u64, u64)>,
    /// The bytes of `given` where they overlap as one: where each starts and ends, in order.
    pub extents: Vec<(u64, u64)>,
    /// In order, each once.
    pub distances: BTreeSet<Distance>,
    /// The longest table of constants at each address where all that access it know one.
    pub tables: BTreeMap<u64, ConstantTable>,
    /// The type and size the debug information gives each datum, and the first function that
    /// accesses it and knows them.
    pub typed: BTreeMap<u64, (CType, u64, u64)>,
}

/// An address in the data: where without its indexes, and how many bytes apart those move it,
/// or 0 where that is unknown.
#[derive(Clone, Copy, PartialEq, Eq)]
struct Place {
    start: u64,
    step: Option<u64>,
}

impl Place {
    fn fixed(start: u64) -> Self {
        Self { start, step: None }
    }
}

/// Whether all `bytes` of `value` are the same.
fn is_repeated(value: u64, bytes: u8) -> bool {
    let repeated = (value & 0xff).wrapping_mul(0x0101_0101_0101_0101);
    (value ^ repeated) & mask(bytes) == 0
}

/// The bits of a value of so many bytes.
fn mask(bytes: u8) -> u64 {
    u64::MAX >> (64 - 8 * u32::from(bytes.min(8)))
}

fn gcd(a: u64, b: u64) -> u64 {
    if b == 0 { a } else { gcd(b, a % b) }
}

/// The arguments of the call `stmt` that point to memory of which the function is known to use
/// so many bytes, by the length it is given or the size of a type of the library.
pub fn bytes_given(image: &vlk_loader::loader::Image, stmt: &Stmt) -> Vec<(usize, u64)> {
    use vlk_prototypes::prototypes;
    let Some(call) = stmt.call() else {
        return Vec::new();
    };
    let Some(args) = &call.args else {
        return Vec::new();
    };
    let mut found = Vec::new();
    let name = prototypes::called_name(image, call.target, call.through.as_ref());
    let buffer = name
        .and_then(prototypes::effects::lookup)
        .and_then(|effects| effects.buffer.as_ref());
    if let Some(buffer) = buffer
        && let Some(Expr::Const(length, _)) = args.get(buffer.size_argument)
    {
        found.extend(buffer.arguments.iter().map(|at| (*at, *length)));
    }
    if let Some(prototype) = prototypes::called(image, stmt) {
        for (at, ty) in prototype.integer_params().enumerate() {
            if let CType::Pointer(target) = ty
                && let Some(name) = target.record()
                && let Some(record) = prototypes::record(name, image)
                && !record.opaque
            {
                found.push((at, record.size));
            }
        }
    }
    found.retain(|(_, bytes)| (1..1 << 24).contains(bytes));
    found
}

struct Collector<'a> {
    pointer: u8,
    data_ranges: &'a [(u64, u64)],
    is_data: &'a dyn Fn(u64) -> bool,
    /// The registers that hold one address of data wherever they are read.
    held: FxHashMap<RegisterIndex, Place>,
    /// Those that count up from a negative number: where from and how far at once.
    counters: FxHashMap<RegisterIndex, (u64, u64)>,
    found: BTreeMap<(u64, u8), Access>,
    /// None where the first bytes of a value are not its low ones.
    in_part: Option<BTreeSet<InPart>>,
    distances: BTreeSet<Distance>,
}

/// The place `value` is loaded from, and how many bytes are read there and how many it keeps,
/// where those are not all.
fn loaded_in_part(value: &Expr) -> Option<(&Expr, u8, u8)> {
    let Expr::Bin {
        op: BinOp::And,
        lhs,
        rhs,
        ..
    } = value
    else {
        return None;
    };
    match (&**lhs, rhs.known_bits()?) {
        (Expr::Load { addr, width, .. }, kept) => {
            let bytes = [1, 2, 4].into_iter().find(|bytes| mask(*bytes) == kept)?;
            (bytes < *width).then_some((addr, *width, bytes))
        }
        _ => None,
    }
}

/// The place `addr` is where memory is read or written there: it is one even where the code
/// computed a number.
pub(super) fn accessed(addr: &Expr) -> Option<u64> {
    match addr {
        Expr::Const(at, _) => Some(*at),
        _ => None,
    }
}

/// What `value` has the low 32 bits of.
fn low_word(value: &Expr) -> Option<&Expr> {
    match value {
        Expr::Bin {
            op: BinOp::And,
            lhs,
            rhs,
            ..
        } if matches!(**rhs, Expr::Const(0xffff_ffff, _)) => Some(lhs),
        _ => None,
    }
}

/// The statement that wrote what `register` holds before the statement `at` of `block`, where
/// only one way leads there from it.
fn written_last<'s>(
    ir: &'s FunctionIr,
    cfg: &Cfg,
    mut block: usize,
    at: usize,
    register: RegisterIndex,
) -> Option<&'s Stmt> {
    let blocks = &ir.code.blocks;
    let mut stmts = &blocks[block].stmts[..at];
    for _ in blocks {
        let last = stmts.iter().rev().find(|stmt| {
            let mut written = false;
            vlk_ir::ir::visit::for_each_write(stmt, |other| written |= other == register);
            written
        });
        if last.is_some() {
            return last;
        }
        // The function is entered at the first block too.
        let [before] = cfg.predecessors[block] else {
            return None;
        };
        if block == 0 || !cfg.branches(before).contains(&block) {
            return None;
        }
        block = before;
        stmts = &blocks[block].stmts;
    }
    None
}

/// Whether what computes `value` makes it a float. None where that does not tell.
fn computes_float(value: &Expr) -> Option<Option<Precision>> {
    match low_word(value).unwrap_or(value) {
        Expr::Apply { op, .. } if *op != Operation::Undefined => Some(op.result_precision()),
        Expr::Bin { op, .. } => {
            // The others move the bits of a float as well.
            let moves = matches!(
                op,
                BinOp::And | BinOp::Or | BinOp::Xor | BinOp::Shl | BinOp::Shr
            );
            (!moves).then_some(None)
        }
        _ => None,
    }
}

/// Whether `stmt`, which writes `register`, leaves a float there. None where it does not tell.
fn leaves_float(
    ir: &FunctionIr,
    stmt: &Stmt,
    register: RegisterIndex,
) -> Option<Option<Precision>> {
    match &stmt.kind {
        StmtKind::Assign { value, .. } => computes_float(value),
        StmtKind::Call(call) => {
            let mut outputs = call.outputs.iter();
            let output = outputs.find(|output| output.dest.index == register)?;
            let integers = ir.declaration.convention.integer_results();
            if call.args.is_none() || !integers.contains(&output.register) {
                return None;
            }
            // A callee of which nothing is known to tell is not listed.
            let bits = (ir.callee(call.target?)).and_then(|callee| callee.float_bits.as_ref());
            let result = bits.and_then(|bits| bits.result);
            Some(result.map(|precision| precision.held(ir.isa, ir.float_abi)))
        }
        _ => None,
    }
}

/// The arguments of the call `stmt` that the function it calls takes as floats.
fn passed_floats<'s>(ir: &FunctionIr, stmt: &'s Stmt) -> Vec<(&'s Expr, Precision)> {
    let Some((call, args)) = stmt
        .call()
        .and_then(|call| Some((call, call.args.as_ref()?)))
    else {
        return Vec::new();
    };
    let doubles = stmt.at.and_then(|at| ir.calls.double_arguments.get(&at));
    let callee = call.target.and_then(|target| ir.callee(target));
    let bits = callee.and_then(|callee| callee.float_bits.as_ref());
    (0..)
        .zip(args)
        .filter_map(|(at, arg)| {
            let precision = match bits.and_then(|bits| *bits.arguments.get(at)?) {
                Some(precision) => precision.held(ir.isa, ir.float_abi),
                None => doubles?.contains(&at).then_some(Precision::Double)?,
            };
            Some((arg, precision))
        })
        .collect()
}

/// How many bytes `stmts` store of what `register` holds before them, where that is all they do
/// with it: the end of an object may be read together with what follows it.
fn stored_in_part(
    stmts: &[Stmt],
    register: RegisterIndex,
    is_read_later: impl FnOnce() -> bool,
) -> Option<u8> {
    let mut most = None;
    for stmt in stmts {
        let (writes, reads) = statement_registers(stmt);
        if reads.contains(&register) {
            let StmtKind::Store { addr, value, width } = &stmt.kind else {
                return None;
            };
            let value = unmasked(value, u32::from(*width) * 8);
            if !matches!(value, Expr::Reg { index, .. } if *index == register)
                || reads_register(addr, register)
            {
                return None;
            }
            most = most.max(Some(*width));
        }
        if writes.into_iter().any(|written| written == register) {
            return most;
        }
    }
    most.filter(|_| !is_read_later())
}

/// Whether `stmts` compute with what `register` holds before them as with an integer.
fn read_as_integer(stmts: &[Stmt], register: RegisterIndex) -> bool {
    fn reads(value: &Expr, register: RegisterIndex, integer: bool) -> bool {
        match value {
            Expr::Reg { index, .. } => integer && *index == register,
            Expr::Apply { op, args } => {
                let integer = op.argument_precision().is_none();
                args.iter().any(|arg| reads(arg, register, integer))
            }
            _ if let Some((low, high)) = halves(value) => {
                reads(low, register, integer) || reads(high, register, integer)
            }
            _ if let Some(whole) = low_word(value) => reads(whole, register, integer),
            _ => (children(value).into_iter()).any(|child| reads(child, register, true)),
        }
    }
    for stmt in stmts {
        let moved = matches!(
            stmt.kind,
            StmtKind::Assign { .. }
                | StmtKind::Store { .. }
                | StmtKind::Ret { .. }
                | StmtKind::Call(_)
        );
        if (stmt.operands().into_iter()).any(|value| reads(value, register, !moved)) {
            return true;
        }
        let mut written = false;
        vlk_ir::ir::visit::for_each_write(stmt, |other| written |= other == register);
        if written {
            break;
        }
    }
    false
}

impl Collector<'_> {
    fn add(&mut self, place: Place, form: Form, bytes: Option<u64>) {
        let array = place.step.map(|_| 0).max(bytes);
        let step = place.step.unwrap_or(0);
        let access = Access {
            address: place.start,
            form,
            array,
            step,
            fills: false,
        };
        let key = (place.start, form.key());
        let known = self.found.entry(key).or_insert(access);
        known.array = known.array.max(array);
        known.step = gcd(known.step, step);
        known.fills = false;
    }

    /// The store of `value`, which is one byte repeated, to `addr`.
    fn fill(&mut self, addr: &Expr, width: u8) {
        let place = self.place(addr).filter(|place| place.step.is_none());
        let form = Form::Integer(width);
        let is_new = |start| !self.found.contains_key(&(start, form.key()));
        if let Some(place) = place.filter(|place| is_new(place.start)) {
            self.add(place, form, None);
            let known = self.found.get_mut(&(place.start, form.key()));
            known.expect("an access just added").fills = true;
        } else if place.is_none() {
            self.access(addr, width, &|| None);
        }
    }

    /// The address of data that `expr` is.
    fn place(&self, expr: &Expr) -> Option<Place> {
        let expr = unmasked(expr, u32::from(self.pointer) * 8);
        match expr {
            Expr::Const(..) => {
                let start = expr.place().filter(|start| (self.is_data)(*start))?;
                return Some(Place::fixed(start));
            }
            Expr::Reg { index, .. } => return self.held.get(index).copied(),
            Expr::Bin { .. } => {}
            _ => return None,
        }
        let mut terms = Vec::new();
        address_terms(expr, false, self.pointer, &mut terms);
        let mut base: Option<Place> = None;
        let (mut distance, mut step) = (0_u64, None);
        for (term, negative) in terms {
            let known = match term {
                Expr::Const(..) | Expr::Reg { .. } if !negative => self.place(term),
                _ => None,
            };
            match (known, term) {
                (Some(known), _) if base.is_none() => base = Some(known),
                (_, Expr::Const(value, _)) => {
                    let value = if negative {
                        value.wrapping_neg()
                    } else {
                        *value
                    };
                    distance = distance.wrapping_add(value);
                }
                _ => {
                    let (index, scale) = scaled(term);
                    let (first, apart) = match index {
                        Expr::Reg { index, .. } => self.counters.get(index).copied(),
                        _ => None,
                    }
                    .unwrap_or((0, 1));
                    distance = distance.wrapping_add(first.wrapping_mul(scale));
                    let scale = scale.wrapping_mul(apart);
                    // Which way an index that is subtracted goes from there is unknown.
                    let known = !negative && scale <= i64::MAX as u64;
                    let scale = if known { scale } else { 0 };
                    step = Some(gcd(step.unwrap_or(0), scale));
                }
            }
        }
        let base = base?;
        let start = base.start.wrapping_add(distance) & mask(self.pointer);
        let step = match (base.step, step) {
            (Some(one), Some(other)) => Some(gcd(one, other)),
            (one, other) => one.or(other),
        };
        (self.is_data)(start).then_some(Place { start, step })
    }

    /// The parts of `addr`, a [`Self::place`], that say nothing of where it starts.
    fn indexes(&mut self, addr: &Expr) {
        let mut terms = Vec::new();
        address_terms(addr, false, self.pointer, &mut terms);
        for (term, _) in terms {
            if !matches!(term, Expr::Const(..) | Expr::Reg { .. }) {
                self.value(term, &|| None);
            }
        }
    }

    /// The memory of `width` bytes at `addr`.
    fn access(&mut self, addr: &Expr, width: u8, float: &dyn Fn() -> Option<Precision>) {
        let fixed = || accessed(addr).filter(|at| (self.is_data)(*at));
        let place = self.place(addr).or_else(|| fixed().map(Place::fixed));
        let Some(place) = place else {
            return self.value(addr, &|| None);
        };
        let wide = (width > 8).then_some(u64::from(width));
        self.add(place, Form::of(width, float()), wide);
        self.indexes(addr);
    }

    /// The memory of `width` bytes at `addr`, of which only the low `kept` are used.
    fn access_in_part(&mut self, addr: &Expr, width: u8, kept: u8) {
        let place = self.place(addr).filter(|place| place.step.is_none());
        let (Some(place), Some(in_part)) = (place, &mut self.in_part) else {
            return self.access(addr, width, &|| None);
        };
        in_part.insert(InPart {
            address: place.start,
            bytes: width,
            kept,
        });
        self.access(addr, kept, &|| None);
    }

    fn value(&mut self, value: &Expr, float: &dyn Fn() -> Option<Precision>) {
        match value {
            Expr::Load { addr, width, .. } => self.access(addr, *width, float),
            Expr::Apply { op, args } => {
                for arg in args {
                    self.value(arg, &|| op.argument_precision());
                }
            }
            _ if let Some((addr, width, kept)) = loaded_in_part(value) => {
                self.access_in_part(addr, width, kept);
            }
            _ if let Some(whole) = low_word(value) => self.value(whole, float),
            Expr::Bin { .. }
                if let Some(place) = self.place(value)
                    && place.step.is_some() =>
            {
                self.add(place, Form::Taken, None);
                self.indexes(value);
            }
            _ => {
                if let Some(address) = value.place() {
                    if (self.is_data)(address) {
                        self.add(Place::fixed(address), Form::Taken, None);
                    } else if value.is_address()
                        && let Some(start) = data_after(self.data_ranges, address)
                    {
                        self.distances.insert(Distance { start, address });
                    }
                }
                for child in children(value) {
                    self.value(child, &|| None);
                }
            }
        }
    }
}

/// The registers that are set to a negative number once and else only moved on by a number: a
/// loop to the end of an array counts up to zero from there.
fn counters(
    ir: &FunctionIr,
    writes: &FxHashMap<RegisterIndex, usize>,
) -> FxHashMap<RegisterIndex, (u64, u64)> {
    let mut first: FxHashMap<RegisterIndex, u64> = FxHashMap::default();
    let mut apart: FxHashMap<RegisterIndex, u64> = FxHashMap::default();
    for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
        let StmtKind::Assign { dest, value } = &stmt.kind else {
            continue;
        };
        if writes.get(&dest.index) != Some(&2) {
            continue;
        }
        match value {
            Expr::Const(number, _) if value.known_bits().is_some() => {
                let from = *number & mask(dest.width.div_ceil(8));
                let sign = 1 << (dest.width - 1);
                if from & sign != 0 {
                    first.insert(dest.index, from | !(sign - 1));
                }
            }
            Expr::Bin {
                op: BinOp::Add,
                lhs,
                rhs,
                ..
            } => {
                if let (Expr::Reg { index, .. }, Expr::Const(step, _)) = (&**lhs, &**rhs)
                    && *index == dest.index
                {
                    apart.insert(dest.index, *step);
                }
            }
            _ => {}
        }
    }
    let steps = apart.into_iter();
    steps
        .filter_map(|(register, step)| Some((register, (*first.get(&register)?, step))))
        .collect()
}

impl Own {
    pub(super) fn of(
        ir: &FunctionIr,
        data_ranges: &[(u64, u64)],
        is_data: &dyn Fn(u64) -> bool,
        computed: &FxHashMap<&Expr, u32>,
        given: &dyn Fn(&Stmt) -> Vec<(usize, u64)>,
    ) -> Self {
        let returned = ir.held_result();
        let types = LazyCell::new(|| {
            let narrow = registers_read_narrow(ir);
            variable_types(ir, &narrow, returned, MixedAccess::Untyped)
        });
        let mut assigned: FxHashMap<RegisterIndex, Option<u64>> = FxHashMap::default();
        let mut writes: FxHashMap<RegisterIndex, usize> = FxHashMap::default();
        for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
            let value = match &stmt.kind {
                StmtKind::Assign { value, .. } => value.place().filter(|place| is_data(*place)),
                _ => None,
            };
            vlk_ir::ir::visit::for_each_write(stmt, |register| {
                let held = assigned.entry(register).or_insert(value);
                *held = held.filter(|_| *held == value);
                *writes.entry(register).or_default() += 1;
            });
        }
        for param in &ir.declaration.params {
            assigned.remove(&param.index);
            writes.remove(&param.index);
        }
        let held = assigned.into_iter();
        let pointer = vlk_arch::arch::pointer_bytes(ir.isa);
        let mut found = Collector {
            pointer,
            data_ranges,
            is_data,
            held: held
                .filter_map(|(register, held)| Some((register, Place::fixed(held?))))
                .collect(),
            found: BTreeMap::new(),
            in_part: (!ir.big_endian).then(BTreeSet::new),
            distances: BTreeSet::new(),
            counters: counters(ir, &writes),
        };
        // What one that is written once is computed from may be held as well.
        loop {
            let known = found.held.len();
            for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
                if let StmtKind::Assign { dest, value } = &stmt.kind
                    && matches!(value, Expr::Bin { .. })
                    && writes.get(&dest.index) == Some(&1)
                    && !found.held.contains_key(&dest.index)
                    && let Some(place) = found.place(value)
                {
                    found.held.insert(dest.index, place);
                }
            }
            if found.held.len() == known {
                break;
            }
        }
        let mut elements: Vec<_> = (computed.iter())
            .filter_map(|(value, number)| {
                let Place { start, step } = found.place(value)?;
                Some((*number, (start, step.filter(|step| *step != 0)?)))
            })
            .collect();
        elements.sort_unstable();
        let sp = vlk_arch::arch::stack_pointer(ir.isa);
        let moved = OnceCell::new();
        let slot = |address: &Expr, block: usize, at: usize| {
            frame_slot(address, 0, sp)?;
            let moved = moved.get_or_init(|| displacements(ir));
            frame_slot(address, moved[block][at]?, sp)
        };
        let data = |address: &Expr| {
            let place = found.place(address);
            place
                .filter(|place| place.step.is_none())
                .map(|place| place.start)
        };
        let copies = copies::copies(ir, &data, &slot);
        let (reaches, texts) = copies::reaches(ir, &data);
        let mut bytes = Vec::new();
        for (number, block) in ir.code.blocks.iter().enumerate() {
            for (at, stmt) in block.stmts.iter().enumerate() {
                let Some(args) = stmt.call().and_then(|call| call.args.as_ref()) else {
                    continue;
                };
                if copies.is_empty() && !args.iter().any(|arg| data(arg).is_some()) {
                    continue;
                }
                for (argument, length) in given(stmt) {
                    let Some(arg) = args.get(argument) else {
                        continue;
                    };
                    if let Some(start) = data(arg) {
                        bytes.push((start, length));
                    } else if let Some(start) = slot(arg, number, at) {
                        // What an object is copied to whole is one as well.
                        let object = start..start.saturating_add_unsigned(length);
                        let whole = copies.iter().filter(|copy| copy.slots == object);
                        bytes.extend(whole.map(|copy| (copy.start, length)));
                    }
                }
            }
        }
        let cfg = LazyCell::new(|| Cfg::of(ir));
        // None where nothing tells, and a None within where it is no float.
        let told = |value: &Expr, block, at| match low_word(value).unwrap_or(value) {
            Expr::Reg { index, .. } => written_last(ir, &cfg, block, at, *index)
                .and_then(|stmt| leaves_float(ir, stmt, *index))
                .or_else(|| types.get(index)?.precision().map(Some)),
            _ => computes_float(value),
        };
        let on_frame = LazyCell::new(|| {
            let mut floats: FxHashMap<i64, Option<Precision>> = FxHashMap::default();
            for (block, stmts) in ir.code.blocks.iter().map(|block| &block.stmts).enumerate() {
                for (at, stmt) in stmts.iter().enumerate() {
                    let mut tell = |addr: &Expr, float: Option<Precision>| {
                        if let Some(slot) = slot(addr, block, at) {
                            let known = floats.entry(slot).or_insert(float);
                            *known = known.filter(|_| *known == float);
                        }
                    };
                    match &stmt.kind {
                        StmtKind::Store { addr, value, width } => {
                            if let Some(float) = told(value, block, at) {
                                let whole = |float: &Precision| float.bits() == *width * 8;
                                tell(addr, float.filter(whole));
                            }
                        }
                        StmtKind::Assign { dest, value } => {
                            if let Expr::Load { addr, width, .. } = value
                                && let Some(float) = types.get(&dest.index)
                                && let Some(float) = float.precision()
                                && float.bits() == *width * 8
                            {
                                tell(addr, Some(float));
                            }
                        }
                        _ => {}
                    }
                }
            }
            floats
        });
        let held = |value: &Expr, block, at| match value {
            Expr::Load { addr, .. } => *on_frame.get(&slot(addr, block, at)?)?,
            _ => told(value, block, at).flatten(),
        };
        let liveness = LazyCell::new(|| Liveness::of(ir));
        let stmts = (0..).zip(&ir.code.blocks).flat_map(|(number, block)| {
            (0..)
                .zip(&block.stmts)
                .map(move |(at, stmt)| (number, stmt, at, &block.stmts[at + 1..]))
        });
        for (block, stmt, at, after) in stmts {
            match &stmt.kind {
                StmtKind::Assign { dest, value } => {
                    // The register may hold a float elsewhere only.
                    let float = || {
                        let float = types.get(&dest.index)?.precision()?;
                        (!read_as_integer(after, dest.index)).then_some(float)
                    };
                    let is_read_later = || liveness.at_end(block).contains(dest.index);
                    match value {
                        Expr::Load { addr, width, .. }
                            if *width > 1
                                && found.place(addr).is_some()
                                && let Some(kept) =
                                    stored_in_part(after, dest.index, is_read_later)
                                && kept < *width =>
                        {
                            found.access_in_part(addr, *width, kept);
                        }
                        _ => found.value(value, &float),
                    }
                }
                StmtKind::Store { addr, .. } if let Some(starts) = texts.get(&(block, at)) => {
                    if *starts {
                        found.access(addr, 1, &|| None);
                    }
                }
                StmtKind::Store {
                    addr,
                    value: Expr::Const(value, _),
                    width: width @ 1..=8,
                } if is_repeated(*value, *width) => found.fill(addr, *width),
                StmtKind::Store { addr, value, width } => {
                    found.access(addr, *width, &|| held(value, block, at));
                    match value {
                        Expr::Load {
                            addr, width: whole, ..
                        } if whole > width => found.access_in_part(addr, *whole, *width),
                        _ => found.value(value, &|| None),
                    }
                }
                StmtKind::Ret { value, .. } => found.value(value, &|| returned),
                _ => {
                    let memory = stmt.machine_memory();
                    if let Some((addr, accessed)) = memory {
                        found.access(addr, accessed.element, &|| None);
                    }
                    let passed = passed_floats(ir, stmt);
                    for operand in stmt.operands() {
                        let float = passed.iter().find(|(arg, _)| std::ptr::eq(*arg, operand));
                        if memory.is_none_or(|(addr, _)| !std::ptr::eq(addr, operand)) {
                            found.value(operand, &|| float.map(|(_, precision)| *precision));
                        }
                    }
                }
            }
        }
        let distances = found.distances.into_iter().collect();
        let in_part = found.in_part.into_iter().flatten().collect();
        let found = found.found;
        let at = |address: u64| {
            let mut there = found.range((address, 0)..=(address, u8::MAX));
            there.next().is_some()
        };
        let within = |start: u64, size: u64| {
            let end = start.saturating_add(size.max(1));
            found.range((start, 0)..(end, 0)).next().is_some()
        };
        let tables = ir.code.constant_tables.iter();
        let typed = ir.types.debug_globals.iter();
        Self {
            tables: tables.filter(|table| at(table.address)).cloned().collect(),
            typed: typed
                .filter(|(start, _, size)| within(*start, *size))
                .cloned()
                .collect(),
            accesses: found.values().copied().collect(),
            in_part,
            given: bytes.into(),
            reaches,
            elements: elements.into(),
            distances,
        }
    }
}

impl Own {
    /// From where the address numbered `number` in the pointer flow leads to elements, and how
    /// many bytes apart they are.
    pub(super) fn elements(&self, number: u32) -> Option<(u64, u64)> {
        let at = self.elements.binary_search_by_key(&number, |(at, _)| *at);
        Some(self.elements[at.ok()?].1)
    }
}

/// An index that counts from one or more gives an array an address before its first element.
/// Where that is in a value another access reads whole, the array begins after the value.
fn begin_after_values(accesses: &mut BTreeMap<(u64, u8), Access>) {
    let mut moved = Vec::new();
    for access in accesses.values() {
        if access.array != Some(0) || access.step == 0 {
            continue;
        }
        let before = access.address.saturating_sub(7)..access.address;
        let ends = before.filter_map(|start| {
            let whole = (accesses.range((start, 0)..=(start, u8::MAX))).map(|(_, other)| other);
            let whole = whole.filter(|other| other.array.is_none());
            let width = whole.map(|other| u64::from(other.form.width())).max()?;
            (start + width > access.address).then_some(start + width)
        });
        if let Some(end) = ends.max()
            && (end - access.address).is_multiple_of(access.step)
        {
            moved.push((*access, end));
        }
    }
    for (access, next) in moved {
        let key = access.form.key();
        if let Some(known) = accesses.get_mut(&(access.address, key)) {
            (known.array, known.step) = (None, 0);
        }
        let first = accesses.entry((next, key)).or_insert(Access {
            address: next,
            ..access
        });
        first.array = first.array.max(access.array);
        first.step = gcd(first.step, access.step);
    }
}

/// Adds the reads that are used in part, as wide as they are unless other data are in the rest.
/// Those where some are remain in `reads`.
fn add_whole(accesses: &mut BTreeMap<(u64, u8), Access>, reads: &mut BTreeSet<InPart>) {
    let others: BTreeSet<u64> = accesses.keys().map(|(address, _)| *address).collect();
    reads.retain(|read| {
        let at = |bytes: u8| read.address.saturating_add(bytes.into());
        let is_crossing = others.range(at(read.kept)..at(read.bytes)).next().is_some();
        let form = Form::Integer(read.bytes);
        let mut there = accesses.range((read.address, 0)..=(read.address, u8::MAX));
        let is_whole = there.any(|(_, access)| access.bytes() >= read.bytes.into());
        if !is_crossing && !is_whole {
            let whole = Access {
                address: read.address,
                form,
                array: None,
                step: 0,
                fills: false,
            };
            accesses.insert((read.address, form.key()), whole);
        }
        is_crossing && !is_whole
    });
}

impl DataAccesses {
    /// Reads no more in `ir` of a datum than it is long, where the rest is not used.
    pub(super) fn read_in_part(&self, ir: &mut FunctionIr) {
        fn narrow(value: &mut Expr, crossing: &BTreeMap<(u64, u8), u8>) {
            if let Expr::Load { addr, width, .. } = value
                && let Some(kept) = accessed(addr).and_then(|at| crossing.get(&(at, *width)))
            {
                *width = *kept;
            }
            for child in vlk_ir::ir::visit::children_mut(value) {
                narrow(child, crossing);
            }
        }
        if self.crossing.is_empty() {
            return;
        }
        let blocks = ir.code.blocks.iter_mut();
        for stmt in blocks.flat_map(|block| &mut block.stmts) {
            for value in stmt.operands_mut() {
                narrow(value, &self.crossing);
            }
        }
    }

    /// Adds what pointers to data show of the values there.
    pub(super) fn point(&mut self, values: impl Iterator<Item = Access>) {
        let mut added: BTreeMap<(u64, u8), Access> = BTreeMap::new();
        for value in values {
            let (address, width) = (value.address, value.form.width());
            let from = (self.accesses).partition_point(|known| known.address < address);
            let known = (self.accesses[from..].iter_mut())
                .take_while(|known| known.address == address)
                .chain(added.get_mut(&(address, width)))
                .find(|known| known.form.width() == width);
            if let Some(known) = known {
                known.array = known.array.max(value.array);
                known.step = gcd(known.step, value.step);
            } else {
                added.insert((address, width), value);
            }
        }
        self.accesses.extend(added.into_values());
        self.accesses
            .sort_by_key(|access| (access.address, access.form.key()));
    }

    /// Adds how far the copies and fills of all `functions` reach outside the structures. A fill
    /// ends where one of `starts` shows other data.
    pub(super) fn reach<'s>(&mut self, functions: impl Iterator<Item = &'s Own>, starts: &[u64]) {
        let objects: Vec<u64> = self.objects.iter().map(|(start, _)| *start).collect();
        for own in functions {
            let copied = own.reaches.copied.iter();
            let copied = copied.map(|(start, bytes)| (*start, start.saturating_add(*bytes)));
            let filled = own.reaches.filled.iter();
            let filled = filled.flat_map(|fill| copies::filled(fill, starts));
            for (mut from, end) in copied.chain(filled) {
                while from < end {
                    let after = objects.partition_point(|start| *start <= from);
                    let to = objects.get(after).map_or(end, |next| end.min(*next));
                    if !self.in_structure(from) {
                        let known = self.given.entry(from).or_default();
                        *known = (*known).max(to - from);
                    }
                    from = to;
                }
            }
        }
        for (start, bytes) in &self.given {
            let end = start.saturating_add(*bytes);
            match self.extents.last_mut() {
                Some((_, last)) if start < last => *last = end.max(*last),
                _ => self.extents.push((*start, end)),
            }
        }
    }

    /// Whether `address` is in a datum that is a structure.
    #[must_use]
    pub fn in_structure(&self, address: u64) -> bool {
        let after = self.objects.partition_point(|(start, _)| *start <= address);
        let before = after.checked_sub(1).map(|at| self.objects[at]);
        before.is_some_and(|(start, size)| address - start < size)
    }

    /// Those of all `functions`, given in the order of their addresses.
    pub(super) fn of<'s>(pointer: u8, functions: impl Iterator<Item = (u64, &'s Own)>) -> Self {
        let mut accesses: BTreeMap<(u64, u8), Access> = BTreeMap::new();
        let mut tables: BTreeMap<u64, Option<&ConstantTable>> = BTreeMap::new();
        let mut typed = BTreeMap::new();
        let mut distances = BTreeSet::new();
        let mut given: BTreeMap<u64, u64> = BTreeMap::new();
        let mut in_part: BTreeSet<InPart> = BTreeSet::new();
        for (function, own) in functions {
            in_part.extend(&own.in_part);
            for (address, bytes) in &own.given {
                let known = given.entry(*address).or_default();
                *known = (*known).max(*bytes);
            }
            distances.extend(&own.distances);
            let mut last = None;
            for access in &own.accesses {
                let key = (access.address, access.form.key());
                let known = accesses.entry(key).or_insert(*access);
                known.array = known.array.max(access.array);
                known.step = gcd(known.step, access.step);
                known.fills &= access.fills;
                if last.replace(access.address) == Some(access.address) {
                    continue;
                }
                let own = own
                    .tables
                    .iter()
                    .filter(|table| table.address == access.address);
                let own = own.max_by_key(|table| table.values.len());
                let known = tables.entry(access.address).or_insert(own);
                *known = known.zip(own).map(|(known, own)| {
                    if own.values.len() > known.values.len() {
                        own
                    } else {
                        known
                    }
                });
            }
            for (start, ty, size) in &own.typed {
                let known = typed.entry(*start);
                known.or_insert_with(|| (ty.clone(), *size, function));
            }
        }
        add_whole(&mut accesses, &mut in_part);
        begin_after_values(&mut accesses);
        let mut crossing: BTreeMap<(u64, u8), u8> = BTreeMap::new();
        for read in in_part {
            let kept = crossing.entry((read.address, read.bytes)).or_default();
            *kept = read.kept.max(*kept);
        }
        let tables = tables.into_iter();
        Self {
            pointer,
            accesses: accesses.into_values().collect(),
            given,
            crossing,
            objects: Vec::new(),
            extents: Vec::new(),
            distances,
            tables: tables
                .filter_map(|(address, table)| Some((address, table?.clone())))
                .collect(),
            typed,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use vlk_base::target::Isa;
    use vlk_ir::ir::{Block, Call, CallOutput, FloatBits, Operation, RegRef, VARIABLE_BASE};
    use vlk_types::types::Convention;

    const DATA: u64 = 0x5000;

    fn found(isa: Isa, stmts: Vec<Stmt>) -> Vec<(u64, Form, Option<u64>)> {
        let ir = FunctionIr::single_block(isa, stmts);
        let within = |address| (DATA..DATA + 0x1000).contains(&address);
        let own = Own::of(
            &ir,
            &[(DATA, DATA + 0x1000)],
            &within,
            &FxHashMap::default(),
            &|_| Vec::new(),
        );
        let accesses = own.accesses.iter();
        accesses
            .map(|access| (access.address, access.form, access.array))
            .collect()
    }

    fn local(at: u32) -> RegRef {
        RegRef::new(VARIABLE_BASE + at, 64)
    }

    fn word(at: u64) -> Expr {
        Expr::load(Expr::address(DATA + at), 8)
    }

    #[test]
    fn a_value_read_an_address_taken_and_an_index_differ() {
        let index = Expr::bin(BinOp::Shl, Expr::reg(7, 64), Expr::number(2));
        let element = Expr::bin(BinOp::Add, Expr::address(DATA + 0x20), index);
        let stmts = vec![
            Stmt::assign(local(0), word(0)),
            Stmt::store(Expr::reg(7, 64), Expr::address(DATA + 0x10), 8),
            Stmt::store(element, Expr::number(1), 4),
        ];
        assert_eq!(
            found(Isa::X86_64, stmts),
            [
                (DATA, Form::Integer(8), None),
                (DATA + 0x10, Form::Taken, None),
                (DATA + 0x20, Form::Integer(4), Some(0)),
            ]
        );
    }

    #[test]
    fn a_word_stored_in_part_is_whole_unless_other_data_are_in_the_rest() {
        let copied = |then: Vec<Stmt>| {
            let mut stmts = vec![
                Stmt::assign(local(0), Expr::load(Expr::address(DATA), 4)),
                Stmt::store(Expr::reg(7, 64), Expr::reg(VARIABLE_BASE, 64), 2),
            ];
            stmts.extend(then);
            let mut ir = FunctionIr::single_block(Isa::X86_64, stmts);
            let within = |address| (DATA..DATA + 0x1000).contains(&address);
            let own = Own::of(
                &ir,
                &[(DATA, DATA + 0x1000)],
                &within,
                &FxHashMap::default(),
                &|_| Vec::new(),
            );
            let data = DataAccesses::of(8, [(0, &own)].into_iter());
            data.read_in_part(&mut ir);
            let StmtKind::Assign {
                value: Expr::Load { width, .. },
                ..
            } = &ir.code.blocks[0].stmts[0].kind
            else {
                panic!("a read");
            };
            let there = data.accesses.iter().filter(|access| access.address == DATA);
            (there.map(|access| access.form.width()).max(), *width)
        };
        let other = |at| Stmt::store(Expr::address(DATA + at), Expr::number(1), 1);
        assert_eq!(copied(vec![]), (Some(4), 4));
        assert_eq!(copied(vec![other(4)]), (Some(4), 4));
        assert_eq!(copied(vec![other(2)]), (Some(2), 2));
        let whole = Stmt::ret(Expr::reg(VARIABLE_BASE, 64));
        assert_eq!(copied(vec![other(2), whole]), (Some(4), 4));
        let read = Expr::load(Expr::address(DATA), 4);
        let add = vlk_ir::ir::Operation::FloatAdd(Precision::Single);
        let sum = Expr::apply(add, vec![read.clone(), read]);
        let float = Stmt::store(Expr::reg(6, 64), sum, 4);
        assert_eq!(copied(vec![other(2), float]), (Some(4), 4));
    }

    #[test]
    fn a_register_that_holds_a_float_elsewhere_stores_the_integer_it_is_given() {
        let half = Expr::number(0x3f00_0000);
        let add = Operation::FloatAdd(Precision::Single);
        let sum = Expr::apply(add, vec![Expr::reg(VARIABLE_BASE, 32), half]);
        let float = Stmt::assign(RegRef::new(VARIABLE_BASE, 32), sum);
        let store = Stmt::store(Expr::address(DATA), Expr::reg(VARIABLE_BASE, 32), 4);
        let stored = |before: Vec<Stmt>, float_bits: Option<FloatBits>| {
            let blocks = vec![
                Block {
                    start: 0,
                    stmts: before,
                },
                Block {
                    start: 0x10,
                    stmts: vec![store.clone(), float.clone(), Stmt::ret(Expr::number(0))],
                },
            ];
            let mut ir = FunctionIr::new(Isa::Arm32, Convention::Aapcs32, blocks);
            ir.callee_mut(0x100).float_bits = float_bits;
            let within = |address| address == DATA;
            let own = Own::of(
                &ir,
                &[(DATA, DATA + 0x1000)],
                &within,
                &FxHashMap::default(),
                &|_| Vec::new(),
            );
            own.accesses[0].form
        };
        let local = RegRef::new(VARIABLE_BASE, 32);
        let difference = Expr::bin(BinOp::Sub, Expr::reg(5, 32), Expr::reg(6, 32));
        let single = Form::Float(Precision::Single);
        assert_eq!(stored(vec![float.clone()], None), single);
        assert_eq!(
            stored(vec![Stmt::assign(local, Expr::reg(5, 32))], None),
            single
        );
        assert_eq!(
            stored(vec![Stmt::assign(local, difference)], None),
            Form::Integer(4)
        );
        let call = Stmt::from(Call {
            outputs: vec![CallOutput {
                register: 0,
                dest: local,
            }],
            ..Call::to(0x100, Convention::Aapcs32).with_args(Vec::new())
        });
        assert_eq!(stored(vec![call.clone()], None), Form::Integer(4));
        let returned = FloatBits {
            arguments: Vec::new(),
            result: Some(Precision::Single),
        };
        assert_eq!(stored(vec![call], Some(returned)), single);
    }

    #[test]
    fn a_float_packed_into_a_word_is_read_as_one() {
        let single = Expr::reg(VARIABLE_BASE, 32);
        let add = Operation::FloatAdd(Precision::Single);
        let high = Expr::bin(BinOp::Shl, Expr::reg(5, 64), Expr::number(32));
        let low = Expr::bin(BinOp::And, single.clone(), Expr::number(0xffff_ffff));
        let packed = Expr::bin(BinOp::Or, low, high);
        let undefined = Expr::apply(Operation::Undefined, Vec::new());
        let stmts = vec![
            Stmt::store(Expr::address(DATA), undefined, 4),
            Stmt::assign(
                RegRef::new(VARIABLE_BASE, 32),
                Expr::load(Expr::address(DATA), 4),
            ),
            Stmt::assign(local(1), packed),
            Stmt::ret(Expr::apply(add, vec![single.clone(), single])),
        ];
        let forms = found(Isa::Arm32, stmts)
            .into_iter()
            .map(|(_, form, _)| form);
        let float = Form::Float(Precision::Single);
        assert_eq!(forms.collect::<Vec<_>>(), [Form::Integer(4), float]);
    }

    #[test]
    fn what_the_frame_holds_as_a_float_is_stored_as_one() {
        let sp = vlk_arch::arch::stack_pointer(Isa::Arm32);
        let slot = || Expr::bin(BinOp::Sub, Expr::reg(sp, 64), Expr::number(8));
        let add = Operation::FloatAdd(Precision::Single);
        let sum = Expr::apply(add, vec![Expr::reg(5, 32), Expr::reg(6, 32)]);
        let difference = Expr::bin(BinOp::Sub, Expr::reg(5, 32), Expr::reg(6, 32));
        let copied = |held: Vec<Expr>| {
            let held = held.into_iter().map(|value| Stmt::store(slot(), value, 4));
            let copy = Stmt::store(Expr::address(DATA), Expr::load(slot(), 4), 4);
            found(Isa::Arm32, held.chain([copy]).collect())[0].1
        };
        let float = Form::Float(Precision::Single);
        assert_eq!(copied(vec![Expr::number(0), sum.clone()]), float);
        assert_eq!(copied(vec![difference, sum]), Form::Integer(4));
    }

    #[test]
    fn a_number_is_an_address_where_memory_is_accessed() {
        let store = Stmt::store(Expr::number(DATA), Expr::number(DATA + 8), 4);
        assert_eq!(
            found(Isa::Arm32, vec![store]),
            [(DATA, Form::Integer(4), None)]
        );
    }

    #[test]
    fn an_array_begins_after_the_value_its_address_is_in() {
        let begins = |at: u64, width: u8| {
            let scale = Expr::number(width.trailing_zeros().into());
            let index = Expr::bin(BinOp::Shl, Expr::reg(7, 64), scale);
            let element = Expr::bin(BinOp::Add, Expr::address(DATA + at), index);
            let ir = FunctionIr::single_block(
                Isa::X86_64,
                vec![
                    Stmt::store(Expr::address(DATA), Expr::reg(6, 64), 4),
                    Stmt::store(element, Expr::reg(6, 64), width),
                ],
            );
            let own = Own::of(
                &ir,
                &[(DATA, DATA + 0x1000)],
                &|address| address >= DATA,
                &FxHashMap::default(),
                &|_| Vec::new(),
            );
            let data = DataAccesses::of(8, [(0, &own)].into_iter());
            let mut arrays = data.accesses.iter().filter(|access| access.array.is_some());
            arrays.next().map(|access| access.address - DATA)
        };
        for at in 1..=4 {
            assert_eq!(begins(at, 1), Some(4));
        }
        assert_eq!(begins(0, 1), Some(0));
        assert_eq!(begins(2, 2), Some(4));
        assert_eq!(begins(1, 2), Some(1));
    }

    #[test]
    fn an_index_is_seen_through_the_mask_of_a_narrow_address() {
        let sum = Expr::bin(BinOp::Add, Expr::address(DATA), Expr::reg(0, 32));
        let addr = Expr::bin(BinOp::And, sum, Expr::number(0xffff_ffff));
        let stmts = vec![Stmt::assign(RegRef::new(1, 32), Expr::load(addr, 1))];
        assert_eq!(
            found(Isa::Arm32, stmts),
            [(DATA, Form::Integer(1), Some(0))]
        );
    }

    #[test]
    fn an_address_before_the_data_is_a_distance_from_its_start() {
        let before = Expr::address(DATA - 0x10);
        let ir = FunctionIr::single_block(Isa::X86_64, vec![Stmt::ret(before)]);
        let own = Own::of(
            &ir,
            &[(DATA, DATA + 0x1000)],
            &|address| address >= DATA,
            &FxHashMap::default(),
            &|_| Vec::new(),
        );
        assert!(own.accesses.is_empty());
        let distance = Distance {
            start: DATA,
            address: DATA - 0x10,
        };
        assert_eq!(*own.distances, [distance]);
    }

    #[test]
    fn a_copy_reaches_as_far_as_its_words_and_a_fill_to_other_data() {
        let address = |at| Expr::address(DATA + at);
        let pointer = |at| Expr::bin(BinOp::Add, Expr::reg(7, 64), Expr::number(at));
        let extents = |stmts: Vec<Stmt>, starts: &[u64]| {
            let ir = FunctionIr::single_block(Isa::X86_64, stmts);
            let within = |address| (DATA..DATA + 0x1000).contains(&address);
            let ranges = [(DATA, DATA + 0x1000)];
            let own = Own::of(&ir, &ranges, &within, &FxHashMap::default(), &|_| {
                Vec::new()
            });
            let mut data = DataAccesses::of(8, [(0, &own)].into_iter());
            let starts: Vec<u64> = starts.iter().map(|at| DATA + at).collect();
            data.reach([&own].into_iter(), &starts);
            let extents = data.extents.iter();
            extents
                .map(|(from, to)| (from - DATA, to - DATA))
                .collect::<Vec<_>>()
        };
        let copied = |second: u64| {
            vec![
                Stmt::assign(local(0), word(0)),
                Stmt::assign(local(1), word(8)),
                Stmt::store(pointer(0), Expr::reg(local(0).index, 64), 8),
                Stmt::store(pointer(second), Expr::reg(local(1).index, 64), 8),
            ]
        };
        assert_eq!(extents(copied(8), &[0, 8]), [(0, 16)]);
        assert_eq!(extents(copied(16), &[]), []);
        let filled = || [0, 4, 8].map(|at| Stmt::store(address(at), Expr::number(0), 4));
        assert_eq!(extents(filled().to_vec(), &[]), [(0, 12)]);
        assert_eq!(extents(filled().to_vec(), &[0, 4]), [(4, 12)]);
        let [first, second, third] = filled();
        assert_eq!(extents(vec![second, third, first], &[8]), []);
        let text = [(4, 0), (0, 0x6463_6261)].map(|(at, text)| (address(at), text));
        let text = text.map(|(at, text)| Stmt::store(at, Expr::number(text), 4));
        assert_eq!(extents(text.to_vec(), &[]), []);
        let text = [(0, 0x6463_6261, 4), (4, 0x65, 2)];
        let text =
            text.map(|(at, text, width)| Stmt::store(address(at), Expr::number(text), width));
        assert_eq!(extents(text.to_vec(), &[4]), [(0, 6)]);
        let characters = [(DATA, Form::Integer(1), None)];
        assert_eq!(found(Isa::X86_64, text.to_vec()), characters);
        let text = [(6, 0, 1), (0, 0x6463_6261, 4), (4, 0x6665, 2)];
        let text =
            text.map(|(at, text, width)| Stmt::store(address(at), Expr::number(text), width));
        assert_eq!(extents(text.to_vec(), &[]), [(0, 7)]);
    }

    #[test]
    fn the_longest_table_all_readers_know_is_kept() {
        let table = |values: &[u64]| ConstantTable {
            address: DATA,
            width: 4,
            values: values.to_vec(),
        };
        let own = |tables: &[ConstantTable]| Own {
            accesses: [Access {
                address: DATA,
                form: Form::Integer(4),
                array: Some(0),
                step: 4,
                fills: false,
            }]
            .into(),
            in_part: [].into(),
            given: [].into(),
            reaches: Reaches::default(),
            elements: [].into(),
            tables: tables.into(),
            distances: [].into(),
            typed: [].into(),
        };
        let (short, long, none) = (own(&[table(&[1])]), own(&[table(&[1, 2])]), own(&[]));
        let kept = |functions: &[&Own]| {
            let functions = functions.iter().map(|own| (0, *own));
            let data = DataAccesses::of(8, functions);
            data.tables.get(&DATA).map(|table| table.values.len())
        };
        assert_eq!(kept(&[&short, &long]), Some(2));
        assert_eq!(kept(&[&long, &none]), None);
    }
}
