//! What the code of a program does with the data at known addresses: which each function
//! reads, writes or takes the address of, and in what form.

use std::cell::LazyCell;
use std::collections::{BTreeMap, BTreeSet};

use rustc_hash::FxHashMap;
use vlk_arch::arch::RegisterIndex;
use vlk_ir::ir::visit::{address_terms, children, unmasked};
use vlk_ir::ir::{BinOp, ConstantTable, Expr, FunctionIr, Stmt, StmtKind};
use vlk_types::types::{CType, Precision};

use super::shared_structures::data_after;
use crate::types::variables::{MixedAccess, variable_types};
use crate::types::widths::registers_read_narrow;

#[derive(Clone, Copy, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum Form {
    /// Its address is taken, which says nothing of its type.
    Taken,
    /// An integer of so many bytes.
    Integer(u8),
    Float(Precision),
}

impl Form {
    fn of(width: u8, float: Option<Precision>) -> Self {
        match float {
            Some(precision) if precision.bits() == width.saturating_mul(8) => {
                Self::Float(precision)
            }
            _ => Self::Integer(width.min(8)),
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

/// Those of one function.
#[derive(Default, serde::Serialize, serde::Deserialize)]
pub(super) struct Own {
    accesses: Box<[Access]>,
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
    /// In order, each once.
    pub distances: BTreeSet<Distance>,
    /// The longest table of constants at each address where all that access it know one.
    pub tables: BTreeMap<u64, ConstantTable>,
    /// The type and size the debug information gives each datum, and the first function that
    /// accesses it and knows them.
    pub typed: BTreeMap<u64, (CType, u64, u64)>,
}

/// An address as the distance from what is not known of it.
type Place<'a> = (Option<&'a Expr>, i64);

/// What a run of stores does with the bytes it writes.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Written<'a> {
    /// All are the same.
    Filled(u8),
    /// Each comes from as far away.
    Copied(Option<&'a Expr>, i64),
}

/// Stores one after another to bytes next to each other, which are one access of all.
struct Run<'a> {
    written: Written<'a>,
    base: Option<&'a Expr>,
    bytes: std::ops::Range<i64>,
    /// The first value stored, and its width.
    value: (&'a Expr, u8),
    stores: usize,
}

struct Collector<'a> {
    pointer: u8,
    data_ranges: &'a [(u64, u64)],
    is_data: &'a dyn Fn(u64) -> bool,
    /// The registers that hold one address of data wherever they are read.
    held: FxHashMap<RegisterIndex, u64>,
    found: BTreeMap<(u64, u8), Access>,
    distances: BTreeSet<Distance>,
}

fn place(addr: &Expr, pointer: u8) -> Place<'_> {
    let addr = unmasked(addr, u32::from(pointer) * 8);
    match addr {
        Expr::Const(address, _) => (None, *address as i64),
        Expr::Bin {
            op: BinOp::Add,
            lhs,
            rhs,
            ..
        } => match rhs.as_ref() {
            Expr::Const(offset, _) => (Some(lhs), *offset as i64),
            _ => (Some(addr), 0),
        },
        _ => (Some(addr), 0),
    }
}

/// The run that a store of `value` begins, where that is what a fill or a copy stores.
fn stored<'a>(
    addr: &'a Expr,
    value: &'a Expr,
    width: u8,
    pointer: u8,
    loaded: &FxHashMap<RegisterIndex, (&'a Expr, u8)>,
) -> Option<Run<'a>> {
    let (base, start) = place(addr, pointer);
    let from = match value {
        Expr::Load { addr, width, .. } => Some((addr.as_ref(), *width)),
        Expr::Reg { index, .. } => loaded.get(index).copied(),
        _ => None,
    };
    let written = match (value, from) {
        (Expr::Const(value, _), _) => {
            let byte = *value as u8;
            let same = (0..width.min(8)).all(|at| (value >> (u32::from(at) * 8)) as u8 == byte);
            same.then_some(Written::Filled(byte))?
        }
        (_, Some((from, read))) if read == width => {
            let (from, at) = place(from, pointer);
            Written::Copied(from, at.checked_sub(start)?)
        }
        _ => return None,
    };
    Some(Run {
        written,
        base,
        bytes: start..start.checked_add(i64::from(width))?,
        value: (value, width),
        stores: 1,
    })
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

impl<'a> Run<'a> {
    fn continues(&self, next: &Self) -> bool {
        self.written == next.written
            && self.base == next.base
            && next.bytes.start <= self.bytes.end
            && self.bytes.start <= next.bytes.end
    }

    fn with(self, next: Self) -> Self {
        let value = if next.bytes.start < self.bytes.start {
            next.value
        } else {
            self.value
        };
        Self {
            bytes: self.bytes.start.min(next.bytes.start)..self.bytes.end.max(next.bytes.end),
            value,
            stores: self.stores + 1,
            ..self
        }
    }
}

impl Collector<'_> {
    fn add(&mut self, address: u64, form: Form, array: Option<u64>) {
        let access = Access {
            address,
            form,
            array,
        };
        let known = self.found.entry((address, form.key())).or_insert(access);
        known.array = known.array.max(array);
    }

    /// The address of data that `expr` is.
    fn datum(&self, expr: &Expr) -> Option<u64> {
        match expr {
            Expr::Const(address, _) => Some(*address).filter(|address| (self.is_data)(*address)),
            Expr::Reg { index, .. } => self.held.get(index).copied(),
            _ => None,
        }
    }

    /// Notes what `run` did with data as one access.
    fn end(&mut self, run: Option<Run<'_>>, float: &dyn Fn(&Expr) -> Option<Precision>) {
        let Some(run) = run.filter(|run| run.stores > 1) else {
            return;
        };
        let length = (run.bytes.end - run.bytes.start) as u64;
        let read = match run.written {
            Written::Copied(None, away) => run.bytes.start.checked_add(away),
            _ => None,
        };
        let written = run.base.is_none().then_some(run.bytes.start);
        for start in [read, written].into_iter().flatten() {
            if (self.is_data)(start as u64) {
                let (value, width) = run.value;
                self.add(start as u64, Form::of(width, float(value)), Some(length));
            }
        }
    }

    /// The memory of `width` bytes at `addr`.
    fn access(&mut self, addr: &Expr, width: u8, float: &dyn Fn() -> Option<Precision>) {
        let wide = (width > 8).then_some(u64::from(width));
        let addr = unmasked(addr, u32::from(self.pointer) * 8);
        if let Some(address) = self.datum(addr) {
            return self.add(address, Form::of(width, float()), wide);
        }
        let mut terms = Vec::new();
        address_terms(addr, false, self.pointer, &mut terms);
        let base = terms.iter().enumerate().find_map(|(at, (term, negative))| {
            let known = term.place().is_some() || matches!(term, Expr::Reg { .. });
            Some((at, self.datum(term).filter(|_| known && !negative)?))
        });
        let Some((at, start)) = base else {
            return self.value(addr, &|| None);
        };
        terms.remove(at);
        self.add(start, Form::of(width, float()), Some(wide.unwrap_or(0)));
        for (term, _) in terms {
            self.value(term, &|| None);
        }
    }

    fn value(&mut self, value: &Expr, float: &dyn Fn() -> Option<Precision>) {
        match value {
            Expr::Load { addr, width, .. } => self.access(addr, *width, float),
            Expr::Apply { op, args } => {
                for arg in args {
                    self.value(arg, &|| op.argument_precision());
                }
            }
            _ => {
                if let Some(address) = value.place() {
                    if (self.is_data)(address) {
                        self.add(address, Form::Taken, None);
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

impl Own {
    pub(super) fn of(
        ir: &FunctionIr,
        data_ranges: &[(u64, u64)],
        is_data: &dyn Fn(u64) -> bool,
    ) -> Self {
        let returned = ir.held_result();
        let types = LazyCell::new(|| {
            let narrow = registers_read_narrow(ir);
            variable_types(ir, &narrow, returned, MixedAccess::Untyped)
        });
        let mut assigned: FxHashMap<RegisterIndex, Option<u64>> = FxHashMap::default();
        for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
            let value = match &stmt.kind {
                StmtKind::Assign { value, .. } => value.place().filter(|place| is_data(*place)),
                _ => None,
            };
            vlk_ir::ir::visit::for_each_write(stmt, |register| {
                let held = assigned.entry(register).or_insert(value);
                *held = held.filter(|_| *held == value);
            });
        }
        for param in &ir.declaration.params {
            assigned.remove(&param.index);
        }
        let held = assigned.into_iter();
        let pointer = vlk_arch::arch::pointer_bytes(ir.isa);
        let mut found = Collector {
            pointer,
            data_ranges,
            is_data,
            held: held
                .filter_map(|(register, held)| Some((register, held?)))
                .collect(),
            found: BTreeMap::new(),
            distances: BTreeSet::new(),
        };
        let held = |value: &Expr| match value {
            Expr::Reg { index, .. } => types.get(index)?.precision(),
            Expr::Apply { op, .. } => op.result_precision(),
            _ => None,
        };
        let stmts = (ir.code.blocks.iter()).flat_map(|block| {
            (1..)
                .zip(&block.stmts)
                .map(|(next, stmt)| (stmt, &block.stmts[next..]))
        });
        for (stmt, after) in stmts {
            match &stmt.kind {
                StmtKind::Assign { dest, value } => {
                    // The register may hold a float elsewhere only.
                    let float = || {
                        let float = types.get(&dest.index)?.precision()?;
                        (!read_as_integer(after, dest.index)).then_some(float)
                    };
                    found.value(value, &float);
                }
                StmtKind::Store { addr, value, width } => {
                    found.access(addr, *width, &|| held(value));
                    found.value(value, &|| None);
                }
                StmtKind::Ret { value, .. } => found.value(value, &|| returned),
                _ => {
                    let memory = stmt.machine_memory();
                    if let Some((addr, accessed)) = memory {
                        found.access(addr, accessed.element, &|| None);
                    }
                    for operand in stmt.operands() {
                        if memory.is_none_or(|(addr, _)| !std::ptr::eq(addr, operand)) {
                            found.value(operand, &|| None);
                        }
                    }
                }
            }
        }
        for block in &ir.code.blocks {
            let mut loaded: FxHashMap<RegisterIndex, (&Expr, u8)> = FxHashMap::default();
            let mut run: Option<Run<'_>> = None;
            for stmt in &block.stmts {
                match &stmt.kind {
                    StmtKind::Assign { dest, value } => match value {
                        Expr::Load { addr, width, .. } => {
                            loaded.insert(dest.index, (addr, *width));
                        }
                        _ => {
                            loaded.remove(&dest.index);
                        }
                    },
                    StmtKind::Store { addr, value, width } => {
                        let next = stored(addr, value, *width, pointer, &loaded);
                        run = match (run, next) {
                            (Some(run), Some(next)) if run.continues(&next) => Some(run.with(next)),
                            (run, next) => {
                                found.end(run, &held);
                                next
                            }
                        };
                    }
                    _ => {
                        found.end(run.take(), &held);
                        loaded.clear();
                    }
                }
            }
            found.end(run, &held);
        }
        let distances = found.distances.into_iter().collect();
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
            distances,
        }
    }
}

impl DataAccesses {
    /// Those of all `functions`, given in the order of their addresses.
    pub(super) fn of<'s>(pointer: u8, functions: impl Iterator<Item = (u64, &'s Own)>) -> Self {
        let mut accesses: BTreeMap<(u64, u8), Access> = BTreeMap::new();
        let mut tables: BTreeMap<u64, Option<&ConstantTable>> = BTreeMap::new();
        let mut typed = BTreeMap::new();
        let mut distances = BTreeSet::new();
        for (function, own) in functions {
            distances.extend(&own.distances);
            let mut last = None;
            for access in &own.accesses {
                let key = (access.address, access.form.key());
                let known = accesses.entry(key).or_insert(*access);
                known.array = known.array.max(access.array);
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
        let tables = tables.into_iter();
        Self {
            pointer,
            accesses: accesses.into_values().collect(),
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
    use vlk_ir::ir::{RegRef, VARIABLE_BASE};

    const DATA: u64 = 0x5000;

    fn found(isa: Isa, stmts: Vec<Stmt>) -> Vec<(u64, Form, Option<u64>)> {
        let ir = FunctionIr::single_block(isa, stmts);
        let within = |address| (DATA..DATA + 0x1000).contains(&address);
        let own = Own::of(&ir, &[(DATA, DATA + 0x1000)], &within);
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
        let own = Own::of(&ir, &[(DATA, DATA + 0x1000)], &|address| address >= DATA);
        assert!(own.accesses.is_empty());
        let distance = Distance {
            start: DATA,
            address: DATA - 0x10,
        };
        assert_eq!(*own.distances, [distance]);
    }

    #[test]
    fn words_copied_one_after_another_are_one_access() {
        let copy = |at| Stmt::store(Expr::address(DATA + 0x40 + at), word(at), 8);
        assert_eq!(
            found(Isa::X86_64, vec![copy(0), copy(8)]),
            [
                (DATA, Form::Integer(8), Some(16)),
                (DATA + 8, Form::Integer(8), None),
                (DATA + 0x40, Form::Integer(8), Some(16)),
                (DATA + 0x48, Form::Integer(8), None),
            ]
        );
        let apart = vec![copy(0), copy(16)];
        assert!(
            found(Isa::X86_64, apart)
                .iter()
                .all(|(.., array)| array.is_none())
        );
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
            }]
            .into(),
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
