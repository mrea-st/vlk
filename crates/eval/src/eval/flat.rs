//! The statements of a block as one list of operations, which a machine runs several times faster
//! than it follows their expressions.

use std::cell::Cell;
use std::ops::{Range, RangeInclusive};

use rustc_hash::FxHashSet;

use vlk_analysis::lift::execution::ADDRESS;
use vlk_analysis::ssa::ranges::Fact;
use vlk_arch::arch::RegisterIndex;
use vlk_base::target::Isa;
use vlk_ir::ir::semantics::{self, mask};
use vlk_ir::ir::{BinOp, Block, Cond, Expr, Operation, Select, Stmt, StmtKind};

use super::emulation::Memory;
use super::machine::Machine;
use super::nan;
use super::registers::RegisterFile;

/// Where an operation puts its result.
type Place = u16;

#[derive(Clone, Copy)]
enum Operand {
    Place(Place),
    Constant(u64),
    /// The bits of a register that the mask has.
    Register(RegisterIndex, u64),
}

#[derive(Clone, Copy)]
struct Condition {
    cond: Cond,
    bits: u32,
    left: Operand,
    right: Operand,
}

/// Where a jump leads to: a block of the same code by its number, or an address.
#[derive(Clone, Copy)]
pub(super) enum Target {
    Block(usize),
    Address(u64),
}

enum Step {
    Copy {
        to: Place,
        value: Operand,
    },
    /// The bits of the result that the mask has.
    Binary {
        to: Place,
        op: BinOp,
        bits: u32,
        left: Operand,
        right: Operand,
        mask: u64,
    },
    Load {
        to: Place,
        address: Operand,
        width: u8,
        signed: bool,
    },
    SignExtend {
        to: Place,
        value: Operand,
        bits: u32,
    },
    /// The arguments are in the places from `first`.
    Apply {
        to: Place,
        op: Operation,
        first: Place,
        count: Place,
    },
    /// Goes on at `next` unless the condition holds.
    Unless {
        condition: Condition,
        next: usize,
    },
    Skip {
        next: usize,
    },
    Assign {
        register: RegisterIndex,
        mask: u64,
        value: Operand,
    },
    /// The register has no value.
    Forget(RegisterIndex),
    Store {
        address: Operand,
        value: Operand,
        width: u8,
    },
    Branch {
        condition: Condition,
        target: Target,
    },
    Jump(Target),
}

/// A statement of a block.
struct Part {
    /// Where its operations begin; those of the next statement follow them.
    begin: usize,
    /// How many of the statements before it are no addresses of instructions.
    before: usize,
    /// The address of its instruction.
    address: u64,
    /// Which run it is in, unless only its expressions can tell what it does.
    run: Option<usize>,
}

/// Statements in a row that are operations.
struct Run {
    end: usize,
    /// The registers it reads.
    reads: Vec<RegisterIndex>,
}

pub(super) struct Flat {
    steps: Vec<Step>,
    parts: Vec<Part>,
    runs: Vec<Run>,
    /// How many places the operations of one statement need.
    places: usize,
    /// From the lowest address of its instructions to the highest.
    pub(super) addresses: RangeInclusive<u64>,
    /// Whether each of its statements ran once.
    pub(super) ran: Cell<bool>,
}

/// Where a run ended.
pub(super) struct End {
    /// The first statement that was not run.
    pub(super) statement: usize,
    /// The jump before it.
    pub(super) jump: Option<Target>,
}

impl Flat {
    /// `target` tells where a jump to an address leads.
    pub(super) fn of(block: &Block, isa: Isa, target: impl Fn(u64) -> Target) -> Self {
        let mut flat = Self {
            steps: Vec::new(),
            parts: Vec::with_capacity(block.stmts.len() + 1),
            runs: Vec::new(),
            places: 0,
            addresses: block.start..=block.start,
            ran: Cell::new(false),
        };
        let mut address = block.start;
        let (mut low, mut high) = (address, address);
        let mut before = 0;
        let mut reads = FxHashSet::default();
        for (statement, stmt) in block.stmts.iter().enumerate() {
            let begin = flat.steps.len();
            let mut writer = Writer {
                isa,
                steps: &mut flat.steps,
                places: 0,
            };
            let marker = instruction(stmt);
            address = marker.unwrap_or(address);
            (low, high) = (low.min(address), high.max(address));
            let known = marker.is_some() || writer.statement(stmt, &target).is_some();
            flat.places = flat.places.max(usize::from(writer.places));
            if !known {
                flat.steps.truncate(begin);
            }
            let follows = flat.parts.last().is_some_and(|part| part.run.is_some());
            if known && !follows {
                flat.runs.push(Run {
                    end: 0,
                    reads: Vec::new(),
                });
            }
            if let (true, Some(run)) = (known, flat.runs.last_mut()) {
                run.end = statement + 1;
                if marker.is_none() {
                    vlk_ir::ir::visit::collect_statement_reads(stmt, &mut reads);
                }
            }
            if let (false, Some(run)) = (known, flat.runs.last_mut()) {
                run.reads.extend(reads.drain());
            }
            flat.parts.push(Part {
                begin,
                before,
                address,
                run: known.then(|| flat.runs.len() - 1),
            });
            before += usize::from(marker.is_none());
        }
        if let Some(run) = flat.runs.last_mut() {
            run.reads.extend(reads);
        }
        flat.parts.push(Part {
            begin: flat.steps.len(),
            before,
            address,
            run: None,
        });
        flat.addresses = low..=high;
        flat
    }

    /// How many statements there are from `range.start` to `range.end`, and how many addresses of
    /// instructions.
    pub(super) fn count(&self, range: Range<usize>) -> (usize, usize) {
        let statements = self.parts[range.end].before - self.parts[range.start].before;
        (statements, range.len() - statements)
    }

    /// The instruction that statement is of.
    pub(super) fn address(&self, statement: usize) -> u64 {
        self.parts[statement].address
    }

    /// Where the run ends that statement is in.
    pub(super) fn end(&self, statement: usize) -> Option<usize> {
        Some(self.runs[self.parts[statement].run?].end)
    }
}

/// The address a statement gives to those after it.
pub(super) fn instruction(stmt: &Stmt) -> Option<u64> {
    match &stmt.kind {
        StmtKind::Assign {
            dest,
            value: Expr::Const(address, _),
            ..
        } if dest.index == ADDRESS => Some(*address),
        _ => None,
    }
}

/// Writes the operations of one statement, none for what only the expression can tell.
struct Writer<'a> {
    isa: Isa,
    steps: &'a mut Vec<Step>,
    places: Place,
}

impl Writer<'_> {
    fn statement(&mut self, stmt: &Stmt, target: impl Fn(u64) -> Target) -> Option<()> {
        let step = match &stmt.kind {
            StmtKind::Assign {
                dest,
                value:
                    Expr::Apply {
                        op: Operation::Undefined,
                        ..
                    },
                ..
            } => Step::Forget(dest.index),
            StmtKind::Assign { dest, value, .. } => Step::Assign {
                register: dest.index,
                mask: mask(u32::from(dest.width)),
                value: self.operand(value)?,
            },
            StmtKind::Store {
                addr, value, width, ..
            } => Step::Store {
                address: self.operand(addr)?,
                value: self.operand(value)?,
                width: *width,
            },
            StmtKind::Brif {
                cond,
                width,
                lhs,
                rhs,
                target: to,
                ..
            } => Step::Branch {
                condition: self.condition(*cond, *width, lhs, rhs)?,
                target: target(*to),
            },
            StmtKind::Br { target: to, .. } => Step::Jump(target(*to)),
            _ => return None,
        };
        self.steps.push(step);
        Some(())
    }

    fn condition(&mut self, cond: Cond, width: u8, lhs: &Expr, rhs: &Expr) -> Option<Condition> {
        Some(Condition {
            cond,
            bits: u32::from(width),
            left: self.operand(lhs)?,
            right: self.operand(rhs)?,
        })
    }

    fn place(&mut self) -> Option<Place> {
        let place = self.places;
        self.places = place.checked_add(1)?;
        Some(place)
    }

    fn operand(&mut self, expr: &Expr) -> Option<Operand> {
        let step = match expr {
            Expr::Const(value, _) => return Some(Operand::Constant(*value)),
            Expr::Reg { index, width } => {
                let narrow = vlk_arch::arch::narrow_registers(self.isa).contains(index);
                let width = u32::from(*width).min(if narrow { 32 } else { 64 });
                return Some(Operand::Register(*index, mask(width)));
            }
            Expr::Bin {
                op,
                width,
                lhs,
                rhs,
                ..
            } => {
                let (left, right) = (self.operand(lhs)?, self.operand(rhs)?);
                let bits = u32::from(*width);
                if let (BinOp::And, Operand::Constant(wanted)) = (op, right)
                    && let Some(part) = self.part(left, wanted & mask(bits))
                {
                    return Some(part);
                }
                Step::Binary {
                    to: self.place()?,
                    op: *op,
                    bits,
                    left,
                    right,
                    mask: mask(bits),
                }
            }
            Expr::Load {
                addr,
                width,
                signed,
            } => Step::Load {
                address: self.operand(addr)?,
                to: self.place()?,
                width: *width,
                signed: *signed,
            },
            Expr::SignExtend { value, width } => Step::SignExtend {
                value: self.operand(value)?,
                to: self.place()?,
                bits: u32::from(*width) * 8,
            },
            Expr::Select(select) => return self.select(select),
            Expr::Apply { op, args } => {
                if *op == Operation::Undefined
                    || op.is_approximate()
                    || nan::x87(*op, args).is_some()
                {
                    return None;
                }
                let values: Vec<Operand> = (args.iter())
                    .map(|arg| self.operand(arg))
                    .collect::<Option<_>>()?;
                let first = self.places;
                for value in values {
                    let to = self.place()?;
                    self.steps.push(Step::Copy { to, value });
                }
                Step::Apply {
                    op: *op,
                    first,
                    count: self.places - first,
                    to: self.place()?,
                }
            }
        };
        self.steps.push(step);
        Some(Operand::Place(self.places - 1))
    }

    /// The `wanted` bits of `value`, where that takes no further operation: an expression has
    /// one use for what each of its parts gives.
    fn part(&mut self, value: Operand, wanted: u64) -> Option<Operand> {
        match value {
            Operand::Register(index, mask) => Some(Operand::Register(index, mask & wanted)),
            Operand::Place(place) => match self.steps.last_mut()? {
                Step::Binary { to, mask, .. } if *to == place => {
                    *mask &= wanted;
                    Some(value)
                }
                _ => None,
            },
            Operand::Constant(_) => None,
        }
    }

    /// Only the value chosen is computed: the other may be a load that fails.
    fn select(&mut self, select: &Select) -> Option<Operand> {
        let condition = self.condition(select.cond, select.width, &select.lhs, &select.rhs)?;
        let to = self.place()?;
        let choice = self.steps.len();
        self.steps.push(Step::Skip { next: 0 });
        let value = self.operand(&select.then)?;
        self.steps.push(Step::Copy { to, value });
        let end = self.steps.len();
        self.steps.push(Step::Skip { next: 0 });
        self.steps[choice] = Step::Unless {
            condition,
            next: self.steps.len(),
        };
        let value = self.operand(&select.els)?;
        self.steps.push(Step::Copy { to, value });
        self.steps[end] = Step::Skip {
            next: self.steps.len(),
        };
        Some(Operand::Place(to))
    }
}

/// A register an instruction assigned, with the value it had and what was known of it.
pub(super) type Overwritten = (RegisterIndex, Option<u64>, Option<Fact>);

/// What a run changes besides the memory of its machine.
pub(super) struct Around<'a> {
    /// The registers of which something is known, but no value.
    pub(super) unknown: &'a mut RegisterFile<Fact>,
    pub(super) places: &'a mut Vec<u64>,
    /// What the registers held before the current instruction, where that is asked for.
    pub(super) overwritten: Option<&'a mut Vec<Overwritten>>,
    /// A write there ends the run.
    pub(super) watched: Option<&'a RangeInclusive<u64>>,
}

impl Machine<Memory<'_>> {
    /// Runs the statements from `statement` to the end of their run, to a jump, or to one that
    /// fails or reads what is not known: that one has changed nothing, and its expressions tell
    /// what happens.
    pub(super) fn run(&mut self, flat: &Flat, statement: usize, around: Around<'_>) -> End {
        let Around {
            unknown,
            places,
            mut overwritten,
            watched,
        } = around;
        let stopped = |statement| End {
            statement,
            jump: None,
        };
        let Some(run) = flat.parts[statement].run.map(|run| &flat.runs[run]) else {
            return stopped(statement);
        };
        let all_known = unknown.is_empty();
        if !all_known && run.reads.iter().any(|register| unknown.contains(*register)) {
            return stopped(statement);
        }
        if places.len() < flat.places {
            places.resize(flat.places, 0);
        }
        let mut statement = statement;
        while statement < run.end {
            let part = &flat.parts[statement];
            let end = flat.parts[statement + 1].begin;
            // Only the address of an instruction takes no operation.
            if let Some(overwritten) = &mut overwritten
                && part.begin == end
            {
                overwritten.clear();
            }
            let mut at = part.begin;
            while at < end {
                let step = &flat.steps[at];
                at += 1;
                macro_rules! get {
                    ($operand:expr) => {
                        match $operand {
                            Operand::Place(place) => places[usize::from(place)],
                            Operand::Constant(value) => value,
                            Operand::Register(index, mask) => match self.registers.get(index) {
                                Some(value) => value & mask,
                                None => return stopped(statement),
                            },
                        }
                    };
                }
                macro_rules! holds {
                    ($condition:expr) => {{
                        let (left, right) = (get!($condition.left), get!($condition.right));
                        semantics::holds($condition.cond, left, right, $condition.bits)
                    }};
                }
                match *step {
                    Step::Copy { to, value } => places[usize::from(to)] = get!(value),
                    Step::Binary {
                        to,
                        op,
                        bits,
                        left,
                        right,
                        mask,
                    } => {
                        let (left, right) = (get!(left), get!(right));
                        // The low bits of these depend on no higher ones.
                        let value = match op {
                            BinOp::Add => left.wrapping_add(right),
                            BinOp::Sub => left.wrapping_sub(right),
                            BinOp::And => left & right,
                            BinOp::Or => left | right,
                            BinOp::Xor => left ^ right,
                            _ => match semantics::scalar(op, left, right, bits) {
                                Some(value) => value,
                                None => return stopped(statement),
                            },
                        };
                        places[usize::from(to)] = value & mask;
                    }
                    Step::Load {
                        to,
                        address,
                        width,
                        signed,
                    } => {
                        let value = self.load(get!(address), width);
                        if self.space.failed() {
                            return stopped(statement);
                        }
                        places[usize::from(to)] = if signed {
                            semantics::sign_extend(value, u32::from(width) * 8) as u64
                        } else {
                            value
                        };
                    }
                    Step::SignExtend { to, value, bits } => {
                        places[usize::from(to)] = semantics::sign_extend(get!(value), bits) as u64;
                    }
                    Step::Apply {
                        to,
                        op,
                        first,
                        count,
                    } => {
                        let first = usize::from(first);
                        let values = &places[first..first + usize::from(count)];
                        if semantics::faults(op, values) {
                            return stopped(statement);
                        }
                        let value = semantics::apply(op, values);
                        places[usize::from(to)] = nan::result(self.isa, op, values, value);
                    }
                    Step::Unless { condition, next } => {
                        if !holds!(condition) {
                            at = next;
                        }
                    }
                    Step::Skip { next } => at = next,
                    Step::Assign {
                        register,
                        mask,
                        value,
                    } => {
                        let value = get!(value);
                        if let Some(overwritten) = &mut overwritten {
                            let fact = unknown.get(register);
                            overwritten.push((register, self.registers.get(register), fact));
                        }
                        self.registers.insert(register, value & mask);
                        if !all_known {
                            unknown.remove(register);
                        }
                    }
                    Step::Forget(register) => {
                        if let Some(overwritten) = &mut overwritten {
                            let fact = unknown.get(register);
                            overwritten.push((register, self.registers.get(register), fact));
                        }
                        self.registers.remove(register);
                        unknown.remove(register);
                    }
                    Step::Store {
                        address,
                        value,
                        width,
                    } => {
                        let address = get!(address);
                        self.store(address, get!(value), width);
                        if self.space.failed() {
                            return stopped(statement);
                        }
                        let last = address.wrapping_add(u64::from(width) - 1);
                        if let Some(watched) = watched
                            && address <= *watched.end()
                            && last >= *watched.start()
                        {
                            return stopped(statement + 1);
                        }
                    }
                    Step::Branch { condition, target } => {
                        if holds!(condition) {
                            return End {
                                statement: statement + 1,
                                jump: Some(target),
                            };
                        }
                    }
                    Step::Jump(target) => {
                        return End {
                            statement: statement + 1,
                            jump: Some(target),
                        };
                    }
                }
            }
            statement += 1;
        }
        stopped(statement)
    }
}
