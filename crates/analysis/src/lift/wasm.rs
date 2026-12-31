//! Lifts WebAssembly code. Each local and each operand stack slot is a
//! register of its own, the slot by its height, so the stack's values move
//! as registers do; branches carry their values from the slots they are in
//! to those their label expects. A call passes its arguments in the
//! transfer registers and gets its results back in them.

pub mod decode;
mod opcodes;
pub mod text;
mod vector;

use std::collections::BTreeSet;
use vlk_arch::arch::RegisterIndex;

use rustc_hash::FxHashMap;
use vlk_arch::arch::wasm::{LOCAL0, SP, UPPER};
use vlk_ir::ir::{
    AtomicOp, BinOp, Block, Call, CallOutput, Cond, Expr, Limit, MachineInstruction, Operation,
    Ordering, RegRef, Rounding, Stmt, StmtKind, Unrepresentable,
};
use vlk_loader::loader::wasm::{FuncType, Module, ValType};
use vlk_program::program::Program;
use vlk_types::types::{CType, CallKind, Convention, Precision, Registers};

pub use decode::references;
use decode::{Instruction, Op, Target, Whole};
use opcodes::{Meaning, Relation, Row};
use vector::{parts, transfers};

pub(super) struct Lifter<'a> {
    out: super::Emitter,
    program: &'a Program,
    module: &'a Module,
    results: Vec<ValType>,
    locals: RegisterIndex,
}

/// A call made as `ty` says: its arguments in the transfer registers, its
/// results taken from them. A callee whose summary knows what it changes
/// changes only that; no code reads another transfer register after it.
pub(crate) fn call(
    kind: CallKind,
    target: Option<u64>,
    through: Option<Expr>,
    ty: &FuncType,
    clobbers: Option<Registers>,
) -> Stmt {
    let args: Vec<Expr> = transfers(&ty.params)
        .map(|(register, ..)| Expr::reg(register.index, register.width))
        .collect();
    let outputs: Vec<CallOutput> = transfers(&ty.results)
        .map(|(dest, ..)| CallOutput {
            register: dest.index,
            dest,
        })
        .collect();
    let transferred = args.len().max(outputs.len()) as RegisterIndex;
    Stmt {
        at: None,
        kind: StmtKind::Call(Box::new(Call {
            target,
            through,
            args: Some(args),
            floats_named: true,
            outputs,
            clobbers: clobbers.or_else(|| Some((0..transferred).collect())),
            ..Call::new(kind, Convention::Wasm)
        })),
    }
}

/// An instruction of a listing.
pub struct Line {
    pub pc: u64,
    /// The address after it.
    pub next: u64,
    pub text: String,
    /// The function it calls directly.
    pub called: Option<u64>,
    /// Whether the code after it is not reached from it: a return, a tail
    /// call, a trap or an unconditional branch.
    pub exits: bool,
}

/// Whether the code after `op` is not reached from it.
fn exits(op: &Op) -> bool {
    matches!(
        op,
        Op::Unreachable
            | Op::Br(_)
            | Op::BrTable(..)
            | Op::Return
            | Op::ReturnCall(_)
            | Op::ReturnCallIndirect(..)
    )
}

/// The instructions of the function whose entry is at `addr`, then the
/// reason decoding stopped early, if it did. The entry's own line lists the
/// locals the body declares.
#[must_use]
pub fn listing(module: &Module, bytes: &[u8], addr: u64) -> (Vec<Line>, Option<String>) {
    let (decoded, stop) = decode::decode(module, bytes, addr);
    let lines = decoded
        .iter()
        .map(|d| {
            let op = &d.instruction.op;
            let called = match op {
                Op::Call(function) | Op::ReturnCall(function) => module
                    .functions
                    .get(*function as usize)
                    .map(|(_, address)| *address),
                _ => None,
            };
            Line {
                pc: d.pc,
                next: d.next,
                text: text::text(op),
                called,
                exits: exits(op),
            }
        })
        .collect();
    (lines, stop)
}

/// The C type of what a function of type `ty` returns; none for more than
/// one value.
#[must_use]
pub fn result_type(ty: &FuncType) -> Option<CType> {
    match ValType::in_registers(&ty.results).as_slice() {
        [] => Some(CType::Void),
        [ValType::I32] => Some(CType::I32),
        [ValType::I64] => Some(CType::I64),
        [ValType::F32] => Some(CType::Named("float".to_owned())),
        [ValType::F64] => Some(CType::Named("double".to_owned())),
        _ => None,
    }
}

/// The tables the module's code writes; none where some of it does not decode.
fn written_tables(program: &Program, module: &Module) -> Option<BTreeSet<u32>> {
    let image = program.image();
    let mut written = BTreeSet::new();
    for (_, address) in &module.functions[module.imported_functions..] {
        let size = image.functions.get(address)?.size?;
        decode::written_tables(image.read_vaddr(*address, size)?, &mut written)?;
    }
    Some(written)
}

fn precision(bits: u8) -> Precision {
    if bits == 32 {
        Precision::Single
    } else {
        Precision::Double
    }
}

fn choose(test: Expr, then: Expr, els: Expr) -> Expr {
    Expr::select(Cond::Ne, 32, test, Expr::number(0), then, els)
}

/// The number of a block inside the instruction at `pc`: none of its bytes
/// but the first begins an instruction.
fn inside(pc: u64, number: u64) -> u64 {
    pc + 1 + number
}

impl<'a> Lifter<'a> {
    pub(super) fn new(program: &'a Program, module: &'a Module, addr: u64) -> Self {
        Self {
            out: super::Emitter::default(),
            program,
            module,
            results: module
                .type_at(addr)
                .map(|ty| ty.results.clone())
                .unwrap_or_default(),
            locals: 0,
        }
    }

    fn local(index: u32) -> RegisterIndex {
        LOCAL0 + index as RegisterIndex
    }

    fn slot(&self, height: u32) -> RegisterIndex {
        LOCAL0 + self.locals + height as RegisterIndex
    }

    fn read(&self, height: u32, bits: u8) -> Expr {
        Expr::reg(self.slot(height), bits)
    }

    fn assign(&mut self, index: RegisterIndex, width: u8, value: Expr) {
        self.out
            .stmts
            .push(Stmt::assign(RegRef { index, width }, value));
    }

    fn set(&mut self, height: u32, width: u8, value: Expr) {
        self.assign(self.slot(height), width, value);
    }

    /// What the function returns, from the transfer registers.
    fn returned(&self) -> Expr {
        let mut values: Vec<Expr> = transfers(&self.results)
            .map(|(register, ..)| Expr::reg(register.index, register.width))
            .collect();
        match values.len() {
            0 => Expr::number(0),
            1 => values.remove(0),
            _ => Expr::apply(Operation::Results, values),
        }
    }

    /// Returns the values on top of a stack `height` high.
    fn return_from(&self, height: u32) -> Vec<Stmt> {
        let below = height - self.results.len() as u32;
        let mut stmts: Vec<Stmt> = transfers(&self.results)
            .map(|(register, position, part)| {
                let from = self.slot(below + position) + part;
                Stmt::assign(register, Expr::reg(from, register.width))
            })
            .collect();
        stmts.push(Stmt::ret(self.returned()));
        stmts
    }

    /// The statements that take a branch to `target` from a stack `height`
    /// high, the values it carries on top.
    fn branch(&self, target: &Target<'_>, height: u32) -> Vec<Stmt> {
        let Some(address) = target.address else {
            return self.return_from(height);
        };
        let moves = target.moves().flat_map(|(from, to, ty)| {
            parts(self.slot(to), ty)
                .zip(parts(self.slot(from), ty))
                .map(|(dest, from)| Stmt::assign(dest, Expr::reg(from.index, from.width)))
        });
        moves.chain([Stmt::branch(address)]).collect()
    }

    /// Where a branch to `target` goes at once, or the block at `at` that
    /// first moves the values it carries.
    fn landing(&mut self, target: &Target<'_>, height: u32, at: u64) -> u64 {
        match target.address {
            Some(address) if target.in_place() => address,
            _ => {
                let stmts = self.branch(target, height);
                self.extra_block(at, stmts);
                at
            }
        }
    }

    /// A block of its own at `start`, an address inside the instruction.
    fn extra_block(&mut self, start: u64, stmts: Vec<Stmt>) {
        self.out
            .extra
            .push((Block { start, stmts }, super::carry::Exit::default()));
    }

    /// Runs `body` as often as the register `count` says, then goes on at
    /// `next`: blocks inside the instruction at `pc`.
    fn repeat(&mut self, count: RegisterIndex, pc: u64, next: u64, mut body: Vec<Stmt>) {
        let (head, left) = (inside(pc, 0), Expr::reg(count, 32));
        self.out.stmts.push(Stmt::branch(head));
        let done = Stmt::branch_if(Cond::Eq, 32, left.clone(), Expr::number(0), next);
        self.extra_block(head, vec![done]);
        body.push(Stmt::assign(
            RegRef {
                index: count,
                width: 32,
            },
            Expr::bin(BinOp::Sub, left, Expr::number(1)),
        ));
        body.push(Stmt::branch(head));
        self.extra_block(inside(pc, 1), body);
    }

    /// A call of a function of the type `ty`, its arguments on top of a stack
    /// `height` high, or with `tail` a jump to it; whether it is one.
    fn call(
        &mut self,
        tail: bool,
        target: Option<u64>,
        through: Option<Expr>,
        ty: u32,
        height: u32,
    ) -> bool {
        let module = self.module;
        let ty = &module.types[ty as usize];
        let below = height - ty.params.len() as u32;
        for (register, position, part) in transfers(&ty.params) {
            let from = self.slot(below + position) + part;
            self.assign(
                register.index,
                register.width,
                Expr::reg(from, register.width),
            );
        }
        let kind = if tail {
            CallKind::Tail
        } else {
            CallKind::Invoke
        };
        self.out.stmts.push(call(kind, target, through, ty, None));
        if tail {
            self.out.stmts.push(Stmt::ret(self.returned()));
            return true;
        }
        for (register, position, part) in transfers(&ty.results) {
            let to = self.slot(below + position) + part;
            let value = Expr::reg(register.index, register.width);
            self.assign(to, register.width, value);
        }
        false
    }

    /// The function of type `ty` that a call through `index` of `table` reaches, where the
    /// block sets the index to a constant and nothing changes the table.
    fn element(&self, table: u32, index: Expr, ty: u32) -> Option<u64> {
        let mut index = index;
        for stmt in self.out.stmts.iter().rev() {
            let Expr::Reg { index: read, .. } = index else {
                break;
            };
            match &stmt.kind {
                StmtKind::Assign { dest, value } if dest.index == read => index = value.clone(),
                _ if vlk_ir::ir::visit::statement_writes_register(stmt, read) => return None,
                _ => {}
            }
        }
        let Expr::Const(index, _) = index else {
            return None;
        };
        let target = self.module.element(table, index as u32)?;
        // A call of a function of another type traps.
        if self.module.type_at(target)? != self.module.types.get(ty as usize)? {
            return None;
        }
        let written = self
            .program
            .facts()
            .written_tables
            .get_or_init(|| written_tables(self.program, self.module));
        (!written.as_ref()?.contains(&table)).then_some(target)
    }

    fn unsupported(&mut self, op: &Op, writes: Vec<RegisterIndex>) {
        self.out.stmts.push(Stmt {
            at: None,
            kind: StmtKind::Unsupported {
                text: text::text(op),
                writes: Some(writes),
                reads: None,
            },
        });
    }

    /// Lifts `instruction` at `pc`; whether it ends the block.
    fn instruction(&mut self, instruction: &Instruction<'_>, pc: u64) -> bool {
        if !instruction.live {
            return false;
        }
        let h = instruction.height;
        let whole = instruction.whole;
        let width = if whole == Whole::Yes {
            64
        } else {
            instruction.width
        };
        match &instruction.op {
            Op::Entry { params, locals } => {
                self.locals = locals.len() as RegisterIndex;
                let (params, others) = locals.split_at(*params);
                for (register, local, part) in transfers(params) {
                    let value = Expr::reg(register.index, register.width);
                    self.assign(Self::local(local) + part, register.width, value);
                }
                for (local, ty) in (params.len() as u32..).zip(others) {
                    for part in parts(Self::local(local), *ty) {
                        self.assign(part.index, part.width, Expr::number(0));
                    }
                }
                false
            }
            Op::Unreachable => {
                self.out.stmts.push(Stmt::trap());
                true
            }
            Op::Nop | Op::Block(_) | Op::Loop(_) | Op::Drop => false,
            Op::If(_) => {
                self.out.stmts.push(Stmt::branch_if(
                    Cond::Eq,
                    32,
                    self.read(h - 1, 32),
                    Expr::number(0),
                    instruction.targets[0].address.unwrap_or(instruction.next),
                ));
                true
            }
            Op::Else | Op::Br(_) => {
                let stmts = self.branch(&instruction.targets[0], h);
                self.out.stmts.extend(stmts);
                true
            }
            Op::End => match instruction.targets.first() {
                Some(_) => {
                    let stmts = self.return_from(h);
                    self.out.stmts.extend(stmts);
                    true
                }
                None => false,
            },
            Op::BrIf(_) => {
                let taken = self.landing(&instruction.targets[0], h - 1, inside(pc, 0));
                let (condition, never) = (self.read(h - 1, 32), Expr::number(0));
                if self.out.extra.is_empty() {
                    let branch = Stmt::branch_if(Cond::Ne, 32, condition, never, taken);
                    self.out.stmts.push(branch);
                } else {
                    // The values move only where the branch is taken.
                    let skip = Stmt::branch_if(Cond::Eq, 32, condition, never, instruction.next);
                    self.out.stmts.push(skip);
                }
                true
            }
            Op::BrTable(cases, default) => {
                let mut landings = FxHashMap::default();
                let mut addresses = Vec::new();
                let mut targets = (0..).zip(&instruction.targets);
                for label in cases.iter().chain([default]) {
                    let address = *landings.entry(*label).or_insert_with(|| {
                        let (number, target) = targets.next().expect("a target for each label");
                        self.landing(target, h - 1, inside(pc, number))
                    });
                    addresses.push(address);
                }
                let default = addresses.pop();
                self.out.stmts.push(Stmt {
                    at: None,
                    kind: StmtKind::Switch {
                        width: 32,
                        index: self.read(h - 1, 32),
                        cases: (0..).zip(addresses).collect(),
                        default,
                        open: false,
                    },
                });
                true
            }
            Op::Return => {
                let stmts = self.return_from(h);
                self.out.stmts.extend(stmts);
                true
            }
            Op::Call(function) | Op::ReturnCall(function) => {
                let (ty, target) = self.module.functions[*function as usize];
                let tail = matches!(instruction.op, Op::ReturnCall(_));
                self.call(tail, Some(target), None, ty, h)
            }
            Op::CallIndirect(ty, table) | Op::ReturnCallIndirect(ty, table) => {
                let tail = matches!(instruction.op, Op::ReturnCallIndirect(..));
                if let Some(target) = self.element(*table, self.read(h - 1, 32), *ty) {
                    return self.call(tail, Some(target), None, *ty, h - 1);
                }
                // A C function pointer indexes the first table.
                if *table != 0 {
                    let FuncType { params, results } = &self.module.types[*ty as usize];
                    let below = h - 1 - params.len() as u32;
                    let writes = transfers(results)
                        .map(|(register, position, part)| {
                            if tail {
                                register.index
                            } else {
                                self.slot(below + position) + part
                            }
                        })
                        .collect();
                    self.unsupported(&instruction.op, writes);
                    if tail {
                        self.out.stmts.push(Stmt::ret(self.returned()));
                    }
                    return tail;
                }
                let through = self.read(h - 1, 32);
                self.call(tail, None, Some(through), *ty, h - 1)
            }
            Op::Select if width == 128 => {
                let test = self.read(h - 1, 32);
                let (a, b) = (self.vector_at(h - 3), self.vector_at(h - 2));
                let value = (choose(test.clone(), a.0, b.0), choose(test, a.1, b.1));
                self.set_vector(h - 3, value, h);
                false
            }
            Op::LocalGet(local) if width == 128 => {
                let from = Self::local(*local);
                let value = (Expr::reg(from, 64), Expr::reg(from + UPPER, 64));
                self.set_vector(h, value, h);
                false
            }
            Op::LocalSet(local) | Op::LocalTee(local) if width == 128 => {
                let (low, high) = self.vector_at(h - 1);
                self.assign(Self::local(*local), 64, low);
                self.assign(Self::local(*local) + UPPER, 64, high);
                false
            }
            // A global has room for 64 bits.
            Op::GlobalGet(_) if width == 128 => {
                let slot = self.slot(h);
                self.unsupported(&instruction.op, vec![slot, slot + UPPER]);
                false
            }
            Op::GlobalSet(_) if width == 128 => {
                self.unsupported(&instruction.op, Vec::new());
                false
            }
            Op::Select => {
                let value = choose(
                    self.read(h - 1, 32),
                    self.read(h - 3, width),
                    self.read(h - 2, width),
                );
                self.set(h - 3, width, value);
                false
            }
            Op::LocalGet(local) => {
                self.set(h, width, Expr::reg(Self::local(*local), width));
                false
            }
            Op::LocalSet(local) | Op::LocalTee(local) => {
                let value = self.read(h - 1, width);
                self.assign(Self::local(*local), width, value);
                false
            }
            Op::GlobalGet(global) => {
                let value = self.global(*global, width);
                self.set(h, width, value);
                false
            }
            Op::GlobalSet(global) => {
                let value = self.read(h - 1, width);
                if self.module.stack_pointer == Some(*global) {
                    self.assign(SP, width, value);
                } else {
                    self.out.stmts.push(Stmt::store(
                        Expr::number(Module::global_address(*global)),
                        value,
                        width / 8,
                    ));
                }
                false
            }
            Op::I32Const(value) => {
                self.set(h, 32, Expr::number(i64::from(*value) as u64));
                false
            }
            Op::I64Const(value) => {
                self.set(h, 64, Expr::number(*value as u64));
                false
            }
            Op::F32Const(bits) => {
                self.set(h, 32, Expr::number(u64::from(*bits)));
                false
            }
            Op::F64Const(bits) => {
                self.set(h, 64, Expr::number(*bits));
                false
            }
            Op::RefNull => {
                self.set(h, 64, Expr::number(0));
                false
            }
            Op::RefFunc(function) => {
                let address = self
                    .module
                    .functions
                    .get(*function as usize)
                    .map_or(0, |(_, address)| *address);
                self.set(h, 64, Expr::address(address));
                false
            }
            Op::Plain(row, immediates) => self.plain(row, immediates, instruction, pc),
            Op::Stop => false,
        }
    }

    fn global(&self, global: u32, width: u8) -> Expr {
        if self.module.stack_pointer == Some(global) {
            return Expr::reg(SP, width);
        }
        match self.module.globals.get(global as usize) {
            Some(found)
                if !found.mutable
                    && let Some(value) = found.value =>
            {
                Expr::number(value)
            }
            _ => Expr::Load {
                addr: Box::new(Expr::number(Module::global_address(global))),
                width: width / 8,
                signed: false,
            },
        }
    }

    /// The address in the slot `first`, which may be one in the stack, and `offset`.
    fn address(&self, first: u32, instruction: &Instruction<'_>, offset: u64) -> Expr {
        let bits = if instruction.whole == Whole::Yes {
            64
        } else {
            32
        };
        Expr::bin(BinOp::Add, self.read(first, bits), Expr::number(offset))
    }

    /// An instruction of the table; whether it ends the block.
    fn plain(
        &mut self,
        row: &Row,
        immediates: &[u32],
        instruction: &Instruction<'_>,
        pc: u64,
    ) -> bool {
        let first = instruction.height - row.takes.len() as u32;
        let operand = |position: usize| {
            Expr::reg(
                self.slot(first + position as u32),
                row.takes[position].bits(),
            )
        };
        let operands = || (0..row.takes.len()).map(operand).collect();
        let bits = row.takes.first().map_or(0, |ty| ty.bits());
        let result = row.gives.map_or(0, ValType::bits);
        let address = || self.address(first, instruction, immediates[0].into());
        let value = match row.meaning {
            Meaning::EqualsZero => Expr::holds(Cond::Eq, bits, operand(0), Expr::number(0)),
            Meaning::Compare(cond) => Expr::holds(cond, bits, operand(0), operand(1)),
            Meaning::CompareFloats(relation) => {
                let (a, b) = (operand(0), operand(1));
                let p = precision(bits);
                match relation {
                    Relation::Equal => Expr::apply(Operation::FloatEqual(p), vec![a, b]),
                    Relation::Unequal => Expr::bin(
                        BinOp::Xor,
                        Expr::apply(Operation::FloatEqual(p), vec![a, b]),
                        Expr::number(1),
                    ),
                    Relation::Less => Expr::apply(Operation::FloatLess(p), vec![a, b]),
                    Relation::Greater => Expr::apply(Operation::FloatLess(p), vec![b, a]),
                    Relation::LessEqual => Expr::apply(Operation::FloatLessEqual(p), vec![a, b]),
                    Relation::GreaterEqual => Expr::apply(Operation::FloatLessEqual(p), vec![b, a]),
                }
            }
            Meaning::Count(op) => Expr::apply(op(bits), operands()),
            Meaning::Integer(op) => {
                if let Whole::Offset { base, offset } = instruction.whole {
                    let offset = Expr::number(offset as u64);
                    let value = Expr::bin(BinOp::Add, self.read(base, 64), offset);
                    self.set(first, 64, value);
                    return false;
                }
                super::operation(op, bits, operand(0), operand(1))
            }
            Meaning::Shift(op) => {
                let count = Expr::number(u64::from(bits) - 1);
                let count = Expr::bin(BinOp::And, operand(1), count);
                super::operation(op, bits, operand(0), count)
            }
            Meaning::Rotate { right } => super::rotate(operand(0), operand(1), bits, right),
            Meaning::Float(op) => Expr::apply(op(precision(bits)), operands()),
            Meaning::Round(rounding) => {
                Expr::apply(Operation::FloatRound(precision(bits), rounding), operands())
            }
            Meaning::Extreme { larger } => Expr::apply(
                Operation::FloatExtreme {
                    precision: precision(bits),
                    larger,
                    numbers: false,
                },
                operands(),
            ),
            Meaning::CopySign => {
                let sign = 1u64 << (bits - 1);
                Expr::bin(
                    BinOp::Or,
                    Expr::bin(BinOp::And, operand(0), Expr::number(sign - 1)),
                    Expr::bin(BinOp::And, operand(1), Expr::number(sign)),
                )
            }
            Meaning::Bits => self.read(first, bits.min(result)),
            Meaning::SignExtend(bytes) => Expr::SignExtend {
                value: Box::new(operand(0)),
                width: bytes,
            },
            Meaning::ToInteger { signed } => Expr::apply(
                Operation::FloatToInt {
                    signed,
                    bits: result,
                    from: precision(bits),
                    invalid: Unrepresentable::saturating(Limit::Zero),
                    rounding: Rounding::TowardZero,
                },
                operands(),
            ),
            Meaning::ToFloat { signed } => Expr::apply(
                Operation::IntToFloat {
                    signed,
                    bits,
                    to: precision(result),
                },
                operands(),
            ),
            Meaning::Resize => Expr::apply(
                Operation::FloatConvert {
                    from: precision(bits),
                    to: precision(result),
                },
                operands(),
            ),
            Meaning::Load { bytes, signed } => Expr::Load {
                addr: Box::new(address()),
                width: bytes,
                signed,
            },
            Meaning::Store { bytes } => {
                let store = Stmt::store(address(), operand(1), bytes);
                self.out.stmts.push(store);
                return false;
            }
            Meaning::Atomic(op, bytes) => {
                let mut inputs = vec![address()];
                match op {
                    AtomicOp::Load => {}
                    // The expected value lies below the new one.
                    AtomicOp::CompareExchange => inputs.extend([operand(2), operand(1)]),
                    _ => inputs.push(operand(1)),
                }
                let output = row.gives.map(|_| RegRef {
                    index: self.slot(first),
                    width: bytes * 8,
                });
                self.out.stmts.push(Stmt::machine(
                    MachineInstruction::Atomic {
                        op,
                        width: bytes,
                        ordering: Ordering::SeqCst,
                    },
                    inputs,
                    output.into_iter().collect(),
                ));
                if output.is_none_or(|output| output.width == result) {
                    return false;
                }
                self.read(first, bytes * 8)
            }
            Meaning::Fence => {
                let fence = MachineInstruction::Fence(Ordering::SeqCst);
                self.out
                    .stmts
                    .push(Stmt::machine(fence, Vec::new(), Vec::new()));
                return false;
            }
            Meaning::Wait(_) | Meaning::Notify => {
                let mut inputs: Vec<Expr> = operands();
                inputs[0] = address();
                let output = RegRef {
                    index: self.slot(first),
                    width: 32,
                };
                let instruction = match row.meaning {
                    Meaning::Wait(bytes) => MachineInstruction::WasmWait { bytes },
                    _ => MachineInstruction::WasmNotify,
                };
                let stmt = Stmt::machine(instruction, inputs, vec![output]);
                self.out.stmts.push(stmt);
                return false;
            }
            Meaning::MemorySize | Meaning::MemoryGrow => {
                let grow = matches!(row.meaning, Meaning::MemoryGrow);
                let output = RegRef {
                    index: self.slot(first),
                    width: 32,
                };
                let pages = MachineInstruction::WasmMemory { grow };
                let stmt = Stmt::machine(pages, operands(), vec![output]);
                self.out.stmts.push(stmt);
                return false;
            }
            Meaning::MemoryCopy => {
                self.copy(first, pc, instruction.next);
                return true;
            }
            Meaning::MemoryFill => {
                self.fill(first, pc, instruction.next);
                return true;
            }
            Meaning::Unmodelled | Meaning::Vector(vector::Vector::Relaxed) => {
                let written = |ty| parts(self.slot(first), ty).map(|part| part.index);
                let writes = row.gives.into_iter().flat_map(written).collect();
                self.unsupported(&instruction.op, writes);
                return false;
            }
            Meaning::Vector(of) => {
                self.vector(of, row, immediates, instruction);
                return false;
            }
        };
        self.set(first, result, value);
        false
    }

    /// `memory.copy`, which copies as if through a buffer: from the last byte down where
    /// the destination, in the slot `first`, is above the source.
    fn copy(&mut self, first: u32, pc: u64, next: u64) {
        let [destination, source, count, step] = [0, 1, 2, 3].map(|slot| self.slot(first + slot));
        let reg = |index| Expr::reg(index, 32);
        let add = |lhs, rhs| Expr::bin(BinOp::Add, lhs, rhs);
        let descent = Expr::number(u64::from(u32::MAX));
        let direction = Expr::select(
            Cond::Hi,
            32,
            reg(destination),
            reg(source),
            descent.clone(),
            Expr::number(1),
        );
        self.assign(step, 32, direction);
        let last = Expr::bin(BinOp::Sub, reg(count), Expr::number(1));
        for index in [source, destination] {
            let begin = Expr::select(
                Cond::Eq,
                32,
                reg(step),
                descent.clone(),
                add(reg(index), last.clone()),
                reg(index),
            );
            self.assign(index, 32, begin);
        }
        let load = Expr::Load {
            addr: Box::new(reg(source)),
            width: 1,
            signed: false,
        };
        let advance = |index| Stmt::assign(RegRef { index, width: 32 }, add(reg(index), reg(step)));
        let body = vec![
            Stmt::store(reg(destination), load, 1),
            advance(destination),
            advance(source),
        ];
        self.repeat(count, pc, next, body);
    }

    /// `memory.fill`, a byte at a time.
    fn fill(&mut self, first: u32, pc: u64, next: u64) {
        let [destination, value, count] = [0, 1, 2].map(|slot| self.slot(first + slot));
        let reg = |index| Expr::reg(index, 32);
        let advance = Stmt::assign(
            RegRef {
                index: destination,
                width: 32,
            },
            Expr::bin(BinOp::Add, reg(destination), Expr::number(1)),
        );
        let body = vec![Stmt::store(reg(destination), reg(value), 1), advance];
        self.repeat(count, pc, next, body);
    }
}

impl<'a> super::Machine for Lifter<'a> {
    type Instruction = Instruction<'a>;

    fn out(&mut self) -> &mut super::Emitter {
        &mut self.out
    }

    /// The labels are the block starts: the instructions report themselves
    /// as targets, which a `br_table` with many cases could not.
    fn branch_target(&self, instruction: &Instruction<'a>, pc: u64) -> Option<u64> {
        instruction.label.then_some(pc)
    }

    fn step(&mut self, instruction: &Instruction<'a>, pc: u64) -> bool {
        self.instruction(instruction, pc)
    }
}

#[cfg(test)]
mod tests;
