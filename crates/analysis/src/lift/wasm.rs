//! Lifts WebAssembly code. Each local and each operand stack slot is a
//! register of its own, the slot by its height, so the stack's values move
//! as registers do; branches carry their values from the slots they are in
//! to those their label expects. A call passes its arguments in the
//! transfer registers and gets its results back in them.

pub mod decode;
pub mod text;

use vlk_arch::arch::wasm::{LOCAL0, SP};
use vlk_ir::ir::{
    BinOp, Block, CallOutput, Cond, Expr, Limit, Operation, RegRef, Rounding, Stmt, Unrepresentable,
};
use vlk_loader::loader::wasm::{FuncType, Module, ValType};
use vlk_types::types::{CType, CallKind, Convention, Precision, Registers};

use decode::{Instruction, Op, Target, Whole};

pub(super) struct Lifter<'a> {
    out: super::Emitter,
    module: &'a Module,
    results: Vec<ValType>,
    locals: u16,
    extra: Vec<(Block, super::carry::Exit)>,
}

/// A call made as `ty` says: its arguments in the transfer registers, its
/// results taken from them. A callee whose summary knows what it changes
/// changes only that.
pub(crate) fn call(
    kind: CallKind,
    target: Option<u64>,
    through: Option<Expr>,
    ty: &FuncType,
    clobbers: Option<Registers>,
) -> Stmt {
    let args = ty
        .params
        .iter()
        .enumerate()
        .map(|(position, param)| Expr::reg(position as u16, param.bits()))
        .collect();
    let outputs = ty
        .results
        .iter()
        .enumerate()
        .map(|(position, result)| CallOutput {
            register: position as u16,
            dest: RegRef {
                index: position as u16,
                width: result.bits(),
            },
        })
        .collect();
    Stmt::Call {
        kind,
        target,
        through,
        convention: Convention::Wasm,
        args: Some(args),
        floats_named: true,
        outputs,
        clobbers,
        via: None,
        pushed_args: 0,
        stack_depth: 0,
        argument_bytes: None,
        at: None,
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
    match ty.results.as_slice() {
        [] => Some(CType::Void),
        [ValType::I32] => Some(CType::I32),
        [ValType::I64] => Some(CType::I64),
        [ValType::F32] => Some(CType::Named("float".to_owned())),
        [ValType::F64] => Some(CType::Named("double".to_owned())),
        _ => None,
    }
}

fn precision(bits: u8) -> Precision {
    if bits == 32 {
        Precision::Single
    } else {
        Precision::Double
    }
}

fn choose(test: Expr, then: Expr, els: Expr) -> Expr {
    Expr::Select {
        cond: Cond::Ne,
        lhs: Box::new(test),
        rhs: Box::new(Expr::constant(0)),
        then: Box::new(then),
        els: Box::new(els),
    }
}

/// The smaller or the larger of two floats: a NaN if either is one, and of
/// the two zeros the negative one is the smaller.
fn float_extreme(p: Precision, larger: bool, a: Expr, b: Expr) -> Expr {
    let unordered = Expr::apply(Operation::FloatUnordered(p), vec![a.clone(), b.clone()]);
    let less =
        |x: &Expr, y: &Expr| Expr::apply(Operation::FloatLess(p), vec![x.clone(), y.clone()]);
    let canonical = Expr::constant(match p {
        Precision::Single => 0x7fc0_0000,
        Precision::Double => 0x7ff8_0000_0000_0000,
    });
    // Equal operands differ at most in the sign of a zero.
    let equal = Expr::bin(
        if larger { BinOp::And } else { BinOp::Or },
        a.clone(),
        b.clone(),
    );
    let (first, second) = if larger { (&b, &a) } else { (&a, &b) };
    choose(
        unordered,
        canonical,
        choose(
            less(&a, &b),
            first.clone(),
            choose(less(&b, &a), second.clone(), equal),
        ),
    )
}

fn float_to_int(signed: bool, bits: u8, from: Precision, value: Expr) -> Expr {
    Expr::apply(
        Operation::FloatToInt {
            signed,
            bits,
            from,
            // The trapping conversions agree with the saturating ones
            // wherever they do not trap.
            invalid: Unrepresentable::saturating(Limit::Zero),
            rounding: Rounding::TowardZero,
        },
        vec![value],
    )
}

impl<'a> Lifter<'a> {
    pub(super) fn new(module: &'a Module, addr: u64) -> Self {
        Self {
            out: super::Emitter::default(),
            module,
            results: module
                .type_at(addr)
                .map(|ty| ty.results.clone())
                .unwrap_or_default(),
            locals: 0,
            extra: Vec::new(),
        }
    }

    fn local(index: u32) -> u16 {
        LOCAL0 + index as u16
    }

    fn slot(&self, height: u32) -> u16 {
        LOCAL0 + self.locals + height as u16
    }

    fn read(&self, height: u32, bits: u8) -> Expr {
        Expr::reg(self.slot(height), bits)
    }

    fn assign(&mut self, index: u16, width: u8, value: Expr) {
        self.out.stmts.push(Stmt::Assign {
            dest: RegRef { index, width },
            value,
            at: None,
        });
    }

    fn set(&mut self, height: u32, width: u8, value: Expr) {
        self.assign(self.slot(height), width, value);
    }

    fn moves(&self, moves: &[(u32, u32, u8)]) -> Vec<Stmt> {
        moves
            .iter()
            .map(|(from, to, width)| Stmt::Assign {
                dest: RegRef {
                    index: self.slot(*to),
                    width: *width,
                },
                value: self.read(*from, *width),
                at: None,
            })
            .collect()
    }

    /// What the function returns, from the transfer registers.
    fn returned(&self) -> Expr {
        let mut values: Vec<Expr> = self
            .results
            .iter()
            .enumerate()
            .map(|(position, ty)| Expr::reg(position as u16, ty.bits()))
            .collect();
        match values.len() {
            0 => Expr::constant(0),
            1 => values.remove(0),
            _ => Expr::apply(Operation::Results, values),
        }
    }

    /// Returns the values on top of a stack `height` high.
    fn return_from(&self, height: u32) -> Vec<Stmt> {
        let below = height - self.results.len() as u32;
        let mut stmts: Vec<Stmt> = self
            .results
            .iter()
            .enumerate()
            .map(|(position, ty)| Stmt::Assign {
                dest: RegRef {
                    index: position as u16,
                    width: ty.bits(),
                },
                value: self.read(below + position as u32, ty.bits()),
                at: None,
            })
            .collect();
        stmts.push(Stmt::Ret {
            value: self.returned(),
            at: None,
        });
        stmts
    }

    /// The statements that take a branch to `target` from a stack `height`
    /// high, the values it carries on top.
    fn branch(&self, target: &Target, height: u32) -> Vec<Stmt> {
        if target.address == u64::MAX {
            return self.return_from(height);
        }
        let mut stmts = self.moves(&target.moves);
        stmts.push(Stmt::Br {
            target: Some(target.address),
            at: None,
        });
        stmts
    }

    /// A block of its own at `start`, an address inside the instruction.
    fn extra_block(&mut self, start: u64, stmts: Vec<Stmt>) {
        self.extra
            .push((Block { start, stmts }, super::carry::Exit::untouched()));
    }

    /// Moves the arguments of a call from the top `count` slots below
    /// `height` into the transfer registers.
    fn pass(&mut self, ty: &FuncType, below: u32) {
        for (position, param) in ty.params.iter().enumerate() {
            let value = self.read(below + position as u32, param.bits());
            self.assign(position as u16, param.bits(), value);
        }
    }

    fn receive(&mut self, ty: &FuncType, below: u32) {
        for (position, result) in ty.results.iter().enumerate() {
            let value = Expr::reg(position as u16, result.bits());
            self.set(below + position as u32, result.bits(), value);
        }
    }

    fn address(&self, height: u32, offset: u64, whole: Whole) -> Expr {
        let bits = if whole == Whole::Yes { 64 } else { 32 };
        Expr::bin(BinOp::Add, self.read(height, bits), Expr::constant(offset))
    }

    fn unsupported(&mut self, op: &Op, writes: Vec<u16>) {
        self.out.stmts.push(Stmt::Unsupported {
            at: None,
            text: text::text(op),
            writes: Some(writes),
        });
    }

    /// Lifts `instruction` at `pc`; whether it ends the block.
    fn instruction(&mut self, instruction: &Instruction, pc: u64) -> bool {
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
                self.locals = locals.len() as u16;
                for (index, ty) in locals.iter().enumerate() {
                    let value = if index < *params {
                        Expr::reg(index as u16, ty.bits())
                    } else {
                        Expr::constant(0)
                    };
                    self.assign(Self::local(index as u32), ty.bits(), value);
                }
                false
            }
            Op::Unreachable => {
                self.out.stmts.push(Stmt::Trap { at: None });
                true
            }
            Op::Nop | Op::Block(_) | Op::Loop(_) | Op::Drop => false,
            Op::If(_) => {
                self.out.stmts.push(Stmt::Brif {
                    cond: Cond::Eq,
                    lhs: self.read(h - 1, 32),
                    rhs: Expr::constant(0),
                    target: instruction.targets[0].address,
                    at: None,
                });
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
                let target = &instruction.targets[0];
                let condition = self.read(h - 1, 32);
                if target.address != u64::MAX && target.moves.is_empty() {
                    self.out.stmts.push(Stmt::Brif {
                        cond: Cond::Ne,
                        lhs: condition,
                        rhs: Expr::constant(0),
                        target: target.address,
                        at: None,
                    });
                } else {
                    // The values move only where the branch is taken.
                    self.out.stmts.push(Stmt::Brif {
                        cond: Cond::Eq,
                        lhs: condition,
                        rhs: Expr::constant(0),
                        target: instruction.next,
                        at: None,
                    });
                    self.out.stmts.push(Stmt::Br {
                        target: Some(pc + 1),
                        at: None,
                    });
                    let stmts = self.branch(target, h - 1);
                    self.extra_block(pc + 1, stmts);
                }
                true
            }
            Op::BrTable(..) => {
                let mut addresses = Vec::new();
                let mut taken: Vec<(&Target, u64)> = Vec::new();
                for target in &instruction.targets {
                    let address = if target.address != u64::MAX && target.moves.is_empty() {
                        target.address
                    } else if let Some((_, at)) = taken.iter().find(|(seen, _)| *seen == target) {
                        *at
                    } else {
                        let at = pc + 1 + taken.len() as u64;
                        taken.push((target, at));
                        at
                    };
                    addresses.push(address);
                }
                for (target, at) in taken {
                    let stmts = self.branch(target, h - 1);
                    self.extra_block(at, stmts);
                }
                let default = addresses.pop();
                self.out.stmts.push(Stmt::Switch {
                    index: self.read(h - 1, 32),
                    cases: addresses
                        .into_iter()
                        .enumerate()
                        .map(|(case, address)| (case as i64, address))
                        .collect(),
                    default,
                    at: None,
                });
                true
            }
            Op::Return => {
                let stmts = self.return_from(h);
                self.out.stmts.extend(stmts);
                true
            }
            Op::Call(function) | Op::ReturnCall(function) => {
                let module = self.module;
                let (Some(ty), Some((_, target))) = (
                    module.function_type(*function),
                    module.functions.get(*function as usize),
                ) else {
                    return false;
                };
                let below = h - ty.params.len() as u32;
                self.pass(ty, below);
                let tail = matches!(instruction.op, Op::ReturnCall(_));
                let kind = if tail {
                    CallKind::Tail
                } else {
                    CallKind::Invoke
                };
                self.out
                    .stmts
                    .push(call(kind, Some(*target), None, ty, None));
                if tail {
                    self.out.stmts.push(Stmt::Ret {
                        value: self.returned(),
                        at: None,
                    });
                    return true;
                }
                self.receive(ty, below);
                false
            }
            Op::CallIndirect(ty, table) | Op::ReturnCallIndirect(ty, table) => {
                let module = self.module;
                let Some(ty) = module.types.get(*ty as usize) else {
                    return false;
                };
                let below = h - 1 - ty.params.len() as u32;
                // A C function pointer indexes the first table.
                if *table != 0 {
                    let writes = (0..ty.results.len() as u32)
                        .map(|position| self.slot(below + position))
                        .collect();
                    self.unsupported(&instruction.op, writes);
                    return false;
                }
                let through = self.read(h - 1, 32);
                self.pass(ty, below);
                let tail = matches!(instruction.op, Op::ReturnCallIndirect(..));
                let kind = if tail {
                    CallKind::Tail
                } else {
                    CallKind::Invoke
                };
                self.out
                    .stmts
                    .push(call(kind, None, Some(through), ty, None));
                if tail {
                    self.out.stmts.push(Stmt::Ret {
                        value: self.returned(),
                        at: None,
                    });
                    return true;
                }
                self.receive(ty, below);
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
                    self.out.stmts.push(Stmt::Store {
                        addr: Expr::constant(Module::global_address(*global)),
                        value,
                        width: width / 8,
                        at: None,
                    });
                }
                false
            }
            Op::Load(opcode, memory) => {
                let (bytes, signed) = match opcode {
                    0x28 | 0x2a | 0x35 => (4, false),
                    0x29 | 0x2b => (8, false),
                    0x2c | 0x30 => (1, true),
                    0x2d | 0x31 => (1, false),
                    0x2e | 0x32 => (2, true),
                    0x2f | 0x33 => (2, false),
                    _ => (4, true),
                };
                let value = Expr::Load {
                    addr: Box::new(self.address(h - 1, memory.offset, whole)),
                    width: bytes,
                    signed,
                };
                self.set(h - 1, decode::memory_type(*opcode).bits(), value);
                false
            }
            Op::Store(opcode, memory) => {
                let bytes = match opcode {
                    0x3a | 0x3c => 1,
                    0x3b | 0x3d => 2,
                    0x37 | 0x39 => 8,
                    _ => 4,
                };
                self.out.stmts.push(Stmt::Store {
                    addr: self.address(h - 2, memory.offset, whole),
                    value: self.read(h - 1, decode::memory_type(*opcode).bits()),
                    width: bytes,
                    at: None,
                });
                false
            }
            Op::MemorySize => {
                self.unsupported(&instruction.op, vec![self.slot(h)]);
                false
            }
            Op::MemoryGrow => {
                self.unsupported(&instruction.op, vec![self.slot(h - 1)]);
                false
            }
            Op::I32Const(value) => {
                self.set(h, 32, Expr::constant(i64::from(*value) as u64));
                false
            }
            Op::I64Const(value) => {
                self.set(h, 64, Expr::constant(*value as u64));
                false
            }
            Op::F32Const(bits) => {
                self.set(h, 32, Expr::constant(u64::from(*bits)));
                false
            }
            Op::F64Const(bits) => {
                self.set(h, 64, Expr::constant(*bits));
                false
            }
            Op::RefNull => {
                self.set(h, 64, Expr::constant(0));
                false
            }
            Op::RefFunc(function) => {
                let address = self
                    .module
                    .functions
                    .get(*function as usize)
                    .map_or(0, |(_, address)| *address);
                self.set(h, 64, Expr::constant(address));
                false
            }
            Op::RefIsNull => {
                let value = Expr::truth(Cond::Eq, self.read(h - 1, 64), Expr::constant(0));
                self.set(h - 1, 32, value);
                false
            }
            Op::Numeric(opcode) => {
                if let Whole::Offset { base, offset } = whole {
                    let value = Expr::bin(
                        BinOp::Add,
                        self.read(base, 64),
                        Expr::constant(offset as u64),
                    );
                    self.set(h - 2, 64, value);
                } else {
                    self.numeric(*opcode, h);
                }
                false
            }
            Op::Prefixed(sub, _) => self.prefixed(&instruction.op, *sub, h, pc, instruction.next),
        }
    }

    fn global(&self, global: u32, width: u8) -> Expr {
        if self.module.stack_pointer == Some(global) {
            return Expr::reg(SP, width);
        }
        match self.module.globals.get(global as usize) {
            Some(found) if !found.mutable && found.value.is_some() => {
                Expr::constant(found.value.unwrap_or(0))
            }
            _ => Expr::Load {
                addr: Box::new(Expr::constant(Module::global_address(global))),
                width: width / 8,
                signed: false,
            },
        }
    }

    fn numeric(&mut self, opcode: u8, h: u32) {
        let binary = decode::binary(opcode);
        let at = if binary { h - 2 } else { h - 1 };
        let a = |bits| Expr::reg(LOCAL0 + self.locals + at as u16, bits);
        let b = |bits| Expr::reg(LOCAL0 + self.locals + (h - 1) as u16, bits);
        let compare = |cond, bits| Expr::truth(cond, a(bits), b(bits));
        let float = |op: fn(Precision) -> Operation, bits: u8, args: Vec<Expr>| {
            Expr::apply(op(precision(bits)), args)
        };
        let conditions = [
            Cond::Eq,
            Cond::Ne,
            Cond::Lt,
            Cond::Cc,
            Cond::Gt,
            Cond::Hi,
            Cond::Le,
            Cond::Ls,
            Cond::Ge,
            Cond::Cs,
        ];
        let (width, value) = match opcode {
            0x45 | 0x50 => {
                let bits = if opcode == 0x45 { 32 } else { 64 };
                (32, Expr::truth(Cond::Eq, a(bits), Expr::constant(0)))
            }
            0x46..=0x4f => (32, compare(conditions[usize::from(opcode - 0x46)], 32)),
            0x51..=0x5a => (32, compare(conditions[usize::from(opcode - 0x51)], 64)),
            0x5b..=0x66 => {
                let bits = if opcode < 0x61 { 32 } else { 64 };
                let p = precision(bits);
                let (x, y) = (a(bits), b(bits));
                let apply =
                    |op: Operation, x: &Expr, y: &Expr| Expr::apply(op, vec![x.clone(), y.clone()]);
                let value = match (opcode - 0x5b) % 6 {
                    0 => apply(Operation::FloatEqual(p), &x, &y),
                    1 => Expr::bin(
                        BinOp::Xor,
                        apply(Operation::FloatEqual(p), &x, &y),
                        Expr::constant(1),
                    ),
                    2 => apply(Operation::FloatLess(p), &x, &y),
                    3 => apply(Operation::FloatLess(p), &y, &x),
                    4 => apply(Operation::FloatLessEqual(p), &x, &y),
                    _ => apply(Operation::FloatLessEqual(p), &y, &x),
                };
                (32, value)
            }
            0x67..=0x69 | 0x79..=0x7b => {
                let bits = if opcode < 0x79 { 32 } else { 64 };
                let op = match (opcode - 0x67) % 0x12 {
                    0 => Operation::CountLeadingZeros(bits),
                    1 => Operation::CountTrailingZeros(bits),
                    _ => Operation::PopCount(bits),
                };
                (bits, Expr::apply(op, vec![a(bits)]))
            }
            0x6a..=0x78 | 0x7c..=0x8a => {
                let bits = if opcode < 0x7c { 32 } else { 64 };
                let (x, y) = (a(bits), b(bits));
                let count =
                    || Expr::bin(BinOp::And, y.clone(), Expr::constant(u64::from(bits) - 1));
                let value = match (opcode - 0x6a) % 0x12 {
                    0 => Expr::bin(BinOp::Add, x, y),
                    1 => Expr::bin(BinOp::Sub, x, y),
                    2 => Expr::bin(BinOp::Mul, x, y),
                    3 => Expr::bin(BinOp::DivS, x, y),
                    4 => Expr::bin(BinOp::DivU, x, y),
                    5 => Expr::bin(BinOp::ModS, x, y),
                    6 => Expr::bin(BinOp::ModU, x, y),
                    7 => Expr::bin(BinOp::And, x, y),
                    8 => Expr::bin(BinOp::Or, x, y),
                    9 => Expr::bin(BinOp::Xor, x, y),
                    10 => Expr::bin(BinOp::Shl, x, count()),
                    11 => Expr::bin(BinOp::Sar, x, count()),
                    12 => Expr::bin(BinOp::Shr, x, count()),
                    13 => super::rotate(x, y, bits, false),
                    _ => super::rotate(x, y, bits, true),
                };
                (bits, value)
            }
            0x8b..=0x91 | 0x99..=0x9f => {
                let bits = if opcode < 0x99 { 32 } else { 64 };
                let p = precision(bits);
                let x = a(bits);
                let value = match (opcode - 0x8b) % 14 {
                    0 => Expr::apply(Operation::FloatAbs(p), vec![x]),
                    1 => Expr::apply(Operation::FloatNegate(p), vec![x]),
                    2 => Expr::apply(Operation::FloatRound(p, Rounding::Up), vec![x]),
                    3 => Expr::apply(Operation::FloatRound(p, Rounding::Down), vec![x]),
                    4 => Expr::apply(Operation::FloatRound(p, Rounding::TowardZero), vec![x]),
                    5 => Expr::apply(Operation::FloatRound(p, Rounding::NearestEven), vec![x]),
                    _ => Expr::apply(Operation::FloatSqrt(p), vec![x]),
                };
                (bits, value)
            }
            0x92..=0x98 | 0xa0..=0xa6 => {
                let bits = if opcode < 0xa0 { 32 } else { 64 };
                let p = precision(bits);
                let (x, y) = (a(bits), b(bits));
                let sign = 1u64 << (bits - 1);
                let value = match (opcode - 0x92) % 14 {
                    0 => float(Operation::FloatAdd, bits, vec![x, y]),
                    1 => float(Operation::FloatSub, bits, vec![x, y]),
                    2 => float(Operation::FloatMul, bits, vec![x, y]),
                    3 => float(Operation::FloatDiv, bits, vec![x, y]),
                    4 => float_extreme(p, false, x, y),
                    5 => float_extreme(p, true, x, y),
                    _ => Expr::bin(
                        BinOp::Or,
                        Expr::bin(BinOp::And, x, Expr::constant(sign - 1)),
                        Expr::bin(BinOp::And, y, Expr::constant(sign)),
                    ),
                };
                (bits, value)
            }
            0xa7 => (32, a(32)),
            0xa8..=0xab | 0xae..=0xb1 => {
                let bits = if opcode < 0xae { 32 } else { 64 };
                let step = (opcode - if bits == 32 { 0xa8 } else { 0xae }) as usize;
                let from = if step < 2 { 32 } else { 64 };
                (
                    bits,
                    float_to_int(step.is_multiple_of(2), bits, precision(from), a(from)),
                )
            }
            0xac => (
                64,
                Expr::SignExtend {
                    value: Box::new(a(32)),
                    width: 4,
                },
            ),
            0xad => (64, a(32)),
            0xb2..=0xb5 | 0xb7..=0xba => {
                let to = if opcode < 0xb7 { 32 } else { 64 };
                let step = opcode - if to == 32 { 0xb2 } else { 0xb7 };
                let from = if step < 2 { 32 } else { 64 };
                (
                    to,
                    Expr::apply(
                        Operation::IntToFloat {
                            signed: step.is_multiple_of(2),
                            bits: from,
                            to: precision(to),
                        },
                        vec![a(from)],
                    ),
                )
            }
            0xb6 => (
                32,
                Expr::apply(
                    Operation::FloatConvert {
                        from: Precision::Double,
                        to: Precision::Single,
                    },
                    vec![a(64)],
                ),
            ),
            0xbb => (
                64,
                Expr::apply(
                    Operation::FloatConvert {
                        from: Precision::Single,
                        to: Precision::Double,
                    },
                    vec![a(32)],
                ),
            ),
            0xbc | 0xbe => (32, a(32)),
            0xbd | 0xbf => (64, a(64)),
            _ => {
                let (bits, from) = match opcode {
                    0xc0 => (32, 1),
                    0xc1 => (32, 2),
                    0xc2 => (64, 1),
                    0xc3 => (64, 2),
                    _ => (64, 4),
                };
                (
                    bits,
                    Expr::SignExtend {
                        value: Box::new(a(bits)),
                        width: from,
                    },
                )
            }
        };
        self.set(at, width, value);
    }

    /// The operations after the 0xfc prefix; whether one ends the block.
    fn prefixed(&mut self, op: &Op, sub: u32, h: u32, pc: u64, next: u64) -> bool {
        match sub {
            0..=7 => {
                let bits = if sub < 4 { 32 } else { 64 };
                let from = if sub % 4 < 2 { 32 } else { 64 };
                let value = float_to_int(
                    sub.is_multiple_of(2),
                    bits,
                    precision(from),
                    self.read(h - 1, from),
                );
                self.set(h - 1, bits, value);
                false
            }
            // memory.copy, which copies as if through a buffer: forwards
            // where the destination is below the source, else backwards.
            10 => {
                let (destination, source, count) =
                    (self.slot(h - 3), self.slot(h - 2), self.slot(h - 1));
                let byte = self.slot(h);
                let reg = |index| Expr::reg(index, 32);
                self.out.stmts.push(Stmt::Brif {
                    cond: Cond::Hi,
                    lhs: reg(destination),
                    rhs: reg(source),
                    target: pc + 2,
                    at: None,
                });
                self.out.stmts.push(Stmt::Br {
                    target: Some(pc + 1),
                    at: None,
                });
                for (start, backwards) in [(pc + 1, false), (pc + 2, true)] {
                    let offset = |base: u16| {
                        if backwards {
                            Expr::bin(BinOp::Add, reg(base), reg(count))
                        } else {
                            reg(base)
                        }
                    };
                    let mut stmts = vec![Stmt::Brif {
                        cond: Cond::Eq,
                        lhs: reg(count),
                        rhs: Expr::constant(0),
                        target: next,
                        at: None,
                    }];
                    let step = |index| Stmt::Assign {
                        dest: RegRef { index, width: 32 },
                        value: Expr::bin(
                            if index == count || backwards {
                                BinOp::Sub
                            } else {
                                BinOp::Add
                            },
                            reg(index),
                            Expr::constant(1),
                        ),
                        at: None,
                    };
                    if backwards {
                        stmts.push(step(count));
                    }
                    stmts.push(Stmt::Assign {
                        dest: RegRef {
                            index: byte,
                            width: 32,
                        },
                        value: Expr::Load {
                            addr: Box::new(offset(source)),
                            width: 1,
                            signed: false,
                        },
                        at: None,
                    });
                    stmts.push(Stmt::Store {
                        addr: offset(destination),
                        value: reg(byte),
                        width: 1,
                        at: None,
                    });
                    if !backwards {
                        stmts.extend([step(destination), step(source), step(count)]);
                    }
                    stmts.push(Stmt::Br {
                        target: Some(start),
                        at: None,
                    });
                    self.extra_block(start, stmts);
                }
                true
            }
            // memory.fill, a byte at a time.
            11 => {
                let (destination, value, count) =
                    (self.slot(h - 3), self.slot(h - 2), self.slot(h - 1));
                let reg = |index| Expr::reg(index, 32);
                self.out.stmts.push(Stmt::Br {
                    target: Some(pc + 1),
                    at: None,
                });
                let step = |index, op| Stmt::Assign {
                    dest: RegRef { index, width: 32 },
                    value: Expr::bin(op, reg(index), Expr::constant(1)),
                    at: None,
                };
                let stmts = vec![
                    Stmt::Brif {
                        cond: Cond::Eq,
                        lhs: reg(count),
                        rhs: Expr::constant(0),
                        target: next,
                        at: None,
                    },
                    Stmt::Store {
                        addr: reg(destination),
                        value: reg(value),
                        width: 1,
                        at: None,
                    },
                    step(destination, BinOp::Add),
                    step(count, BinOp::Sub),
                    Stmt::Br {
                        target: Some(pc + 1),
                        at: None,
                    },
                ];
                self.extra_block(pc + 1, stmts);
                true
            }
            9 | 13 => false,
            _ => {
                let writes = match sub {
                    15 => vec![self.slot(h - 2)],
                    16 => vec![self.slot(h)],
                    _ => Vec::new(),
                };
                self.unsupported(op, writes);
                false
            }
        }
    }
}

impl super::Machine for Lifter<'_> {
    type Instruction = Instruction;

    fn out(&mut self) -> &mut super::Emitter {
        &mut self.out
    }

    /// The labels are the block starts: the instructions report themselves
    /// as targets, which a `br_table` with many cases could not.
    fn branch_target(&self, instruction: &Instruction, pc: u64) -> Option<u64> {
        instruction.label.then_some(pc)
    }

    fn step(&mut self, instruction: &Instruction, pc: u64) -> bool {
        self.instruction(instruction, pc)
    }

    fn name(&self, instruction: &Instruction) -> String {
        text::text(&instruction.op)
    }

    fn take_extra_blocks(&mut self) -> Vec<(Block, super::carry::Exit)> {
        std::mem::take(&mut self.extra)
    }
}

#[cfg(test)]
mod tests {
    use vlk_loader::loader::wasm::Reader;

    #[test]
    fn a_listing_line_exits_after_a_trap_branch_return_or_tail_call() {
        let exits = |bytes: &[u8]| {
            let mut reader = Reader::new(bytes, 0);
            super::exits(&super::decode::operation(&mut reader).unwrap())
        };
        assert!(exits(&[0x00]));
        assert!(exits(&[0x0c, 0x00]));
        assert!(exits(&[0x0e, 0x01, 0x00, 0x01]));
        assert!(exits(&[0x0f]));
        assert!(exits(&[0x12, 0x00]));
        assert!(exits(&[0x13, 0x00, 0x00]));
        assert!(!exits(&[0x0d, 0x00]));
        assert!(!exits(&[0x10, 0x00]));
        assert!(!exits(&[0x11, 0x00, 0x00]));
    }
}
