//! The registers and the memory of a run, and the values of expressions over them.

use super::access::Registers;
use super::domain::Values;
use super::registers::RegisterFile;
use super::written::Written;
use super::{CallState, Data, TOUCHED_PAGE, hash, in_stack, nan};
use rustc_hash::FxHashSet;
use std::cell::{Cell, RefCell};
use std::collections::BTreeSet;
use vlk_arch::arch::RegisterIndex;
use vlk_base::target::Isa;
use vlk_ir::ir::semantics::{self, holds, mask, sign_extend};
use vlk_ir::ir::{BinOp, Cond, Expr, Operation, RegRef, Select};

/// What lies under the registers and the bytes that a run has written.
pub(super) trait Space {
    /// Whether to use a register or a result without a value is an error.
    const STRICT: bool;

    fn register(&self, index: RegisterIndex) -> u64;
    fn byte(&self, address: u64) -> u8;
    /// The little-endian value of `width` bytes, where it takes less than one at a time.
    fn word(&self, _address: u64, _width: u8) -> Option<u64> {
        None
    }
    /// Whether the ranges, as start and size, of one access may be accessed;
    /// notes the access, or that it fails.
    fn allows(&self, ranges: impl Iterator<Item = (u64, u64)> + Clone, write: bool) -> bool;
    /// Notes the load of a byte that nothing wrote.
    fn unwritten(&self, _address: u64) {}
    /// Notes the load of a byte that holds no known value.
    fn undefined(&self, _address: u64) {}
}

/// Registers and memory with values made from a seed.
pub(super) struct Seeded<'a> {
    pub(super) seed: u64,
    isa: Isa,
    pub(super) data: Option<&'a Data>,
    /// A store reached read-only data.
    pub(super) faulted: Cell<bool>,
    pub(super) undefined_read: Cell<Option<u64>>,
    pub(super) touched: RefCell<BTreeSet<u64>>,
}

impl Seeded<'_> {
    pub(super) fn new(seed: u64, isa: Isa) -> Self {
        Self {
            seed,
            isa,
            data: None,
            faulted: Cell::new(false),
            undefined_read: Cell::new(None),
            touched: RefCell::default(),
        }
    }
}

impl Space for Seeded<'_> {
    const STRICT: bool = false;

    fn register(&self, index: RegisterIndex) -> u64 {
        hash(self.seed, 0x1_0000 + u64::from(index))
    }

    fn byte(&self, address: u64) -> u8 {
        self.data
            .and_then(|data| data.byte(address))
            .unwrap_or_else(|| super::initial(self.seed, address))
    }

    fn allows(&self, ranges: impl Iterator<Item = (u64, u64)> + Clone, write: bool) -> bool {
        let Some(data) = self.data else {
            return true;
        };
        for (start, size) in ranges.clone() {
            let last = start.wrapping_add(size.saturating_sub(1));
            self.touched
                .borrow_mut()
                .extend([start / TOUCHED_PAGE, last / TOUCHED_PAGE]);
        }
        let read_only = write
            && ranges
                .flat_map(|(start, size)| (0..size).map(move |offset| start.wrapping_add(offset)))
                .any(|at| data.read_only(at));
        if read_only {
            self.faulted.set(true);
        }
        !read_only
    }

    fn unwritten(&self, address: u64) {
        if self.undefined_read.get().is_none() && in_stack(address, self.isa) {
            self.undefined_read.set(Some(address));
        }
    }
}

impl Space for crate::emulation::Memory<'_> {
    const STRICT: bool = true;

    fn register(&self, _index: RegisterIndex) -> u64 {
        0
    }

    fn byte(&self, address: u64) -> u8 {
        crate::emulation::Memory::byte(self, address)
    }

    fn word(&self, address: u64, width: u8) -> Option<u64> {
        self.initial_word(address, width)
    }

    fn allows(&self, mut ranges: impl Iterator<Item = (u64, u64)> + Clone, write: bool) -> bool {
        ranges
            .clone()
            .all(|(start, size)| self.check(start, size, write))
            && (!write || ranges.all(|(start, size)| self.record_write(start, size)))
    }

    fn undefined(&self, address: u64) {
        self.fail(format!("read of undefined memory at 0x{address:x}"));
    }
}

pub(super) struct Machine<S> {
    pub(super) space: S,
    pub(super) isa: Isa,
    pub(super) big_endian: bool,
    pub(super) registers: RegisterFile<u64>,
    pub(super) memory: Written,
    /// Memory that holds what a register without a known value held.
    pub(super) undefined: FxHashSet<u64>,
}

impl<S> Machine<S> {
    pub(super) fn new(space: S, isa: Isa, big_endian: bool) -> Self {
        Self {
            space,
            isa,
            big_endian,
            registers: RegisterFile::default(),
            memory: Written::default(),
            undefined: FxHashSet::default(),
        }
    }
}

impl<S: Space> CallState for Machine<S> {
    fn register(&self, index: RegisterIndex) -> u64 {
        Machine::register(self, index)
    }

    fn byte(&self, address: u64) -> u8 {
        Machine::byte(self, address)
    }

    fn written(&self, address: u64) -> bool {
        self.memory.contains(address)
    }
}

impl<S: Space> Machine<S> {
    pub(super) fn register(&self, index: RegisterIndex) -> u64 {
        let value = self.registers.get(index);
        self.narrowed(index, value.unwrap_or_else(|| self.space.register(index)))
    }

    fn narrowed(&self, index: RegisterIndex, value: u64) -> u64 {
        if vlk_arch::arch::narrow_registers(self.isa).contains(&index) {
            value & 0xffff_ffff
        } else {
            value
        }
    }

    pub(super) fn byte(&self, addr: u64) -> u8 {
        (self.memory.get(addr)).unwrap_or_else(|| self.space.byte(addr))
    }

    /// Which byte of a value of `bytes` bytes the one at `offset` from
    /// its address is, counted from the least significant.
    pub(super) fn place(&self, offset: u64, bytes: u8) -> u64 {
        if self.big_endian {
            u64::from(bytes) - 1 - offset
        } else {
            offset
        }
    }

    /// The bytes that hold `value` in memory.
    pub(super) fn bytes_of(&self, value: u64, bytes: u8) -> Vec<u8> {
        (0..u64::from(bytes))
            .map(|offset| (value >> (self.place(offset, bytes) * 8)) as u8)
            .collect()
    }

    /// The address of the byte `offset` bytes after `addr`. The address
    /// space of a target with 32-bit pointers is circular.
    pub(super) fn byte_address(&self, addr: u64, offset: u64) -> u64 {
        let at = addr.wrapping_add(offset);
        if vlk_arch::arch::pointer_bytes(self.isa) == 4 {
            at & 0xffff_ffff
        } else {
            at
        }
    }

    /// The ranges, as start and size, that `bytes` bytes at `addr` cover:
    /// two where they wrap around the end of a 32-bit address space.
    pub(super) fn ranges(
        &self,
        addr: u64,
        bytes: u8,
    ) -> impl Iterator<Item = (u64, u64)> + Clone + use<S> {
        let bytes = u64::from(bytes);
        let first = if vlk_arch::arch::pointer_bytes(self.isa) == 4 {
            bytes.min((1 << 32) - addr)
        } else {
            bytes
        };
        std::iter::once((addr, first)).chain((first < bytes).then_some((0, bytes - first)))
    }

    pub(super) fn load(&self, addr: u64, bytes: u8) -> u64 {
        let addr = self.byte_address(addr, 0);
        if !self
            .space
            .allows(self.ranges(addr, bytes), /* write */ false)
        {
            return 0;
        }
        if !self.undefined.is_empty()
            && let Some(at) = (0..u64::from(bytes))
                .map(|offset| self.byte_address(addr, offset))
                .find(|at| self.undefined.contains(at))
        {
            self.space.undefined(at);
            return 0;
        }
        let value = match self.memory.word(addr, bytes) {
            None if !self.memory.touches(addr, bytes) => self.space.word(addr, bytes),
            value => value,
        };
        if let Some(value) = value {
            return if self.big_endian {
                value.swap_bytes() >> (64 - 8 * u32::from(bytes))
            } else {
                value
            };
        }
        (0..u64::from(bytes)).fold(0, |value, offset| {
            let place = self.place(offset, bytes);
            let at = self.byte_address(addr, offset);
            let byte = self.memory.get(at).unwrap_or_else(|| {
                self.space.unwritten(at);
                self.space.byte(at)
            });
            value | (u64::from(byte) << (8 * place))
        })
    }

    pub(super) fn store(&mut self, addr: u64, value: u64, bytes: u8) {
        let addr = self.byte_address(addr, 0);
        if !self
            .space
            .allows(self.ranges(addr, bytes), /* write */ true)
        {
            return;
        }
        let width = usize::from(bytes);
        let mut held = value.to_le_bytes();
        if self.big_endian {
            held[..width].reverse();
        }
        let mut rest = &held[..width];
        for (at, size) in self.ranges(addr, bytes) {
            let (now, later) = rest.split_at(size as usize);
            if !self.undefined.is_empty() {
                for offset in 0..size {
                    self.undefined.remove(&(at + offset));
                }
            }
            self.memory.insert_all(at, now);
            rest = later;
        }
    }

    /// Writes a byte without a check.
    pub(super) fn set_byte(&mut self, address: u64, byte: u8) {
        self.undefined.remove(&address);
        self.memory.insert(address, byte);
    }

    pub(super) fn is_undefined(&self, addr: u64, bytes: u8) -> bool {
        !self.undefined.is_empty()
            && (0..u64::from(bytes))
                .all(|offset| self.undefined.contains(&self.byte_address(addr, offset)))
    }

    /// Stores a value that is not known: only reading it is an error.
    pub(super) fn store_undefined(&mut self, addr: u64, bytes: u8) {
        self.store(addr, 0, bytes);
        for offset in 0..u64::from(bytes) {
            let at = self.byte_address(addr, offset);
            self.memory.remove(at);
            self.undefined.insert(at);
        }
    }

    /// The two halves of each value of the x87 register stack that `args`
    /// round to the doubles `values`.
    pub(super) fn x87_operands(
        &self,
        args: &[Expr],
        values: &[u64],
        resolved: &[(&Expr, u64)],
    ) -> Result<Vec<u64>, &'static str> {
        use vlk_ir::ir::Operation::{ExtendSignificand, ExtendTop, RoundExtended};
        use vlk_types::types::Precision::Double;
        let mut operands = Vec::new();
        for (arg, value) in args.iter().zip(values) {
            if let Expr::Apply {
                op: RoundExtended(_),
                args: halves,
            } = arg
            {
                for half in halves {
                    operands.push(self.eval_resolved(half, resolved)?);
                }
            } else {
                operands.extend(
                    [
                        ExtendSignificand {
                            from: Double,
                            quiet: true,
                        },
                        ExtendTop(Double),
                    ]
                    .map(|half| vlk_ir::ir::semantics::apply(half, &[*value])),
                );
            }
        }
        Ok(operands)
    }

    pub(super) fn eval(&self, expr: &Expr) -> Result<u64, &'static str> {
        self.eval_resolved(expr, &[])
    }

    pub(super) fn eval_resolved(
        &self,
        expr: &Expr,
        resolved: &[(&Expr, u64)],
    ) -> Result<u64, &'static str> {
        for (operand, value) in resolved {
            if std::ptr::eq(*operand, expr) {
                return Ok(*value);
            }
        }
        Ok(match expr {
            Expr::Apply { op, args } => self.applied(*op, args, resolved)?,
            Expr::Reg { index, width } => {
                let value = match self.registers.get(*index) {
                    Some(value) => value,
                    None if S::STRICT => return Err("read of an undefined register"),
                    None => self.space.register(*index),
                };
                self.narrowed(*index, value) & mask(u32::from(*width))
            }
            Expr::Const(value, _) => *value,
            Expr::Load {
                addr,
                width,
                signed,
            } => {
                let value = self.load(self.eval_resolved(addr, resolved)?, *width);
                if *signed {
                    sign_extend(value, u32::from(*width) * 8) as u64
                } else {
                    value
                }
            }
            Expr::SignExtend { value, width } => {
                sign_extend(self.eval_resolved(value, resolved)?, u32::from(*width) * 8) as u64
            }
            Expr::Select(select) => {
                let Select {
                    cond,
                    width,
                    lhs,
                    rhs,
                    then,
                    els,
                    ..
                } = &**select;
                let bits = u32::from(*width);
                if holds(
                    *cond,
                    self.eval_resolved(lhs, resolved)?,
                    self.eval_resolved(rhs, resolved)?,
                    bits,
                ) {
                    self.eval_resolved(then, resolved)?
                } else {
                    self.eval_resolved(els, resolved)?
                }
            }
            Expr::Bin {
                op,
                width,
                lhs,
                rhs,
                ..
            } => {
                let (a, b) = (
                    self.eval_resolved(lhs, resolved)?,
                    self.eval_resolved(rhs, resolved)?,
                );
                let bits = u32::from(*width);
                match vlk_ir::ir::semantics::scalar(*op, a, b, bits) {
                    Some(value) => value,
                    None => return Err("division by zero"),
                }
            }
        })
    }

    /// The result of `op`. Apart from the rest of the evaluation, which needs no room for
    /// what this keeps.
    #[inline(never)]
    fn applied(
        &self,
        op: Operation,
        args: &[Expr],
        resolved: &[(&Expr, u64)],
    ) -> Result<u64, &'static str> {
        let mut values = Vec::new();
        for arg in args {
            values.push(self.eval_resolved(arg, resolved)?);
        }
        if S::STRICT && op == Operation::Undefined {
            return Err("undefined operation result");
        }
        if op.is_approximate() {
            return Err("a result that processors approximate each in its own way");
        }
        if semantics::faults(op, &values) {
            return Err("division by zero");
        }
        let result = semantics::apply(op, &values);
        Ok(match nan::x87(op, args) {
            Some(arithmetic) if f64::from_bits(result).is_nan() => {
                let operands = self.x87_operands(args, &values, resolved)?;
                nan::x87_result(arithmetic, &operands)
            }
            _ => nan::result(self.isa, op, &values, result),
        })
    }

    pub(super) fn assign(&mut self, dest: RegRef, value: u64) {
        self.registers
            .insert(dest.index, value & mask(u32::from(dest.width)));
    }
}

impl<S: Space> Values for Machine<S> {
    type Value = u64;
    type Error = &'static str;

    fn invalid(message: &'static str) -> &'static str {
        message
    }
    fn constant(&self, value: u64) -> u64 {
        value
    }
    fn known(&self, value: &u64) -> Option<u64> {
        Some(*value)
    }
    fn resolve(&mut self, value: &u64) -> Result<u64, &'static str> {
        Ok(*value)
    }
    fn binary(&mut self, op: BinOp, left: &u64, right: &u64) -> Result<u64, &'static str> {
        semantics::scalar(op, *left, *right, 64).ok_or("division by zero")
    }
    fn low(&mut self, value: &u64, bits: u32) -> Result<u64, &'static str> {
        Ok(value & semantics::mask(bits))
    }
    fn sign_extend(&mut self, value: &u64, bits: u32) -> Result<u64, &'static str> {
        Ok(semantics::sign_extend(*value, bits) as u64)
    }
    fn choose(
        &mut self,
        condition: (Cond, &u64, &u64),
        then: &u64,
        otherwise: &u64,
    ) -> Result<u64, &'static str> {
        let holds = self.decide(condition, true)?;
        Ok(if holds { *then } else { *otherwise })
    }
    fn decide(
        &mut self,
        (cond, left, right): (Cond, &u64, &u64),
        _first: bool,
    ) -> Result<bool, &'static str> {
        Ok(semantics::holds(cond, *left, *right, 64))
    }

    fn load(&mut self, address: u64, width: u8) -> Result<u64, &'static str> {
        Ok(Machine::load(self, address, width))
    }
    fn store(&mut self, address: u64, value: &u64, width: u8) -> Result<(), &'static str> {
        Machine::store(self, address, *value, width);
        Ok(())
    }
}

impl<S: Space> Registers for Machine<S> {
    fn operand(&mut self, operand: &Expr, _bits: u32) -> Result<u64, &'static str> {
        self.eval(operand)
    }
    fn assign(&mut self, register: RegRef, value: u64) -> Result<(), &'static str> {
        Machine::assign(self, register, value);
        Ok(())
    }
}
