use vlk_analysis::ssa::ranges;
use vlk_analysis::ssa::ranges::Fact;
use vlk_arch::arch::RegisterIndex;
use vlk_ir::ir::{BinOp, Expr, RegRef, Select};

use super::{Runner, Stop};

impl Runner<'_> {
    pub(super) fn register_fact(&self, register: RegisterIndex, bits: u32) -> Result<Fact, Stop> {
        let bits = if vlk_arch::arch::narrow_registers(self.program.image().isa).contains(&register)
        {
            bits.min(32)
        } else {
            bits
        };
        if let Some(fact) = self.facts.get(register) {
            return Ok(fact.truncate(bits));
        }
        match self.machine.registers.get(register) {
            Some(value) => Ok(Fact::constant(value).truncate(bits)),
            None if self.recovery.is_none() => Ok(Fact::TOP.truncate(bits)),
            None => Err(Stop::Error("read of an undefined register".to_owned())),
        }
    }

    /// Assigns a register; a Windows exception can take it back until the next
    /// instruction begins.
    pub(super) fn assign_register(&mut self, dest: RegRef, value: u64) {
        if let Some(windows) = &mut self.windows {
            windows.overwritten.push((
                dest.index,
                self.machine.registers.get(dest.index),
                self.facts.get(dest.index),
            ));
        }
        self.machine.assign(dest, value);
    }

    /// A register of which nothing is known has no value, and a fact of its own only while
    /// strings are recovered.
    pub(super) fn assign_fact(&mut self, dest: RegRef, fact: Fact) {
        let width = u32::from(dest.width);
        let fact = fact.truncate(width);
        self.assign_register(dest, fact.ones);
        let known = (fact.zeros | fact.ones) & vlk_ir::ir::semantics::mask(width);
        if known == 0 && self.recovery.is_none() {
            self.machine.registers.remove(dest.index);
            self.facts.remove(dest.index);
        } else if fact.singleton().is_some() {
            self.facts.remove(dest.index);
        } else {
            self.facts.insert(dest.index, fact);
        }
    }

    pub(super) fn value_fact(&self, expression: &Expr) -> Result<Fact, Stop> {
        match expression {
            Expr::Reg { index, width } => self.register_fact(*index, u32::from(*width)),
            Expr::Const(value, _) => Ok(Fact::constant(*value)),
            Expr::Load {
                addr,
                width,
                signed,
            } => {
                let address = self.eval(addr)?;
                if self.recovery.is_some() {
                    return self.recovery_load(address, *width, *signed);
                }
                let load = Expr::Load {
                    addr: Box::new(Expr::number(address)),
                    width: *width,
                    signed: *signed,
                };
                self.machine_value(&load).map(Fact::constant)
            }
            Expr::SignExtend { value, width } => {
                Ok(self.value_fact(value)?.sign_extend(u32::from(*width) * 8))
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
                let left = self.eval(lhs)?;
                let right = self.eval(rhs)?;
                if crate::eval::holds(*cond, left, right, u32::from(*width)) {
                    self.value_fact(then)
                } else {
                    self.value_fact(els)
                }
            }
            Expr::Apply { op, args } => {
                let mut values = Vec::new();
                for arg in args {
                    values.push(Expr::number(self.eval(arg)?));
                }
                let applied = Expr::Apply {
                    op: *op,
                    args: values.into(),
                };
                self.machine_value(&applied).map(Fact::constant)
            }
            Expr::Bin {
                op,
                width,
                lhs,
                rhs,
                ..
            } => {
                let left = self.value_fact(lhs)?;
                let right = self.value_fact(rhs)?;
                if let (Some(left), Some(right)) = (left.singleton(), right.singleton()) {
                    let value = vlk_ir::ir::semantics::scalar(*op, left, right, (*width).into());
                    return match value {
                        Some(value) => Ok(Fact::constant(value)),
                        None if self.windows.is_some() => Err(self.windows_divide_fault()),
                        None => Err(Stop::Error("division by zero".to_owned())),
                    };
                }
                if matches!(op, BinOp::DivS | BinOp::DivU | BinOp::ModS | BinOp::ModU) {
                    return Err(Stop::Error(
                        "division uses an undefined register".to_owned(),
                    ));
                }
                let operation = Expr::op(*op, *width, Expr::reg(0, 64), Expr::reg(1, 64));
                let result = ranges::expression(&operation, &|index, _| {
                    Some(if index == 0 { left } else { right })
                });
                Ok(result.unwrap_or(Fact::TOP))
            }
        }
    }
}
