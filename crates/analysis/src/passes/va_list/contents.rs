//! What the bytes of the frame and the registers are known to hold: constants,
//! addresses in the frame, and what other bytes of the frame hold.

use rustc_hash::FxHashMap;
use vlk_arch::arch::RegisterIndex;

use vlk_ir::ir::cfg::{self, Cfg};
use vlk_ir::ir::va_list::{expansion, is_list, is_list_access};
use vlk_ir::ir::{BinOp, Expr, FunctionIr, MachineInstruction, Stmt, StmtKind};

use super::{List, slot};

/// One byte of a value.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Byte {
    Number(u8),
    /// Of the address so far from the stack pointer on entry, counted from the lowest.
    Address(i64, u8),
    /// What the byte of the frame at the offset holds now.
    Frame(i64),
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum Place {
    Register(RegisterIndex, u8),
    Frame(i64),
}

/// The bytes known to be another one or a constant.
pub(super) type Contents = FxHashMap<Place, Byte>;

pub(super) type Value = [Option<Byte>; 8];

fn number(value: u64) -> Value {
    value.to_le_bytes().map(|byte| Some(Byte::Number(byte)))
}

/// The first `width` bytes of `value`, where all are known.
fn constant(value: &Value, width: u8) -> Option<u64> {
    let bytes = value.iter().take(usize::from(width)).enumerate();
    bytes
        .map(|(at, byte)| match byte {
            Some(Byte::Number(byte)) => Some(u64::from(*byte) << (8 * at)),
            _ => None,
        })
        .sum()
}

/// Sets each register that loads an address in the frame between the saves of the argument
/// registers to that address, and tells whether there is one: compilers mix the code that
/// copies a list with the saves.
pub(super) fn read_addresses(ir: &mut FunctionIr, pointer: u8, sp: RegisterIndex) -> bool {
    let last = crate::passes::register_saves::register_saves(ir)
        .into_iter()
        .flat_map(|saves| saves.stores)
        .filter(|(block, _)| *block == 0)
        .map(|(_, position)| position)
        .max();
    let frame = Frame {
        sp,
        big_endian: ir.big_endian,
        pointer,
        own: Vec::new(),
    };
    let mut known = Contents::default();
    let mut found = false;
    for stmt in ir.code.blocks[0].stmts.iter_mut().take(last.unwrap_or(0)) {
        if let StmtKind::Assign { value, .. } = &mut stmt.kind
            && matches!(value, Expr::Load { .. })
            && let Some(at) = frame.points(&frame.value(&known, value))
        {
            *value = super::address(sp, at);
            found = true;
        }
        frame.step(&mut known, stmt);
    }
    found
}

/// The frame of a function, with the places its lists and saved registers have there.
pub(super) struct Frame {
    sp: RegisterIndex,
    big_endian: bool,
    pointer: u8,
    /// Where nothing writes that does not name it.
    own: Vec<(i64, i64)>,
}

impl Frame {
    pub fn new(lists: &[List], saved: &[(i64, u8)], big_endian: bool) -> Self {
        let descriptor = lists[0].layout.list.descriptor();
        let ends = |list: &List| (list.base, list.base + descriptor.size);
        let saved = saved
            .iter()
            .map(|(at, width)| (*at, at + i64::from(*width)));
        Self {
            sp: lists[0].sp,
            big_endian,
            pointer: descriptor.pointer,
            own: saved.chain(lists.iter().map(ends)).collect(),
        }
    }

    /// Whether `[from, to)` lies apart from the lists and the saved registers.
    pub fn apart(&self, from: i64, to: i64) -> bool {
        self.own
            .iter()
            .all(|(start, end)| to <= *start || *end <= from)
    }

    /// What is known as each block starts.
    pub fn entries(&self, ir: &FunctionIr) -> Vec<Option<Contents>> {
        cfg::forward(
            &mut cfg::analysis(
                |known: &mut Contents, _, stmt| self.step(known, stmt),
                cfg::agree,
            ),
            &ir.code.blocks,
            &Cfg::of(ir),
            [(0, Contents::default())],
        )
    }

    /// Whether the `width` bytes at the two places are the same.
    pub fn same(known: &Contents, one: i64, other: i64, width: u8) -> bool {
        let mut bytes = (0..width).map(i64::from);
        bytes.all(|by| Self::at(known, one + by) == Self::at(known, other + by))
    }

    pub fn at(known: &Contents, offset: i64) -> Byte {
        let place = Place::Frame(offset);
        known.get(&place).copied().unwrap_or(Byte::Frame(offset))
    }

    pub fn address(&self, offset: i64) -> Value {
        std::array::from_fn(|byte| {
            let byte = byte as u8;
            Some(if byte < self.pointer {
                Byte::Address(offset, byte)
            } else {
                Byte::Number(0)
            })
        })
    }

    pub fn points(&self, value: &Value) -> Option<i64> {
        let Some(Byte::Address(offset, 0)) = value[0] else {
            return None;
        };
        (*value == self.address(offset)).then_some(offset)
    }

    /// Where in memory the byte of a value `width` bytes wide lies.
    pub fn position(&self, byte: usize, width: u8) -> i64 {
        if self.big_endian {
            i64::from(width) - 1 - byte as i64
        } else {
            byte as i64
        }
    }

    /// `expr` as a constant or an address in the frame, where it is known to be one.
    pub fn known(&self, known: &Contents, expr: &Expr) -> Option<Expr> {
        let value = self.value(known, expr);
        if let Some(at) = self.points(&value) {
            return Some(super::address(self.sp, at));
        }
        if let Expr::Load {
            width,
            signed: true,
            ..
        } = expr
        {
            let shift = 64 - 8 * u32::from(*width);
            let low = constant(&value, *width)? << shift;
            return Some(Expr::number((low as i64 >> shift) as u64));
        }
        constant(&value, 8).map(Expr::number)
    }

    pub fn value(&self, known: &Contents, expr: &Expr) -> Value {
        if let Some(offset) = slot(expr, self.sp) {
            return self.address(offset);
        }
        let above = |byte: usize, width: u8| byte >= usize::from(width);
        match expr {
            Expr::Const(value, _) => number(*value),
            Expr::Reg { index, width } => std::array::from_fn(|byte| {
                if above(byte, width / 8) {
                    Some(Byte::Number(0))
                } else {
                    known.get(&Place::Register(*index, byte as u8)).copied()
                }
            }),
            Expr::Load {
                addr,
                width,
                signed,
            } => {
                let from = self.points(&self.value(known, addr));
                std::array::from_fn(|byte| {
                    if above(byte, *width) {
                        (!signed).then_some(Byte::Number(0))
                    } else {
                        from.map(|from| Self::at(known, from + self.position(byte, *width)))
                    }
                })
            }
            Expr::Bin { op, lhs, rhs, .. } => {
                let (left, right) = (self.value(known, lhs), self.value(known, rhs));
                let constant = match **rhs {
                    Expr::Const(value, _) => Some(value),
                    _ => None,
                };
                match (op, constant) {
                    (BinOp::Add, Some(by)) if self.points(&left).is_some() => self
                        .points(&left)
                        .and_then(|offset| offset.checked_add(by as i64))
                        .map_or([None; 8], |offset| self.address(offset)),
                    (BinOp::And, Some(mask)) => {
                        let mask = mask.to_le_bytes();
                        std::array::from_fn(|byte| match (mask[byte], left[byte]) {
                            (0, _) => Some(Byte::Number(0)),
                            (0xff, value) => value,
                            (mask, Some(Byte::Number(value))) => Some(Byte::Number(value & mask)),
                            _ => None,
                        })
                    }
                    (BinOp::Or, _) => std::array::from_fn(|byte| match (left[byte], right[byte]) {
                        (Some(Byte::Number(0)), value) | (value, Some(Byte::Number(0))) => value,
                        (Some(Byte::Number(one)), Some(Byte::Number(other))) => {
                            Some(Byte::Number(one | other))
                        }
                        _ => None,
                    }),
                    (BinOp::Shl | BinOp::Shr, Some(by)) if by < 64 && by % 8 == 0 => {
                        let by = by as usize / 8;
                        let from = |byte: usize| match op {
                            BinOp::Shl => byte.checked_sub(by),
                            _ => Some(byte + by).filter(|byte| *byte < 8),
                        };
                        std::array::from_fn(|byte| {
                            from(byte).map_or(Some(Byte::Number(0)), |byte| left[byte])
                        })
                    }
                    _ => self.computed(known, expr),
                }
            }
            _ => self.computed(known, expr),
        }
    }

    /// The value of an operation on constants alone.
    fn computed(&self, known: &Contents, expr: &Expr) -> Value {
        let mut expr = expr.clone();
        for child in vlk_ir::ir::visit::children_mut(&mut expr) {
            match self.known(known, child) {
                Some(value @ Expr::Const(..)) => *child = value,
                _ => return [None; 8],
            }
        }
        vlk_ir::ir::semantics::evaluate(&expr, &|_| None).map_or([None; 8], number)
    }

    /// Forgets what the bytes `written` names hold, and what else is one of them.
    fn forget(known: &mut Contents, written: impl Fn(i64) -> bool) {
        known.retain(|place, byte| {
            !matches!(place, Place::Frame(at) if written(*at))
                && !matches!(byte, Byte::Frame(at) if written(*at))
        });
    }

    pub fn step(&self, known: &mut Contents, stmt: &Stmt) {
        let own = |at: i64| {
            self.own
                .iter()
                .any(|(start, end)| (*start..*end).contains(&at))
        };
        match &stmt.kind {
            StmtKind::Assign { dest, value } => {
                let value = self.value(known, value);
                let bytes = usize::from(dest.width / 8);
                for (byte, held) in value.into_iter().enumerate() {
                    let held = match held {
                        _ if byte < bytes => held,
                        _ if bytes >= 4 => Some(Byte::Number(0)),
                        _ => None,
                    };
                    let place = Place::Register(dest.index, byte as u8);
                    match held {
                        Some(held) => known.insert(place, held),
                        None => known.remove(&place),
                    };
                }
            }
            StmtKind::Store { addr, value, width } => {
                let stored = self.value(known, value);
                let Some(to) = self.points(&self.value(known, addr)) else {
                    Self::forget(known, |at| !own(at));
                    return;
                };
                Self::forget(known, |at| (to..to + i64::from(*width)).contains(&at));
                for (byte, held) in stored.into_iter().enumerate().take(usize::from(*width)) {
                    let at = to + self.position(byte, *width);
                    match held {
                        // What was there is gone.
                        Some(Byte::Frame(from)) if (to..to + i64::from(*width)).contains(&from) => {
                        }
                        Some(held) => {
                            known.insert(Place::Frame(at), held);
                        }
                        None => {}
                    }
                }
            }
            StmtKind::Machine {
                instruction: MachineInstruction::VaArg(arg),
                inputs,
                outputs,
            } => {
                if let Some(list) = inputs.first().and_then(|list| slot(list, self.sp)) {
                    // Where the registers are saved stays as it is.
                    let descriptor = arg.layout.descriptor();
                    let tops = &descriptor.tops[..arg.layout.areas()];
                    let moves = |by: i64| {
                        (0..descriptor.size).contains(&by)
                            && !tops.iter().any(|top| {
                                (*top..top + i64::from(descriptor.pointer)).contains(&by)
                            })
                    };
                    Self::forget(known, |at| moves(at - list));
                }
                for output in outputs {
                    known.retain(
                        |place, _| !matches!(place, Place::Register(index, _) if *index == output.index),
                    );
                }
            }
            _ if is_list_access(stmt) => {
                for stmt in expansion(stmt, self.big_endian).into_iter().flatten() {
                    self.step(known, &stmt);
                }
            }
            StmtKind::Call(_) | StmtKind::Machine { .. } | StmtKind::Unsupported { .. } => {
                let handed: Vec<(i64, i64)> = stmt
                    .operands()
                    .into_iter()
                    .filter_map(|operand| {
                        let operand = match operand {
                            Expr::Apply { args, .. } if is_list(operand) => args.first()?,
                            operand => operand,
                        };
                        let at = self.points(&self.value(known, operand))?;
                        let holds = |range: &&(i64, i64)| (range.0..range.1).contains(&at);
                        self.own.iter().find(holds).copied()
                    })
                    .collect();
                let within = |at: i64| {
                    handed
                        .iter()
                        .any(|(start, end)| (*start..*end).contains(&at))
                };
                Self::forget(known, |at| !own(at) || within(at));
                vlk_ir::ir::visit::for_each_write(stmt, |register| {
                    for byte in 0..8 {
                        known.remove(&Place::Register(register, byte));
                    }
                });
            }
            _ => {}
        }
    }
}
