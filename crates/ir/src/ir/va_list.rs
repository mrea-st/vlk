//! Variable argument lists: how each ABI lays one out, and `va_start`, `va_arg`,
//! `va_copy` and `va_end` on one, whose meaning is the plain statements they
//! expand to.

use rustc_hash::FxHashSet;

use super::cfg::{Cfg, analysis, common, forward};
use super::{
    BinOp, Block, Cond, Expr, FunctionIr, MachineInstruction, Operation, RegRef, Stmt, StmtKind,
};

pub use vlk_types::types::variadic::{Descriptor, ListLayout as Layout};

/// `va_start`: saves the argument registers to the save area and sets up
/// the list. The inputs are the list's address; where the first argument
/// past the registers lies; the save areas the list points to (the area
/// itself for System V and `PowerPC`, the tops of the integer and the
/// floating-point areas for AAPCS64, none for a pointer); the integer
/// argument registers saved, from the one at position `first` on; the
/// last `floats` floating-point argument registers, low half then high
/// half where the area keeps 16 bytes of each; and, when `guarded`, the
/// register whose low byte, when zero, leaves the floating-point saves out.
/// One that starts a list `again`, the same or another, saves no register: the
/// areas still hold them. The AAPCS64 list counts only the `floats` saved.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub struct Start {
    pub layout: Layout,
    /// The named integer and floating-point parameters.
    pub named: u8,
    pub named_floats: u8,
    pub first: u8,
    pub floats: u8,
    pub guarded: bool,
    pub again: bool,
}

/// `va_arg`: the next argument of the list at the input, `width` bytes
/// read as `signed` says, into the output, and the list then points past
/// it. A list that is a pointer moves first and the argument is read
/// through where it moved from.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub struct Arg {
    pub layout: Layout,
    pub float: bool,
    pub width: u8,
    pub signed: bool,
}

fn offset(expr: &Expr, by: i64) -> Expr {
    Expr::bin(BinOp::Add, expr.clone(), Expr::number(by as u64))
}

fn load(addr: Expr, width: u8) -> Expr {
    Expr::Load {
        addr: Box::new(addr),
        width,
        signed: false,
    }
}

fn masked(value: Expr, mask: u64) -> Expr {
    if mask == u64::MAX {
        value
    } else {
        Expr::bin(BinOp::And, value, Expr::number(mask))
    }
}

impl Start {
    fn expand(self, inputs: &[Expr], at: Option<u64>) -> Vec<Stmt> {
        let store = |addr: Expr, value: Expr, width: u8| Stmt {
            at,
            kind: StmtKind::Store { addr, value, width },
        };
        let layout = self.layout;
        let descriptor = layout.descriptor();
        let (list, overflow) = (&inputs[0], &inputs[1]);
        let areas = &inputs[2..2 + layout.areas()];
        let floats = if self.again {
            0
        } else {
            usize::from(self.floats) * layout.float_halves()
        };
        let guard = self.guarded.then(|| &inputs[inputs.len() - 1]);
        let saved = &inputs[2 + areas.len()..inputs.len() - usize::from(self.guarded) - floats];
        let float_values = &inputs[2 + areas.len() + saved.len()..][..floats];
        let first = i64::from(self.first);
        let named = i64::from(self.named);
        let mut stmts = Vec::new();
        for (position, value) in (first..).zip(saved) {
            let (addr, width) = match layout {
                Layout::SysV => (offset(&areas[0], 8 * position), 8),
                Layout::Aapcs64 => (offset(&areas[0], -8 * (8 - position)), 8),
                Layout::PowerPc => (offset(&areas[0], 4 * position), 4),
                Layout::Pointer { word, .. } => {
                    (offset(overflow, i64::from(word) * (position - named)), word)
                }
            };
            stmts.push(store(addr, value.clone(), width));
        }
        for (part, value) in float_values.iter().enumerate() {
            let part = part as i64 + (8 - i64::from(self.floats)) * layout.float_halves() as i64;
            let addr = match layout {
                Layout::SysV => offset(&areas[0], 48 + 8 * part),
                Layout::Aapcs64 => offset(&areas[1], -16 * (8 - part / 2) + 8 * (part % 2)),
                Layout::PowerPc => offset(&areas[0], 32 + 8 * part),
                Layout::Pointer { .. } => continue,
            };
            let value = match guard {
                Some(guard) => Expr::select(
                    Cond::Eq,
                    8,
                    Expr::bin(BinOp::And, guard.clone(), Expr::number(0xff)),
                    Expr::number(0),
                    load(addr.clone(), 8),
                    value.clone(),
                ),
                None => value.clone(),
            };
            stmts.push(store(addr, value, 8));
        }
        let named_floats = i64::from(self.named_floats);
        let counts = match layout {
            Layout::SysV => [8 * named, 48 + 16 * named_floats],
            Layout::Aapcs64 => [
                -8 * (8 - named),
                if self.floats == 0 {
                    0
                } else {
                    -16 * (8 - named_floats)
                },
            ],
            Layout::PowerPc => [named, named_floats],
            Layout::Pointer { .. } => [0, 0],
        };
        for (field, count) in descriptor.offsets.iter().zip(counts) {
            if let Some(field) = field {
                stmts.push(store(
                    offset(list, *field),
                    Expr::number(count as u64),
                    descriptor.counter,
                ));
            }
        }
        stmts.push(store(
            offset(list, descriptor.stack),
            overflow.clone(),
            descriptor.pointer,
        ));
        if layout.areas() > 0 {
            for (class, area) in areas.iter().enumerate() {
                let field = match layout {
                    Layout::Aapcs64 => descriptor.tops[class],
                    _ => descriptor.tops[0],
                };
                stmts.push(store(offset(list, field), area.clone(), descriptor.pointer));
            }
        }
        stmts
    }
}

impl Arg {
    /// The address and width of each field of the list at `list` that this may read.
    #[must_use]
    pub fn fields(self, list: &Expr) -> Vec<(Expr, u8)> {
        let descriptor = self.layout.descriptor();
        let class = usize::from(self.float);
        let mut fields = vec![(offset(list, descriptor.stack), descriptor.pointer)];
        if let Some(count) = descriptor.offsets[class] {
            fields.push((offset(list, count), descriptor.counter));
            fields.push((offset(list, descriptor.tops[class]), descriptor.pointer));
        }
        fields
    }

    /// Whether the argument is an integer that takes two registers: a
    /// `long long` in the 32-bit `PowerPC` list.
    #[must_use]
    pub fn is_register_pair(self) -> bool {
        matches!(self.layout, Layout::PowerPc) && !self.float && self.width == 8
    }

    /// A `long long` in the 32-bit `PowerPC` list: the count is rounded up
    /// to an even register, and the argument takes the pair from there
    /// while one is left; past them the count is set to eight, and the
    /// argument is read from the overflow area rounded up to eight bytes.
    /// It is read a word at a time, the high word first.
    fn expand_pair(self, list: &Expr, dest: RegRef, at: Option<u64>) -> Vec<Stmt> {
        let store = |addr: Expr, value: Expr, width: u8| Stmt {
            at,
            kind: StmtKind::Store { addr, value, width },
        };
        let descriptor = self.layout.descriptor();
        let mask = self.layout.address_mask();
        let stack_at = offset(list, descriptor.stack);
        let stack = load(stack_at.clone(), descriptor.pointer);
        let count_at = offset(list, descriptor.offsets[0].unwrap_or(0));
        let count = load(count_at.clone(), descriptor.counter);
        let aligned = Expr::bin(
            BinOp::And,
            Expr::bin(
                BinOp::Add,
                count.clone(),
                Expr::bin(BinOp::And, count, Expr::number(1)),
            ),
            Expr::number(0xff),
        );
        let limit = descriptor.limits[0];
        let in_registers = |then: Expr, els: Expr| {
            Expr::select(
                Cond::Cc,
                8,
                aligned.clone(),
                Expr::number(limit as u64 - 1),
                then,
                els,
            )
        };
        let top = load(offset(list, descriptor.tops[0]), descriptor.pointer);
        let saved = masked(
            Expr::bin(
                BinOp::Add,
                top,
                Expr::bin(
                    BinOp::Mul,
                    aligned.clone(),
                    Expr::number(descriptor.slots[0].1 as u64),
                ),
            ),
            mask,
        );
        let next = masked(
            Expr::bin(BinOp::And, offset(&stack, 7), Expr::number(!7)),
            mask,
        );
        let past = offset(&next, 8);
        let address = Expr::Reg {
            index: dest.index,
            width: 64,
        };
        let word = |addr: Expr| Expr::Load {
            addr: Box::new(addr),
            width: 4,
            signed: false,
        };
        vec![
            Stmt {
                at,
                kind: StmtKind::Assign {
                    dest,
                    value: in_registers(saved, next),
                },
            },
            Stmt {
                at,
                kind: StmtKind::Assign {
                    dest,
                    value: Expr::bin(
                        BinOp::Or,
                        Expr::bin(BinOp::Shl, word(address.clone()), Expr::number(32)),
                        word(masked(offset(&address, 4), mask)),
                    ),
                },
            },
            store(stack_at, in_registers(stack, past), descriptor.pointer),
            store(
                count_at,
                in_registers(offset(&aligned, 2), Expr::number(limit as u64)),
                descriptor.counter,
            ),
        ]
    }

    fn expand(self, list: &Expr, dest: RegRef, big_endian: bool, at: Option<u64>) -> Vec<Stmt> {
        if self.is_register_pair() {
            return self.expand_pair(list, dest, at);
        }
        let store = |addr: Expr, value: Expr, width: u8| Stmt {
            at,
            kind: StmtKind::Store { addr, value, width },
        };
        let layout = self.layout;
        let descriptor = layout.descriptor();
        let class = usize::from(self.float);
        let mask = layout.address_mask();
        let stack_at = offset(list, descriptor.stack);
        let stack = load(stack_at.clone(), descriptor.pointer);
        let (size, alignment) = descriptor.stack_slots[class];
        let next = match alignment {
            Some(alignment) => masked(
                Expr::bin(
                    BinOp::And,
                    offset(&stack, alignment - 1),
                    Expr::number(!(alignment as u64 - 1)),
                ),
                mask,
            ),
            None => stack.clone(),
        };
        let past = offset(&next, size);
        let padding = i64::from(self.width) < size && big_endian;
        let argument = if padding {
            offset(&next, size - i64::from(self.width))
        } else {
            next
        };
        let assign = |addr: Expr| Stmt {
            at,
            kind: StmtKind::Assign {
                dest,
                value: Expr::Load {
                    addr: Box::new(addr),
                    width: self.width,
                    signed: self.signed,
                },
            },
        };
        let Some(count_field) = descriptor.offsets[class] else {
            // The list first moves past the argument, which is then read
            // through where it moved from.
            let moved = masked(
                offset(&load(stack_at.clone(), descriptor.pointer), -size),
                mask,
            );
            let argument = if padding {
                offset(&moved, size - i64::from(self.width))
            } else {
                moved
            };
            return vec![store(stack_at, past, descriptor.pointer), assign(argument)];
        };
        let count_at = offset(list, count_field);
        let count = load(count_at.clone(), descriptor.counter);
        let top = load(offset(list, descriptor.tops[class]), descriptor.pointer);
        let step = descriptor.steps[class];
        match layout {
            Layout::Aapcs64 => {
                let taken = masked(offset(&count, step), 0xffff_ffff);
                let saved = Expr::bin(
                    BinOp::Add,
                    top,
                    Expr::SignExtend {
                        value: Box::new(count.clone()),
                        width: 4,
                    },
                );
                let in_registers = |then: Expr, els: Expr| {
                    Expr::select(
                        Cond::Lt,
                        32,
                        count.clone(),
                        Expr::number(0),
                        Expr::select(
                            Cond::Le,
                            32,
                            taken.clone(),
                            Expr::number(0),
                            then,
                            els.clone(),
                        ),
                        els,
                    )
                };
                vec![
                    assign(in_registers(saved, argument)),
                    store(stack_at, in_registers(stack, past), descriptor.pointer),
                    store(
                        count_at,
                        Expr::select(Cond::Lt, 32, count.clone(), Expr::number(0), taken, count),
                        descriptor.counter,
                    ),
                ]
            }
            _ => {
                let (bias, scale) = descriptor.slots[class];
                let saved = masked(
                    offset(
                        &Expr::bin(
                            BinOp::Add,
                            top,
                            Expr::bin(BinOp::Mul, count.clone(), Expr::number(scale as u64)),
                        ),
                        bias,
                    ),
                    mask,
                );
                // System V counts bytes and takes a register while the count
                // leaves room for one; `PowerPC` counts registers and, past
                // them, takes no more.
                let (cond, limit, spent) = match layout {
                    Layout::SysV => (Cond::Ls, descriptor.limits[class] - step, count.clone()),
                    _ => (
                        Cond::Cc,
                        descriptor.limits[class],
                        Expr::number(descriptor.limits[class] as u64),
                    ),
                };
                let in_registers = |then: Expr, els: Expr| {
                    Expr::select(
                        cond,
                        8 * descriptor.counter,
                        count.clone(),
                        Expr::number(limit as u64),
                        then,
                        els,
                    )
                };
                vec![
                    assign(in_registers(saved, argument)),
                    store(stack_at, in_registers(stack, past), descriptor.pointer),
                    store(
                        count_at,
                        in_registers(offset(&count, step), spent),
                        descriptor.counter,
                    ),
                ]
            }
        }
    }
}

/// `va_copy` of the list at `from` to the one at `to`, a word at a time.
fn copy(layout: Layout, to: &Expr, from: &Expr, at: Option<u64>) -> Vec<Stmt> {
    let descriptor = layout.descriptor();
    let word = descriptor.pointer;
    (0..descriptor.size)
        .step_by(usize::from(word))
        .map(|by| Stmt {
            at,
            kind: StmtKind::Store {
                addr: offset(to, by),
                value: load(offset(from, by), word),
                width: word,
            },
        })
        .collect()
}

/// Whether `expr` is a list a call takes, or the address of one.
#[must_use]
pub fn is_list(expr: &Expr) -> bool {
    matches!(
        expr,
        Expr::Apply {
            op: Operation::VaList | Operation::VaListAddress,
            ..
        }
    )
}

/// Whether `stmt` is `va_start`, `va_arg`, `va_copy` or `va_end`, which hand the
/// frame addresses they take to nothing but each other.
#[must_use]
pub fn is_list_access(stmt: &Stmt) -> bool {
    matches!(
        &stmt.kind,
        StmtKind::Machine {
            instruction: MachineInstruction::VaStart(_)
                | MachineInstruction::VaArg(_)
                | MachineInstruction::VaCopy(_)
                | MachineInstruction::VaEnd(_),
            ..
        }
    )
}

/// The address of the list `stmt` starts, if it starts one.
#[must_use]
pub fn started(stmt: &Stmt) -> Option<&Expr> {
    match &stmt.kind {
        StmtKind::Machine {
            instruction: MachineInstruction::VaStart(_) | MachineInstruction::VaCopy(_),
            inputs,
            ..
        } => inputs.first(),
        _ => None,
    }
}

/// The addresses of the lists that are started and not ended as each block is
/// entered, whatever way leads there; none for a block nothing leads to.
#[must_use]
pub fn open(ir: &FunctionIr, cfg: &Cfg) -> Vec<Option<FxHashSet<Expr>>> {
    let mut lists = analysis(
        |open: &mut FxHashSet<Expr>, _, stmt| step(open, stmt),
        common,
    );
    forward(
        &mut lists,
        &ir.code.blocks,
        cfg,
        [(0, FxHashSet::default())],
    )
}

/// Takes the lists that are `open` before `stmt` past it.
pub fn step(open: &mut FxHashSet<Expr>, stmt: &Stmt) {
    if let Some(list) = started(stmt) {
        open.insert(list.clone());
    } else if let StmtKind::Machine {
        instruction: MachineInstruction::VaEnd(_),
        inputs,
        ..
    } = &stmt.kind
        && let Some(list) = inputs.first()
    {
        open.remove(list);
    }
}

/// The addresses of the lists that are open at every return, where they end.
#[must_use]
pub fn open_at_returns(ir: &FunctionIr) -> FxHashSet<Expr> {
    let mut left: Option<FxHashSet<Expr>> = None;
    for (block, entry) in ir.code.blocks.iter().zip(open(ir, &Cfg::of(ir))) {
        let Some(mut open) = entry else { continue };
        for stmt in &block.stmts {
            if matches!(stmt.kind, StmtKind::Ret { .. }) {
                left.get_or_insert_with(|| open.clone())
                    .retain(|list| open.contains(list));
            }
            step(&mut open, stmt);
        }
    }
    left.unwrap_or_default()
}

/// The plain statements `stmt` stands for, when it is one of the operations on a
/// list or [`MachineInstruction::Kept`]. This and `va_end` stand for none.
#[must_use]
pub fn expansion(stmt: &Stmt, big_endian: bool) -> Option<Vec<Stmt>> {
    let Stmt {
        at,
        kind:
            StmtKind::Machine {
                instruction,
                inputs,
                outputs,
            },
    } = stmt
    else {
        return None;
    };
    match instruction {
        MachineInstruction::VaStart(start) => Some(start.expand(inputs, *at)),
        MachineInstruction::VaArg(arg) => {
            Some(arg.expand(inputs.first()?, *outputs.first()?, big_endian, *at))
        }
        MachineInstruction::VaCopy(layout) => {
            Some(copy(*layout, inputs.first()?, inputs.get(1)?, *at))
        }
        MachineInstruction::VaEnd(_) | MachineInstruction::Kept { .. } => Some(Vec::new()),
        _ => None,
    }
}

/// Reads each list a call takes as the value it is.
fn expand_lists(expr: &mut Expr) {
    if is_list(expr)
        && let Expr::Apply { args, .. } = expr
        && let Some(value) = args.last_mut()
    {
        *expr = std::mem::replace(value, Expr::number(0));
    }
    for child in super::visit::children_mut(expr) {
        expand_lists(child);
    }
}

/// `blocks` with each operation on a list, and each list a call takes, in
/// plain statements.
pub fn expand(blocks: &mut [Block], big_endian: bool) {
    for block in blocks {
        for expr in block.stmts.iter_mut().flat_map(Stmt::operands_mut) {
            expand_lists(expr);
        }
        if !block
            .stmts
            .iter()
            .any(|stmt| expansion(stmt, big_endian).is_some())
        {
            continue;
        }
        block.stmts = std::mem::take(&mut block.stmts)
            .into_iter()
            .flat_map(|stmt| expansion(&stmt, big_endian).unwrap_or_else(|| vec![stmt]))
            .collect();
    }
}
