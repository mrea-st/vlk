//! Variable argument lists: how each ABI lays one out, and `va_start` and
//! `va_arg` on one, whose meaning is the plain statements they expand to.

use super::{BinOp, Block, Cond, Expr, MachineInstruction, RegRef, Stmt};

/// How an ABI lays out a variable argument list.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub enum Layout {
    /// The x86-64 System V list: the integer and the floating-point
    /// register counts, 4 bytes each, as byte offsets into the register save
    /// area, then the overflow area and the register save area.
    SysV,
    /// The AAPCS64 list: the next stack argument, the tops of the integer
    /// and the floating-point register save areas, then each area's offset
    /// below its top, negative while registers remain.
    Aapcs64,
    /// The 32-bit `PowerPC` list: the counts of the general and the
    /// floating-point registers taken, a byte each, then the overflow area
    /// and the register save area, which holds r3 to r10 and then f1 to f8.
    PowerPc,
    /// A pointer, `word` bytes wide, to the next argument.
    Pointer { word: u8 },
}

/// The places and numbers of a layout, by class where two are given:
/// integers first, then floating-point values.
pub struct Descriptor {
    /// The register count of each class, from the list's address.
    pub offsets: [Option<i64>; 2],
    /// The pointer to the next argument past the registers.
    pub stack: i64,
    /// The pointer each class's register count counts from.
    pub tops: [i64; 2],
    /// The count at which each class's registers are spent.
    pub limits: [i64; 2],
    pub fields: &'static [(i64, u8)],
    pub size: i64,
    /// The width of each register count and of each pointer field.
    pub counter: u8,
    pub pointer: u8,
    /// A store that sets both counts at once.
    pub counters: Option<(i64, u8)>,
    /// How far a count moves for each register an argument takes, and the
    /// address of the save of the register at count `c`: top + bias + c * scale.
    pub steps: [i64; 2],
    pub slots: [(i64, i64); 2],
    /// The bytes an argument takes past the registers, and the alignment
    /// the list first rounds its address up to, where that is more than the
    /// pointer's.
    pub stack_slots: [(i64, Option<i64>); 2],
}

impl Layout {
    #[must_use]
    pub fn descriptor(self) -> Descriptor {
        match self {
            Self::SysV => Descriptor {
                offsets: [Some(0), Some(4)],
                stack: 8,
                tops: [16, 16],
                limits: [48, 176],
                fields: &[(0, 4), (4, 4), (8, 8), (16, 8)],
                size: 24,
                counter: 4,
                pointer: 8,
                counters: Some((0, 8)),
                steps: [8, 16],
                slots: [(0, 1), (0, 1)],
                stack_slots: [(8, None), (8, None)],
            },
            Self::Aapcs64 => Descriptor {
                offsets: [Some(24), Some(28)],
                stack: 0,
                tops: [8, 16],
                limits: [0, 0],
                fields: &[(0, 8), (8, 8), (16, 8), (24, 4), (28, 4)],
                size: 32,
                counter: 4,
                pointer: 8,
                counters: Some((24, 8)),
                steps: [8, 16],
                slots: [(0, 1), (0, 1)],
                stack_slots: [(8, None), (8, None)],
            },
            Self::PowerPc => Descriptor {
                offsets: [Some(0), Some(1)],
                stack: 4,
                tops: [8, 8],
                limits: [8, 8],
                fields: &[(0, 1), (1, 1), (4, 4), (8, 4)],
                size: 12,
                counter: 1,
                pointer: 4,
                counters: Some((0, 2)),
                steps: [1, 1],
                slots: [(0, 4), (32, 8)],
                stack_slots: [(4, None), (8, Some(8))],
            },
            Self::Pointer { word } => Descriptor {
                offsets: [None, None],
                stack: 0,
                tops: [i64::from(word), 2 * i64::from(word)],
                limits: [0, 0],
                fields: if word == 8 { &[(0, 8)] } else { &[(0, 4)] },
                size: i64::from(word),
                counter: 4,
                pointer: word,
                counters: None,
                steps: [i64::from(word), 2 * i64::from(word)],
                slots: [(0, 1), (0, 1)],
                stack_slots: if word == 8 {
                    [(8, None), (8, None)]
                } else {
                    [(4, None), (8, Some(8))]
                },
            },
        }
    }

    /// The save areas the list points to, as the inputs of `va_start`
    /// give them.
    fn areas(self) -> usize {
        match self {
            Self::SysV | Self::PowerPc => 1,
            Self::Aapcs64 => 2,
            Self::Pointer { .. } => 0,
        }
    }

    /// The words each floating-point register takes in its save area.
    fn float_halves(self) -> usize {
        match self {
            Self::SysV | Self::Aapcs64 => 2,
            Self::PowerPc | Self::Pointer { .. } => 1,
        }
    }

    /// The bits of an address the list holds.
    fn address_mask(self) -> u64 {
        super::semantics::mask(u32::from(self.descriptor().pointer) * 8)
    }
}

/// `va_start`: saves the argument registers to the save area and sets up
/// the list. The inputs are the list's address; where the first argument
/// past the registers lies; the save areas the list points to (the area
/// itself for System V and `PowerPC`, the tops of the integer and the
/// floating-point areas for AAPCS64, none for a pointer); the integer
/// argument registers saved, from the one at position `first` on; the
/// first `floats` floating-point argument registers, low half then high
/// half where the area keeps 16 bytes of each; and, when `guarded`, the
/// register whose low byte, when zero, leaves the floating-point saves out.
/// One that starts the list `again`, after a `va_end`, saves no register: the
/// areas still hold them.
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
    Expr::bin(BinOp::Add, expr.clone(), Expr::Const(by as u64))
}

fn load(addr: Expr, width: u8) -> Expr {
    Expr::Load {
        addr: Box::new(addr),
        width,
        signed: false,
    }
}

fn select(cond: Cond, lhs: Expr, rhs: Expr, then: Expr, els: Expr) -> Expr {
    Expr::Select {
        cond,
        lhs: Box::new(lhs),
        rhs: Box::new(rhs),
        then: Box::new(then),
        els: Box::new(els),
    }
}

fn masked(value: Expr, mask: u64) -> Expr {
    if mask == u64::MAX {
        value
    } else {
        Expr::bin(BinOp::And, value, Expr::Const(mask))
    }
}

impl Start {
    fn expand(self, inputs: &[Expr], at: Option<u64>) -> Vec<Stmt> {
        let store = |addr: Expr, value: Expr, width: u8| Stmt::Store {
            at,
            addr,
            value,
            width,
        };
        let layout = self.layout;
        let descriptor = layout.descriptor();
        let (list, overflow) = (&inputs[0], &inputs[1]);
        let areas = &inputs[2..2 + layout.areas()];
        let floats = usize::from(self.floats) * layout.float_halves();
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
                Layout::Pointer { word } => {
                    (offset(overflow, i64::from(word) * (position - named)), word)
                }
            };
            stmts.push(store(addr, value.clone(), width));
        }
        for (part, value) in float_values.iter().enumerate() {
            let part = part as i64;
            let addr = match layout {
                Layout::SysV => offset(&areas[0], 48 + 8 * part),
                Layout::Aapcs64 => offset(&areas[1], -16 * (8 - part / 2) + 8 * (part % 2)),
                Layout::PowerPc => offset(&areas[0], 32 + 8 * part),
                Layout::Pointer { .. } => continue,
            };
            let value = match guard {
                Some(guard) => select(
                    Cond::Eq,
                    Expr::bin(BinOp::And, guard.clone(), Expr::Const(0xff)),
                    Expr::Const(0),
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
            Layout::Aapcs64 => [-8 * (8 - named), -16 * (8 - named_floats)],
            Layout::PowerPc => [named, named_floats],
            Layout::Pointer { .. } => [0, 0],
        };
        for (field, count) in descriptor.offsets.iter().zip(counts) {
            if let Some(field) = field {
                stmts.push(store(
                    offset(list, *field),
                    Expr::Const(count as u64),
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
        let store = |addr: Expr, value: Expr, width: u8| Stmt::Store {
            at,
            addr,
            value,
            width,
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
                Expr::bin(BinOp::And, count, Expr::Const(1)),
            ),
            Expr::Const(0xff),
        );
        let limit = descriptor.limits[0];
        let in_registers = |then: Expr, els: Expr| {
            select(
                Cond::Cc,
                aligned.clone(),
                Expr::Const(limit as u64 - 1),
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
                    Expr::Const(descriptor.slots[0].1 as u64),
                ),
            ),
            mask,
        );
        let next = masked(
            Expr::bin(BinOp::And, offset(&stack, 7), Expr::Const(!7)),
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
            Stmt::Assign {
                at,
                dest,
                value: in_registers(saved, next),
            },
            Stmt::Assign {
                at,
                dest,
                value: Expr::bin(
                    BinOp::Or,
                    Expr::bin(BinOp::Shl, word(address.clone()), Expr::Const(32)),
                    word(masked(offset(&address, 4), mask)),
                ),
            },
            store(stack_at, in_registers(stack, past), descriptor.pointer),
            store(
                count_at,
                in_registers(offset(&aligned, 2), Expr::Const(limit as u64)),
                descriptor.counter,
            ),
        ]
    }

    fn expand(self, list: &Expr, dest: RegRef, big_endian: bool, at: Option<u64>) -> Vec<Stmt> {
        if self.is_register_pair() {
            return self.expand_pair(list, dest, at);
        }
        let store = |addr: Expr, value: Expr, width: u8| Stmt::Store {
            at,
            addr,
            value,
            width,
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
                    Expr::Const(!(alignment as u64 - 1)),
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
        let assign = |addr: Expr| Stmt::Assign {
            at,
            dest,
            value: Expr::Load {
                addr: Box::new(addr),
                width: self.width,
                signed: self.signed,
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
                    select(
                        Cond::Lt,
                        count.clone(),
                        Expr::Const(0),
                        select(Cond::Le, taken.clone(), Expr::Const(0), then, els.clone()),
                        els,
                    )
                };
                vec![
                    assign(in_registers(saved, argument)),
                    store(stack_at, in_registers(stack, past), descriptor.pointer),
                    store(
                        count_at,
                        select(Cond::Lt, count.clone(), Expr::Const(0), taken, count),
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
                            Expr::bin(BinOp::Mul, count.clone(), Expr::Const(scale as u64)),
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
                        Expr::Const(descriptor.limits[class] as u64),
                    ),
                };
                let in_registers = |then: Expr, els: Expr| {
                    select(cond, count.clone(), Expr::Const(limit as u64), then, els)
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

/// Whether `expr` is a list a call takes.
#[must_use]
pub fn is_list(expr: &Expr) -> bool {
    matches!(
        expr,
        Expr::Apply {
            op: super::Operation::VaList,
            ..
        }
    )
}

/// Whether `stmt` is `va_start` or `va_arg`, which hand the frame addresses
/// they take to nothing but each other.
#[must_use]
pub fn is_list_access(stmt: &Stmt) -> bool {
    matches!(
        stmt,
        Stmt::Machine {
            instruction: MachineInstruction::VaStart(_) | MachineInstruction::VaArg(_),
            ..
        }
    )
}

/// The plain statements `stmt` stands for, when it is `va_start` or
/// `va_arg`.
#[must_use]
pub fn expansion(stmt: &Stmt, big_endian: bool) -> Option<Vec<Stmt>> {
    let Stmt::Machine {
        at,
        instruction,
        inputs,
        outputs,
    } = stmt
    else {
        return None;
    };
    match instruction {
        MachineInstruction::VaStart(start) => Some(start.expand(inputs, *at)),
        MachineInstruction::VaArg(arg) => {
            Some(arg.expand(inputs.first()?, *outputs.first()?, big_endian, *at))
        }
        _ => None,
    }
}

/// Reads each list a call takes as the value it is.
fn expand_lists(expr: &mut Expr) {
    if is_list(expr)
        && let Expr::Apply { args, .. } = expr
        && let Some(value) = args.pop()
    {
        *expr = value;
    }
    for child in super::visit::children_mut(expr) {
        expand_lists(child);
    }
}

/// `blocks` with each `va_start` and `va_arg`, and each list a call takes,
/// in plain statements.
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
