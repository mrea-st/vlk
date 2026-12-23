use rustc_hash::FxHashMap;
use vlk_ir::ir::{BinOp, Block, Expr, Stmt, StmtKind};

/// The length of `call next`, by which the address it pushes is known.
const CALL: u64 = 5;

/// What is known of the frame of 32-bit x86 code that learns its own address from
/// `call next; pop r`, as position-independent code does to reach its data.
#[derive(Clone, Default, PartialEq)]
struct Known {
    /// How far each register is from the stack pointer at entry.
    frame: FxHashMap<u16, i32>,
    /// The registers that hold an address counted from the code's own.
    registers: FxHashMap<u16, u64>,
    /// The words of the frame that hold one.
    slots: FxHashMap<i32, u64>,
}

fn moved(op: BinOp, by: u64) -> Option<i32> {
    match op {
        BinOp::Add => Some(by as i32),
        BinOp::Sub => Some((by as i32).wrapping_neg()),
        BinOp::And if by == 0xffff_ffff => Some(0),
        _ => None,
    }
}

impl Known {
    fn in_frame(&self, expr: &Expr) -> Option<i32> {
        match expr {
            Expr::Reg { index, .. } => self.frame.get(index).copied(),
            Expr::Bin { op, lhs, rhs } if let Expr::Const(by) = rhs.as_ref() => {
                Some(self.in_frame(lhs)?.wrapping_add(moved(*op, *by)?))
            }
            _ => None,
        }
    }

    fn own_address(&self, expr: &Expr) -> Option<u64> {
        match expr {
            Expr::Reg { index, .. } => self.registers.get(index).copied(),
            Expr::Load { addr, width: 4, .. } => self.slots.get(&self.in_frame(addr)?).copied(),
            Expr::Bin { op, lhs, rhs } if let Expr::Const(by) = rhs.as_ref() => {
                let sum = (self.own_address(lhs)? as i32).wrapping_add(moved(*op, *by)?);
                Some(u64::from(sum as u32))
            }
            _ => None,
        }
    }

    fn forget(&mut self, register: u16) {
        self.frame.remove(&register);
        self.registers.remove(&register);
    }

    fn step(&mut self, stmt: &Stmt) {
        match stmt {
            Stmt {
                kind: StmtKind::Assign { dest, value, .. },
                ..
            } => {
                let (frame, own) = (self.in_frame(value), self.own_address(value));
                self.forget(dest.index);
                if dest.width == 64 {
                    self.frame.extend(frame.map(|at| (dest.index, at)));
                    self.registers.extend(own.map(|own| (dest.index, own)));
                }
            }
            Stmt {
                at,
                kind: StmtKind::Store { addr, value, width },
            } => {
                let Some(place) = self.in_frame(addr) else {
                    return;
                };
                let own = match value {
                    Expr::Const(next) if at.is_some_and(|at| at + CALL == *next) => Some(*next),
                    value => self.own_address(value),
                };
                self.slots.retain(|slot, _| {
                    let apart = i64::from(*slot) - i64::from(place);
                    apart >= i64::from(*width) || apart <= -4
                });
                if let Some(own) = own.filter(|_| *width == 4) {
                    self.slots.insert(place, own);
                }
            }
            other => {
                for register in vlk_ir::ir::visit::statement_writes(other) {
                    self.forget(register);
                }
            }
        }
    }

    fn after(mut self, block: &Block) -> Self {
        for stmt in &block.stmts {
            self.step(stmt);
        }
        self
    }

    fn meet(&self, other: &Self) -> Self {
        fn common<K: Copy + Eq + std::hash::Hash, V: Copy + PartialEq>(
            one: &FxHashMap<K, V>,
            other: &FxHashMap<K, V>,
        ) -> FxHashMap<K, V> {
            one.iter()
                .filter(|(key, value)| other.get(key) == Some(value))
                .map(|(key, value)| (*key, *value))
                .collect()
        }
        Self {
            frame: common(&self.frame, &other.frame),
            registers: common(&self.registers, &other.registers),
            slots: common(&self.slots, &other.slots),
        }
    }
}

fn read(expr: &mut Expr, known: &Known) {
    if matches!(expr, Expr::Load { .. })
        && let Some(own) = known.own_address(expr)
    {
        *expr = Expr::Const(own);
        return;
    }
    for child in vlk_ir::ir::visit::children_mut(expr) {
        read(child, known);
    }
}

/// `blocks` with the address the code learned of itself in place of each load of it from
/// the frame, when there is one.
pub(super) fn resolved(blocks: &[Block], known: &[super::Recovered]) -> Option<Vec<Block>> {
    let learned = |stmt: &Stmt| {
        matches!(stmt, Stmt { at: Some(at), kind: StmtKind::Store { value: Expr::Const(next), width: 4, .. } }
            if at + CALL == *next)
    };
    if !blocks.iter().flat_map(|block| &block.stmts).any(learned) {
        return None;
    }
    let entry = Known {
        frame: FxHashMap::from_iter([(
            vlk_arch::arch::stack_pointer(vlk_base::target::Isa::I386),
            0,
        )]),
        ..Known::default()
    };
    let before = super::flow(
        blocks,
        known,
        entry,
        |block, known| known.after(block),
        Known::meet,
    );
    let mut blocks = blocks.to_vec();
    for (block, known) in blocks.iter_mut().zip(before) {
        let Some(mut known) = known else {
            continue;
        };
        for stmt in &mut block.stmts {
            let was = stmt.clone();
            if let StmtKind::Assign { value, .. } | StmtKind::BrIndirect { target: value, .. } =
                &mut stmt.kind
            {
                read(value, &known);
            }
            known.step(&was);
        }
    }
    Some(blocks)
}
