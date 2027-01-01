use rustc_hash::FxHashSet;
use vlk_arch::arch::RegisterIndex;

use vlk_base::target::Isa;
use vlk_ir::ir::arm32::PrivilegedCall;
use vlk_ir::ir::temporaries::X86_READ;
use vlk_ir::ir::visit::{
    children, children_mut, collect_reads, for_each_write, reads_memory, reads_register, unmasked,
};
use vlk_ir::ir::{
    BinOp, Block, Cond, Expr, FLAG_OPERANDS, MachineInstruction, Operation, Ordering, RegRef,
    ReturnInstruction, Rounding, Stmt, StmtKind,
};

use vlk_program::program::Program;

use super::{carry, constants, flags, rounding};

pub(super) struct Decoded<I> {
    pub(super) pc: u64,
    pub(super) next: u64,
    pub(super) instruction: I,
}

pub(super) trait Machine {
    type Instruction;

    fn branch_target(&self, instruction: &Self::Instruction, pc: u64) -> Option<u64>;
    /// The same but for a call.
    fn jump_target(&self, instruction: &Self::Instruction, pc: u64) -> Option<u64> {
        self.branch_target(instruction, pc)
    }
    /// Appends the instruction's statements and reports whether it ends the block.
    fn step(&mut self, instruction: &Self::Instruction, pc: u64) -> bool;
    fn out(&mut self) -> &mut Emitter;
    /// What a run needs to know of a return instruction; none also where the architecture
    /// has none but those through the link register.
    fn returned(&self, _: &Self::Instruction) -> Option<ReturnInstruction> {
        None
    }
    fn is_breakpoint(&self, _: &Self::Instruction) -> bool {
        false
    }
    fn origin(&self, _: &Self::Instruction, pc: u64) -> u64 {
        pc
    }
    /// The registers the instruction may write, for a statement that
    /// leaves it unsupported without saying which.
    fn written(&mut self, _: &Self::Instruction) -> Option<Vec<RegisterIndex>> {
        None
    }
    /// The registers whose values the instruction may use or keep in part, for a
    /// statement that leaves it unsupported.
    fn used(&mut self, _: &Self::Instruction) -> Option<Vec<RegisterIndex>> {
        None
    }
    fn sets_flags(&self, _: &Self::Instruction) -> bool {
        false
    }
    /// Whether the instruction only reads the flags, so that leaving it
    /// unsupported leaves them as they were.
    fn reads_flags(&self, _: &Self::Instruction) -> bool {
        false
    }
    /// A block begins: what the lifter remembers of the instructions before
    /// it no longer holds.
    fn enter_block(&mut self) {}
    /// Looks at all of the function's instructions before the first is lifted.
    /// `returns` tells whether the function at an address returns.
    fn prepare(
        &mut self,
        _: &[Decoded<Self::Instruction>],
        _extra_targets: &FxHashSet<u64>,
        _returns: &dyn Fn(u64) -> bool,
    ) {
    }
    /// Makes branches of the indirect jumps whose targets, among the instructions
    /// `decoded`, the blocks themselves show, and gives those targets.
    fn resolve_jumps(
        &self,
        _: &Program,
        _: &mut [Block],
        _decoded: &[Decoded<Self::Instruction>],
    ) -> Vec<u64> {
        Vec::new()
    }
    /// Gives the calls of the function at an address the arguments that only its blocks
    /// together show.
    fn place_arguments(&self, _: super::Summaries<'_>, _start: u64, _: &mut [Block]) {}
    /// Looks at all of the function's blocks once they are lifted for analysis.
    fn finish(&self, _: &mut Vec<Block>) {}
    fn rules(&self) -> constants::Rules {
        constants::Rules::default()
    }
    /// Blocks an instruction adds after the one it ends, with how each leaves
    /// the flags: an x86 `rep` string instruction's body, or the body of an
    /// instruction run only under a condition.
    fn take_extra_blocks(&mut self) -> Vec<(Block, carry::Exit)> {
        std::mem::take(&mut self.out().extra)
    }
}

/// A word that does not decode, which may change anything.
pub(super) fn undecodable(pc: u64) -> Stmt {
    Stmt::unsupported(format!("undecodable instruction at 0x{pc:x}"))
}

/// The statement of an Arm hint; none for one that only advises the processor, such as
/// `nop`, `bti` and those not allocated.
pub(super) fn arm_hint(number: u8) -> Option<Stmt> {
    matches!(number, 1..=5 | 16..=20 | 22).then(|| {
        Stmt::machine(
            MachineInstruction::ArmHint { number },
            Vec::new(),
            Vec::new(),
        )
    })
}

/// The load or store, of `value`, of an exclusive pair; `output` receives the
/// value loaded, or zero where the store took place.
pub(super) fn exclusive(
    address: Expr,
    value: Option<Expr>,
    width: u8,
    ordered: bool,
    output: RegisterIndex,
) -> Stmt {
    Stmt::machine(
        MachineInstruction::ArmExclusive {
            load: value.is_none(),
            width,
            pair: false,
            ordered,
        },
        std::iter::once(address).chain(value).collect(),
        vec![RegRef {
            index: output,
            width: 64,
        }],
    )
}

/// The instructions of a function: none where not one of them decodes.
pub(super) fn known<I>(
    decoded: Vec<Decoded<I>>,
    unknown: impl Fn(&I) -> bool,
) -> (Vec<Decoded<I>>, Option<String>) {
    if decoded.iter().all(|decoded| unknown(&decoded.instruction)) {
        return (Vec::new(), None);
    }
    (decoded, None)
}

pub(super) enum Write<'a> {
    /// A register and, where it is known, the value it then holds.
    Register(RegisterIndex, Option<&'a Expr>),
    Memory,
}

#[derive(Default)]
pub(super) struct Emitter {
    pub(super) stmts: Vec<Stmt>,
    pub(super) flags: flags::State,
    /// Whether the instruction being lifted runs only under a condition, so
    /// that a register it writes need not hold the value it computes.
    pub(super) conditional: bool,
    /// The blocks the instruction being lifted adds after its own.
    pub(super) extra: Vec<(Block, carry::Exit)>,
    /// The float control register as the instruction being lifted finds it.
    pub(super) control: rounding::Control,
    /// Whether a statement was built that rounds in a mode not known.
    unrounded: std::cell::Cell<bool>,
}

impl Emitter {
    #[cfg(test)]
    pub(super) fn pending(flags: Option<flags::Flags>) -> Self {
        Self {
            stmts: Vec::new(),
            flags: flags::State {
                pending: flags,
                ..Default::default()
            },
            ..Self::default()
        }
    }

    /// The mode in force. Where it is not known the statement must go, by
    /// [`Self::take_unrounded`].
    pub(super) fn current_rounding(&self) -> Rounding {
        self.control.rounding.unwrap_or_else(|| {
            self.unrounded.set(true);
            Rounding::NearestEven
        })
    }

    /// `op` rounding in the mode in force, if it rounds.
    pub(super) fn rounded(&self, op: Operation) -> Operation {
        if op.rounded(Rounding::TowardZero) == op {
            op
        } else {
            op.rounded(self.current_rounding())
        }
    }

    /// Has the statements from `from` on round in the mode in force. Returns
    /// whether it is known where one rounds.
    pub(super) fn round_from(&mut self, from: usize) -> bool {
        fn round(out: &Emitter, expr: &mut Expr) {
            if let Expr::Apply { op, .. } = expr {
                *op = out.rounded(*op);
            }
            for child in children_mut(expr) {
                round(out, child);
            }
        }
        if self.control.rounding != Some(Rounding::NearestEven) {
            let mut stmts = self.stmts.split_off(from.min(self.stmts.len()));
            for operand in stmts.iter_mut().flat_map(Stmt::operands_mut) {
                round(self, operand);
            }
            self.stmts.append(&mut stmts);
        }
        self.rounds_as_known()
    }

    /// Whether every statement built since this was last asked rounds in a mode that is known.
    pub(super) fn rounds_as_known(&self) -> bool {
        !self.unrounded.take()
    }

    /// Takes back the statements from `from` on if one rounds in a mode not
    /// known, and gives the registers they write.
    pub(super) fn take_unrounded(&mut self, from: usize) -> Option<Vec<RegisterIndex>> {
        if !self.unrounded.take() {
            return None;
        }
        let mut writes = Vec::new();
        for stmt in self.stmts.drain(from..) {
            for_each_write(&stmt, |register| writes.push(register));
        }
        Some(writes)
    }

    /// Ends the block with a branch past the instruction at `pc`, to `next`,
    /// unless `test` holds; `stmts` run when it does, in a block of their own.
    pub(super) fn when(
        &mut self,
        pc: u64,
        next: u64,
        (cond, width, lhs, rhs): (Cond, u8, Expr, Expr),
        mut stmts: Vec<Stmt>,
    ) {
        self.stmts
            .push(Stmt::branch_if(cond.invert(), width, lhs, rhs, next));
        if !matches!(
            stmts.last(),
            Some(
                Stmt {
                    kind: StmtKind::Ret { .. },
                    ..
                } | Stmt {
                    kind: StmtKind::Trap(_),
                    ..
                } | Stmt {
                    kind: StmtKind::Br { .. } | StmtKind::BrIndirect { .. },
                    ..
                }
            )
        ) {
            stmts.push(Stmt::branch(next));
        }
        for stmt in &mut stmts {
            if !matches!(&mut stmt.kind, StmtKind::Assign { dest, .. } if vlk_ir::ir::is_temp(dest.index))
            {
                stmt.at = Some(pc);
            }
        }
        self.extra.push((
            Block {
                start: pc + 1,
                stmts,
            },
            carry::Exit::default(),
        ));
    }

    pub(super) fn set_flags(&mut self, flags: Option<flags::Flags>) {
        self.flags.pending = flags;
        self.flags.written = true;
        // Flags of more instructions than their operands' registers can keep.
        if let Some(flags) = &mut self.flags.pending
            && flags.operands_mut().len() > FLAG_OPERANDS.len()
        {
            *flags = flags.settled(Isa::X86_64);
            for position in 0..flags.operands_mut().len() {
                self.save_operand(position);
            }
        }
    }

    /// Moves an operand of the pending flags into a register none of the others reads:
    /// without one the flags are unknown.
    fn save_operand(&mut self, position: usize) {
        let Some(flags) = &mut self.flags.pending else {
            return;
        };
        let mut operands = flags.operands_mut();
        let read = |slot| {
            operands
                .iter()
                .enumerate()
                .any(|(other, (operand, _))| other != position && reads_register(operand, slot))
        };
        let Some(slot) = std::iter::once(FLAG_OPERANDS[position])
            .chain(FLAG_OPERANDS)
            .find(|slot| !read(*slot))
        else {
            self.flags.pending = None;
            return;
        };
        let (operand, width) = &mut operands[position];
        let value = std::mem::replace(*operand, Expr::reg(slot, *width));
        self.stmts.push(Stmt::assign(
            RegRef {
                index: slot,
                width: 64,
            },
            value,
        ));
    }

    /// Says in `note` that the instruction whose statements begin at `from` is not
    /// lifted, and takes back what its handler had done before it gave up.
    pub(super) fn give_up(&mut self, from: usize, note: String) {
        if self.stmts.len() > from || self.flags.written {
            self.stmts.truncate(from);
            // The flags may name registers those statements kept them in.
            self.set_flags(None);
        }
        self.stmts.push(Stmt::unsupported(note));
    }

    /// Adds a statement that may write memory and registers without saying what they
    /// receive, keeping what the pending flags still read of them.
    pub(super) fn push_writing(&mut self, stmt: Stmt) {
        self.preserve(Write::Memory);
        for_each_write(&stmt, |register| {
            self.preserve(Write::Register(register, None));
        });
        self.stmts.push(stmt);
    }

    /// Adds a call into software of a higher privilege. The call is certain; which registers
    /// it uses is for that software to say.
    pub(super) fn privileged_call(&mut self, isa: Isa, call: PrivilegedCall, number: u32, pc: u64) {
        self.push_writing(Stmt::machine(
            MachineInstruction::ArmPrivilegedCall { call, number },
            Vec::new(),
            Vec::new(),
        ));
        let text = format!(
            "registers that {} {number:#x} takes and gives back at {pc:#x}",
            call.mnemonic()
        );
        self.stmts.push(Stmt::privileged(text, isa));
    }

    pub(super) fn store(&mut self, addr: Expr, value: Expr, width: u8) {
        self.preserve(Write::Memory);
        self.stmts.push(Stmt::store(addr, value, width));
    }

    /// The condition flags the code decides, at bits 31 to 28 as a status register of ARM has
    /// them, after a mask of their places.
    pub(super) fn status_flags(&self, isa: Isa) -> (u64, Expr) {
        let places = [
            (Cond::Mi, 31),
            (Cond::Eq, 30),
            (Cond::Cs, 29),
            (Cond::Vs, 28),
        ];
        places
            .into_iter()
            .fold((0, Expr::number(0)), |(decided, flags), (cond, at)| {
                let test = self.test(cond, isa);
                match test.select(Expr::number(1), Expr::number(0)) {
                    Some(flag) => {
                        let flag = Expr::bin(BinOp::Shl, flag, Expr::number(at));
                        (decided | 1 << at, Expr::bin(BinOp::Or, flags, flag))
                    }
                    None => (decided, flags),
                }
            })
    }

    /// `cond` under the pending flags; flags set in another block are
    /// unknown.
    pub(super) fn test(&self, cond: vlk_ir::ir::Cond, isa: Isa) -> flags::Test {
        self.ask(flags::flags_read(cond), |flags| flags.test(cond, isa))
    }

    /// What `test`, which reads the flags `read`, finds in the pending flags. An unknown answer makes the
    /// block one that the blocks before it may pass their flags to.
    pub(super) fn ask(
        &self,
        read: u16,
        test: impl FnOnce(&flags::Flags) -> flags::Test,
    ) -> flags::Test {
        let answer = self
            .flags
            .pending
            .as_ref()
            .map_or(flags::Test::Unknown, test);
        if matches!(answer, flags::Test::Unknown) {
            self.want(read);
        }
        answer
    }

    /// Has the blocks before this one pass the flags `read`.
    pub(super) fn want(&self, read: u16) {
        self.flags.wanted.set(self.flags.wanted.get() | read);
    }

    /// Writes a register, keeping what the pending flags still read of it.
    pub(super) fn assign(&mut self, index: RegisterIndex, value: Expr) {
        self.preserve(Write::Register(index, Some(&value)));
        self.stmts
            .push(Stmt::assign(RegRef { index, width: 64 }, value));
    }

    pub(super) fn hold(&mut self, value: Expr) -> Expr {
        self.preserve(Write::Register(vlk_ir::ir::EXCHANGE, None));
        self.stmts.push(Stmt::assign(
            RegRef {
                index: vlk_ir::ir::EXCHANGE,
                width: 64,
            },
            value,
        ));
        Expr::reg(vlk_ir::ir::EXCHANGE, 64)
    }

    /// Has the statements from `from` on, those of one instruction, load each place they
    /// load more than once a single time, together with the pending flags where the
    /// instruction uses `flags`.
    pub(super) fn read_once(&mut self, from: usize, flags: bool) {
        let mut count: usize = self.stmts[from..]
            .iter()
            .flat_map(Stmt::operands)
            .map(loads)
            .sum();
        if let Some(pending) = self.flags.pending.as_mut().filter(|_| flags && count == 1) {
            let operands = pending.operands_mut().into_iter();
            count += operands.map(|(operand, _)| loads(operand)).sum::<usize>();
        }
        if count < 2 {
            return;
        }
        let mut found = Vec::new();
        for operand in self.stmts[from..].iter().flat_map(Stmt::operands) {
            outermost_loads(operand, &mut found);
        }
        for load in found {
            // Up to where the place, or what it holds, may change.
            let changes = |stmt: &Stmt| {
                let mut changes = matches!(
                    stmt.kind,
                    StmtKind::Store { .. } | StmtKind::Call(_) | StmtKind::Machine { .. }
                );
                for_each_write(stmt, |register| changes |= reads_register(&load, register));
                changes
            };
            let mut read = |register: RegisterIndex| {
                let mut operands = self.stmts[from..].iter().flat_map(Stmt::operands);
                operands.any(|operand| reads_register(operand, register))
                    || self.flags.pending.as_mut().is_some_and(|flags| {
                        let mut operands = flags.operands_mut().into_iter();
                        operands.any(|(operand, _)| reads_register(operand, register))
                    })
            };
            let Some(held) = X86_READ.clone().find(|held| !read(*held)) else {
                return;
            };
            let new = &self.stmts[from..];
            let changed = new.iter().position(changes);
            let end = from + changed.map_or(new.len(), |last| last + 1);
            let mut uses: Vec<&mut Expr> = self.stmts[from..end]
                .iter_mut()
                .flat_map(Stmt::operands_mut)
                .collect();
            let stated = uses
                .iter()
                .map(|expr| occurrences(expr, &load))
                .sum::<usize>();
            let pending = self.flags.pending.as_mut();
            if let Some(pending) = pending.filter(|_| flags && changed.is_none()) {
                uses.extend(
                    pending
                        .operands_mut()
                        .into_iter()
                        .map(|(operand, _)| operand),
                );
            }
            let all = uses
                .iter()
                .map(|expr| occurrences(expr, &load))
                .sum::<usize>();
            if stated == 0 || all < 2 {
                continue;
            }
            for expr in uses {
                replace(expr, &load, &Expr::reg(held, 64));
            }
            let dest = RegRef {
                index: held,
                width: 64,
            };
            self.stmts.insert(from, Stmt::assign(dest, load));
        }
    }

    pub(super) fn fence(&mut self, ordering: Ordering) {
        self.preserve(Write::Memory);
        self.stmts.push(Stmt::machine(
            MachineInstruction::Fence(ordering),
            Vec::new(),
            Vec::new(),
        ));
    }

    /// Before a write, keeps the pending compare testing the values its flags were set from:
    /// an operand overwritten is recovered from the result or moved into a register of its own.
    pub(super) fn preserve(&mut self, write: Write<'_>) {
        let clobbered = |expr: &Expr| match write {
            Write::Register(index, _) => reads_register(expr, index),
            Write::Memory => reads_memory(expr),
        };
        let mut passed = 0;
        while let Some(flags) = &mut self.flags.pending {
            let operands = flags.operands_mut().into_iter().enumerate();
            let mut left = operands.take(FLAG_OPERANDS.len()).skip(passed);
            let Some((position, (operand, width))) =
                left.find(|(_, (operand, _))| clobbered(operand))
            else {
                return;
            };
            passed = position + 1;
            if let Write::Register(index, Some(value)) = write
                && !self.conditional
            {
                if *operand == *value || *operand == *unmasked(value, width.into()) {
                    *operand = Expr::reg(index, width);
                    continue;
                }
                if let Some(recovered) = recover_operand(operand, value, index, width) {
                    *operand = recovered;
                    continue;
                }
            }
            self.save_operand(position);
        }
    }
}

fn loads(expr: &Expr) -> usize {
    let within: usize = children(expr).into_iter().map(loads).sum();
    within + usize::from(matches!(expr, Expr::Load { .. }))
}

/// The loads of `expr` that lie in no other's address, each once.
fn outermost_loads(expr: &Expr, found: &mut Vec<Expr>) {
    if matches!(expr, Expr::Load { .. }) {
        if !found.contains(expr) {
            found.push(expr.clone());
        }
        return;
    }
    for child in children(expr) {
        outermost_loads(child, found);
    }
}

fn occurrences(expr: &Expr, load: &Expr) -> usize {
    if expr == load {
        return 1;
    }
    let children = children(expr).into_iter();
    children.map(|child| occurrences(child, load)).sum()
}

fn replace(expr: &mut Expr, load: &Expr, value: &Expr) {
    if expr == load {
        *expr = value.clone();
        return;
    }
    for child in children_mut(expr) {
        replace(child, load, value);
    }
}

/// The low `width` bits of `a` from the register that receives `a - b`, `a + b` or
/// `0 - a`, masked or not, when `b` does not read that register.
pub(super) fn recover_operand(
    operand: &Expr,
    value: &Expr,
    index: RegisterIndex,
    width: u8,
) -> Option<Expr> {
    let Expr::Bin { op, lhs, rhs, .. } = unmasked(value, width.into()) else {
        return None;
    };
    if *op == vlk_ir::ir::BinOp::Sub
        && matches!(lhs.as_ref(), Expr::Const(0, _))
        && **rhs == *operand
    {
        return Some(Expr::bin(
            vlk_ir::ir::BinOp::Sub,
            Expr::number(0),
            Expr::reg(index, width),
        ));
    }
    let inverse = match op {
        vlk_ir::ir::BinOp::Sub => vlk_ir::ir::BinOp::Add,
        vlk_ir::ir::BinOp::Add => vlk_ir::ir::BinOp::Sub,
        _ => return None,
    };
    let mut reads = FxHashSet::default();
    collect_reads(rhs, &mut reads);
    (**lhs == *operand && !reads.contains(&index))
        .then(|| Expr::bin(inverse, Expr::reg(index, width), rhs.as_ref().clone()))
}
