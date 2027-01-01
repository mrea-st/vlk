//! The instructions that reach the state of the processor, its coprocessors and the memory
//! shared with other threads.

use rustc_hash::{FxHashMap, FxHashSet};
use std::collections::BTreeSet;

use super::execute::Place;
use super::instruction::{Coprocessor, Op};
use super::{BinOp, Block, Expr, Lifter, Stmt, StmtKind, low, media};
use crate::conventions::words;
use crate::lift::flags::Flags;
use vlk_arch::arch::RegisterIndex;
use vlk_ir::ir::arm32::{self, BANKED, PrivilegedCall, Special};
use vlk_ir::ir::cfg::{self, Cfg};
use vlk_ir::ir::temporaries::ARM32_HELD as OUTPUT;
use vlk_ir::ir::visit::{children_mut, collect_reads, for_each_write};
use vlk_ir::ir::{AtomicOp, MachineInstruction, Operation, Ordering, RegRef};

const WORD: u64 = 0xffff_ffff;
const LINK: RegisterIndex = 14;

impl Lifter<'_> {
    /// Adds a machine statement and gives its outputs, of which `bits` each count.
    fn machine<const N: usize>(
        &mut self,
        instruction: MachineInstruction,
        inputs: Vec<Expr>,
        bits: u8,
    ) -> [Expr; N] {
        let outputs: [RegRef; N] =
            std::array::from_fn(|at| RegRef::new(OUTPUT + at as RegisterIndex, 64));
        self.out
            .push_writing(Stmt::machine(instruction, inputs, outputs.to_vec()));
        outputs.map(|output| Expr::reg(output.index, bits))
    }

    /// Lifts one of these instructions; None where its effect is not modelled.
    pub(super) fn system(&mut self, op: Op, place: Place) -> Option<()> {
        match op {
            Op::ReadSpecial { d, source } => {
                let value = self.read_special(source);
                self.assign(d, value);
            }
            Op::WriteSpecial { to, source } => {
                let value = match source {
                    media::Status::Register(n) => self.read(n, place),
                    media::Status::Immediate(value) => Expr::number(value.into()),
                };
                self.write_special(to, &low(value));
            }
            Op::ChangeState(change) => {
                let [] = self.machine(MachineInstruction::ArmStateChange(change), Vec::new(), 32);
            }
            // The next exclusive store follows an exclusive load of its own.
            Op::ClearExclusive => {}
            Op::Synchronize { .. } => self.synchronize(op, place),
            Op::Swap { byte, d, m, n } => {
                let instruction = MachineInstruction::Atomic {
                    op: AtomicOp::Exchange,
                    width: if byte { 1 } else { 4 },
                    ordering: Ordering::Relaxed,
                };
                let inputs = vec![low(self.read(n, place)), self.read(m, place)];
                let [old] = self.machine(instruction, inputs, if byte { 8 } else { 32 });
                self.assign(d, old);
            }
            Op::Checksum {
                d,
                n,
                m,
                width,
                castagnoli,
            } => {
                let op = Operation::Crc32 {
                    castagnoli,
                    bits: width * 8,
                };
                let value = Expr::apply(op, vec![self.read(n, place), self.read(m, place)]);
                self.assign(d, value);
            }
            Op::SupervisorCall(number) => {
                self.out.privileged_call(
                    vlk_base::target::Isa::Arm32,
                    PrivilegedCall::Supervisor,
                    number,
                    place.pc,
                );
            }
            Op::HypervisorCall(number) => {
                self.out.privileged_call(
                    vlk_base::target::Isa::Arm32,
                    PrivilegedCall::Hypervisor,
                    number.into(),
                    place.pc,
                );
            }
            Op::MonitorCall(number) => {
                self.out.privileged_call(
                    vlk_base::target::Isa::Arm32,
                    PrivilegedCall::Monitor,
                    number.into(),
                    place.pc,
                );
            }
            // Those of the coprocessors 10 and 11 are floating-point instructions.
            Op::Coprocessor {
                number,
                second,
                operation,
            } if !matches!(number, 10 | 11) => {
                self.coprocessor(number, second, operation, place)?
            }
            _ => return None,
        }
        Some(())
    }

    /// The value MRS gives. Of the application's status the bits the code decides are those
    /// of the IR.
    pub(super) fn read_special(&mut self, register: Special) -> Expr {
        let instruction = MachineInstruction::ArmSpecial {
            register,
            write: false,
        };
        let [read] = self.machine(instruction, Vec::new(), 32);
        if !register.holds_flags() {
            return read;
        }
        let (decided, flags) = self.out.status_flags(self.image.isa);
        let known = media::HELD
            .iter()
            .fold(decided, |known, held| known | held.bits);
        let others = Expr::bin(BinOp::And, read, Expr::number(!known & WORD));
        media::HELD
            .iter()
            .map(|held| (held.value)())
            .chain([flags])
            .fold(others, |status, flags| Expr::bin(BinOp::Or, status, flags))
    }

    /// Writes `register`, and the slots of the flags it holds. A write of nothing but flags
    /// is one of the slots alone.
    pub(super) fn write_special(&mut self, register: Special, value: &Expr) {
        let (written, flags, ge) = match register {
            Special::Status { saved, fields } => {
                let written = (0..4)
                    .filter(|byte| fields >> byte & 1 != 0)
                    .fold(0, |mask, byte| mask | 0xff << (8 * byte));
                let only_flags = !saved && fields & 3 == 0;
                (
                    if only_flags { 0 } else { written },
                    !saved && fields & 8 != 0,
                    !saved && fields & 4 != 0,
                )
            }
            Special::System {
                number: 0..=3,
                mask,
            } => (0, mask & 2 != 0, mask & 1 != 0),
            _ => (WORD, false, false),
        };
        if written != 0 {
            let instruction = MachineInstruction::ArmSpecial {
                register,
                write: true,
            };
            let input = Expr::bin(BinOp::And, value.clone(), Expr::number(written));
            let [] = self.machine(instruction, vec![input], 32);
        }
        if ge {
            media::set_ge_of_status(self, value);
        }
        if flags {
            media::set_flags_of_status(self, value);
        }
    }

    /// The words of a doubleword in memory order from its value, or back.
    fn ordered<T>(&self, [first, second]: [T; 2]) -> [T; 2] {
        if self.image.arm_be8 {
            [second, first]
        } else {
            [first, second]
        }
    }

    fn synchronize(&mut self, op: Op, place: Place) {
        let Op::Synchronize {
            load,
            exclusive,
            ordered,
            width,
            status,
            t,
            t2,
            n,
            offset,
        } = op
        else {
            return;
        };
        let instruction = if exclusive {
            MachineInstruction::ArmExclusive {
                load,
                width,
                pair: false,
                ordered,
            }
        } else {
            MachineInstruction::Atomic {
                op: if load {
                    AtomicOp::Load
                } else {
                    AtomicOp::Store
                },
                width,
                ordering: Ordering::SeqCst,
            }
        };
        let mut inputs = vec![self.located(n, offset.into(), place.pc, place.thumb)];
        if load {
            let [value] = self.machine(instruction, inputs, width * 8);
            let Some(t2) = t2 else {
                self.assign(t, value);
                return;
            };
            let [low, high] = self.ordered([t, t2]);
            self.assign_pair(low, high, value);
            return;
        }
        let value = self.read(t, place);
        inputs.push(match t2 {
            Some(t2) => {
                let [low, high] = self.ordered([value, self.read(t2, place)]);
                words::join(low, high)
            }
            None => value,
        });
        if let Some(status) = status {
            let [failed] = self.machine(instruction, inputs, 32);
            self.assign(status, failed);
        } else {
            let [] = self.machine(instruction, inputs, 32);
        }
    }

    fn coprocessor(
        &mut self,
        number: u8,
        second: bool,
        operation: Coprocessor,
        place: Place,
    ) -> Option<()> {
        let instruction = |operation| MachineInstruction::ArmCoprocessor {
            number,
            second,
            operation,
        };
        match operation {
            Coprocessor::Operation {
                opc1,
                d,
                n,
                m,
                opc2,
            } => {
                let operation = arm32::Coprocessor::Operation {
                    opc1,
                    d,
                    n,
                    m,
                    opc2,
                };
                let [] = self.machine(instruction(operation), Vec::new(), 32);
            }
            Coprocessor::Transfer {
                load,
                opc1,
                t,
                n,
                m,
                opc2,
            } => {
                let flags = load && t == 15;
                let transfer = instruction(arm32::Coprocessor::Transfer {
                    load,
                    flags,
                    opc1,
                    n,
                    m,
                    opc2,
                });
                if !load {
                    let [] = self.machine(transfer, vec![low(self.read(t, place))], 32);
                    return Some(());
                }
                let [value] = self.machine(transfer, Vec::new(), 32);
                if flags {
                    self.set_flags(Flags::of_status(&value));
                } else {
                    self.assign(t, value);
                }
            }
            Coprocessor::TransferPair {
                load,
                opc1,
                t,
                t2,
                m,
            } => {
                let transfer = instruction(arm32::Coprocessor::TransferPair { load, opc1, m });
                if load {
                    let [first, other] = self.machine(transfer, Vec::new(), 32);
                    self.assign(t, first);
                    self.assign(t2, other);
                } else {
                    let inputs = [t, t2].map(|register| low(self.read(register, place)));
                    let [] = self.machine(transfer, inputs.to_vec(), 32);
                }
            }
            Coprocessor::Memory {
                load,
                long,
                d,
                address,
                option,
            } => {
                let (address, back) = self.address(address, place)?;
                let [] = self.machine(
                    instruction(arm32::Coprocessor::Memory {
                        load,
                        long,
                        d,
                        option,
                    }),
                    vec![low(address)],
                    32,
                );
                self.write_back(back);
            }
        }
        Some(())
    }
}

/// The bits of the status register that choose the general registers and the byte order of
/// data.
const MODE: u64 = 0x21f;

/// What is known before a statement of the registers that a write of the processor's state
/// replaces.
#[derive(Clone, Default)]
struct Replaced {
    /// The registers whose bits of `MODE` are those of the status register.
    copies: FxHashSet<RegisterIndex>,
    /// The writes since which a register may be another one.
    by: FxHashMap<RegisterIndex, BTreeSet<cfg::Place>>,
}

/// Whether `expr` has none of the bits of `MODE`.
fn clear(expr: &Expr) -> bool {
    let none = |expr: &Expr| matches!(expr, Expr::Const(value, _) if value & MODE == 0);
    match expr {
        Expr::Bin { op, lhs, rhs, .. } => match op {
            BinOp::And => clear(lhs) || clear(rhs),
            BinOp::Or | BinOp::Xor => clear(lhs) && clear(rhs),
            BinOp::Shl => matches!(**rhs, Expr::Const(10..=63, _)),
            _ => false,
        },
        Expr::Select(select) => clear(&select.then) && clear(&select.els),
        _ => none(expr),
    }
}

impl Replaced {
    /// Whether the bits of `MODE` of `expr` are those of the status register.
    fn copied(&self, expr: &Expr) -> bool {
        match expr {
            Expr::Reg { index, width } => *width >= 32 && self.copies.contains(index),
            Expr::Bin { op, lhs, rhs, .. } => match op {
                BinOp::And => {
                    matches!(**rhs, Expr::Const(bits, _) if bits & MODE == MODE) && self.copied(lhs)
                }
                BinOp::Or | BinOp::Xor => {
                    self.copied(lhs) && clear(rhs) || clear(lhs) && self.copied(rhs)
                }
                _ => false,
            },
            Expr::Select(select) => self.copied(&select.then) && self.copied(&select.els),
            _ => false,
        }
    }

    /// Goes over the statement at `at`, adding to `refused` the writes that replaced what it
    /// reads.
    fn step(&mut self, at: cfg::Place, stmt: &Stmt, refused: &mut BTreeSet<cfg::Place>) {
        let mut reads = FxHashSet::default();
        for operand in stmt.operands() {
            collect_reads(operand, &mut reads);
        }
        if matches!(stmt.kind, StmtKind::Ret { .. }) {
            reads.insert(LINK);
        }
        for register in reads {
            refused.extend(self.by.get(&register).into_iter().flatten());
        }
        let copied = match &stmt.kind {
            StmtKind::Assign { value, .. } => self.copied(value),
            StmtKind::Machine { instruction, .. } => matches!(
                instruction,
                MachineInstruction::ArmSpecial {
                    register: Special::Status { saved: false, .. },
                    write: false,
                }
            ),
            _ => false,
        };
        for_each_write(stmt, |register| {
            self.by.remove(&register);
            self.copies.remove(&register);
            if copied {
                self.copies.insert(register);
            }
        });
        let StmtKind::Machine {
            instruction,
            inputs,
            ..
        } = &stmt.kind
        else {
            return;
        };
        let Some(registers) = replaced(instruction) else {
            return;
        };
        if let MachineInstruction::ArmSpecial {
            register: Special::Status { fields, .. },
            ..
        } = instruction
        {
            let needed = MODE & if fields & 2 == 0 { 0xff } else { WORD };
            if let [
                Expr::Bin {
                    op: BinOp::And,
                    lhs,
                    rhs,
                    ..
                },
            ] = inputs.as_slice()
                && matches!(**rhs, Expr::Const(bits, _) if bits & needed == needed)
                && self.copied(lhs)
            {
                return;
            }
            if fields & 2 != 0 {
                refused.insert(at);
            }
        }
        if registers == BANKED {
            self.copies.clear();
        }
        for register in registers {
            self.by.entry(register).or_default().insert(at);
        }
    }

    fn join(&mut self, other: &Self) -> bool {
        let copies = self.copies.len();
        self.copies
            .retain(|register| other.copies.contains(register));
        let mut changed = self.copies.len() != copies;
        for (register, places) in &other.by {
            let known = self.by.entry(*register).or_default();
            let before = known.len();
            known.extend(places);
            changed |= known.len() != before;
        }
        changed
    }
}

/// The general registers that `instruction` may replace by others; None for one that leaves
/// them and the byte order of data as they are.
fn replaced(instruction: &MachineInstruction) -> Option<std::ops::Range<RegisterIndex>> {
    match *instruction {
        MachineInstruction::ArmStateChange(change) => change.mode.map(|_| BANKED),
        MachineInstruction::ArmSpecial {
            register,
            write: true,
        } => {
            let registers = register.replaces();
            let order =
                matches!(register, Special::Status { saved: false, fields } if fields & 2 != 0);
            (!registers.is_empty() || order).then_some(registers)
        }
        _ => None,
    }
}

/// Leaves unsupported each write of the processor's state after which the function reads a
/// general register that is another one from then on, or whose data has another byte order.
pub(super) fn refuse_replaced(blocks: &mut [Block]) {
    let replaces = |stmt: &Stmt| {
        matches!(&stmt.kind, StmtKind::Machine { instruction, .. }
            if replaced(instruction).is_some())
    };
    if !blocks.iter().flat_map(|block| &block.stmts).any(replaces) {
        return;
    }
    let mut refused = BTreeSet::new();
    let mut analysis = cfg::analysis(
        |state: &mut Replaced, at, stmt| state.step(at, stmt, &mut refused),
        Replaced::join,
    );
    let cfg = Cfg::normal(blocks);
    cfg::forward(&mut analysis, blocks, &cfg, [(0, Replaced::default())]);
    drop(analysis);
    for place in refused {
        let stmt = &mut blocks[place.block].stmts[place.position];
        let StmtKind::Machine {
            instruction,
            inputs,
            ..
        } = &stmt.kind
        else {
            continue;
        };
        let name = match instruction {
            MachineInstruction::ArmSpecial { register, .. } => format!("msr {register}"),
            _ => "cps".to_owned(),
        };
        let mut reads = FxHashSet::default();
        for input in inputs {
            collect_reads(input, &mut reads);
        }
        stmt.kind = StmtKind::Unsupported {
            text: format!("ARM {name} at {:#x}", stmt.at.unwrap_or_default()),
            writes: Some(replaced(instruction).into_iter().flatten().collect()),
            reads: Some(reads.into_iter().collect()),
        };
    }
}

/// Takes a flag that has a slot from the status register itself where a read of the register
/// follows no write of the slot.
pub(super) fn flags_on_entry(blocks: &mut [Block]) {
    let reads = |stmt: &Stmt| {
        matches!(&stmt.kind, StmtKind::Machine {
            instruction: MachineInstruction::ArmSpecial { register, write: false }, ..
        } if register.holds_flags())
    };
    if !blocks.iter().flat_map(|block| &block.stmts).any(reads) {
        return;
    }
    let mut entered = FxHashMap::default();
    let mut analysis = cfg::analysis(
        |written: &mut [bool; 2], at: cfg::Place, stmt: &Stmt| {
            if reads(stmt) {
                entered.insert(at, *written);
            }
            for_each_write(stmt, |register| {
                for (written, held) in written.iter_mut().zip(media::HELD) {
                    *written |= register == held.slot;
                }
            });
        },
        |known, other| {
            let before = *known;
            for (known, other) in known.iter_mut().zip(other) {
                *known |= other;
            }
            *known != before
        },
    );
    let cfg = Cfg::normal(blocks);
    cfg::forward(&mut analysis, blocks, &cfg, [(0, [false; 2])]);
    drop(analysis);
    for (at, written) in entered {
        let stmts = &mut blocks[at.block].stmts[at.position..];
        let [read, rest @ ..] = stmts else { continue };
        let StmtKind::Machine { outputs, .. } = &read.kind else {
            continue;
        };
        let read = Expr::reg(outputs[0].index, 32);
        let Some(StmtKind::Assign { value, .. }) = rest.first_mut().map(|stmt| &mut stmt.kind)
        else {
            continue;
        };
        for (held, written) in media::HELD.into_iter().zip(written) {
            if !written {
                read_instead(value, &read, held.bits, &(held.value)());
            }
        }
    }
}

/// Has `status` take `bits` from `read`, which it masks, instead of from `held`.
fn read_instead(status: &mut Expr, read: &Expr, bits: u64, held: &Expr) {
    if status == held {
        *status = Expr::number(0);
        return;
    }
    if let Expr::Bin {
        op: BinOp::And,
        lhs,
        rhs,
        ..
    } = status
        && **lhs == *read
        && let Expr::Const(mask, _) = &mut **rhs
    {
        *mask |= bits;
        return;
    }
    for child in children_mut(status) {
        read_instead(child, read, bits, held);
    }
}
