use super::{
    BinOp, Expr, Instruction, Lifter, Operand, RegRef, SizeCode, Stmt, Write, a64, memory,
    register_width,
};
use vlk_ir::ir::{AtomicOp, MachineInstruction, Ordering};

/// The order of an access with acquire or release semantics or both. A load
/// with both, as an update has, is not moved before an earlier store with them:
/// the order C calls sequentially consistent, which plain acquire loads and
/// release stores of the architecture have too, but for `ldapr`.
pub(in crate::lift) fn ordering(acquires_and_releases: (bool, bool)) -> Ordering {
    match acquires_and_releases {
        (false, false) => Ordering::Relaxed,
        (true, false) => Ordering::Acquire,
        (false, true) => Ordering::Release,
        (true, true) => Ordering::SeqCst,
    }
}

/// `casp`: the two words at an address compared with a pair of registers, which take
/// them, and replaced by another pair where they are equal.
fn compare_exchange_pair(lifter: &mut Lifter, ins: &Instruction, ordering: Ordering) -> Option<()> {
    let (Operand::RegisterPair(size, expected), Operand::RegisterPair(_, desired)) =
        (ins.operands[0], ins.operands[1])
    else {
        return None;
    };
    let bits = if size == SizeCode::X { 64 } else { 32 };
    let mut inputs = vec![memory::memory(ins.operands[2])?.address];
    for part in [0, 1] {
        for first in [desired, expected] {
            inputs.push(lifter.operand(Operand::Register(size, first + part), bits)?);
        }
    }
    let output = |part| RegRef {
        index: vlk_ir::ir::temporaries::AARCH64_OUTPUTS + part,
        width: bits,
    };
    lifter.out.preserve(Write::Memory);
    for part in [0, 1] {
        lifter
            .out
            .preserve(Write::Register(output(part).index, None));
    }
    lifter.out.stmts.push(Stmt::machine(
        MachineInstruction::Atomic {
            op: AtomicOp::CompareExchange,
            width: bits / 4,
            ordering,
        },
        inputs,
        vec![output(0), output(1)],
    ));
    for part in [0, 1] {
        let result = Expr::reg(output(part).index, bits);
        lifter.put(Operand::Register(size, expected + part), result)?;
    }
    Some(())
}

/// The operation, the bytes it accesses (none for as many as the register has), and
/// its ordering bits: release, and acquire above it.
pub(super) fn atomic(opcode: a64::Opcode) -> Option<(AtomicOp, Option<u8>, u8)> {
    use a64::Opcode as O;
    let (op, bytes, order) = match opcode {
        O::LDADD(order) => (AtomicOp::Add, 0, order),
        O::LDADDB(order) => (AtomicOp::Add, 1, order),
        O::LDADDH(order) => (AtomicOp::Add, 2, order),
        O::LDCLR(order) => (AtomicOp::And, 0, order),
        O::LDCLRB(order) => (AtomicOp::And, 1, order),
        O::LDCLRH(order) => (AtomicOp::And, 2, order),
        O::LDSET(order) => (AtomicOp::Or, 0, order),
        O::LDSETB(order) => (AtomicOp::Or, 1, order),
        O::LDSETH(order) => (AtomicOp::Or, 2, order),
        O::LDEOR(order) => (AtomicOp::Xor, 0, order),
        O::LDEORB(order) => (AtomicOp::Xor, 1, order),
        O::LDEORH(order) => (AtomicOp::Xor, 2, order),
        O::LDSMAX(order) => (AtomicOp::Max, 0, order),
        O::LDSMAXB(order) => (AtomicOp::Max, 1, order),
        O::LDSMAXH(order) => (AtomicOp::Max, 2, order),
        O::LDSMIN(order) => (AtomicOp::Min, 0, order),
        O::LDSMINB(order) => (AtomicOp::Min, 1, order),
        O::LDSMINH(order) => (AtomicOp::Min, 2, order),
        O::LDUMAX(order) => (AtomicOp::MaxUnsigned, 0, order),
        O::LDUMAXB(order) => (AtomicOp::MaxUnsigned, 1, order),
        O::LDUMAXH(order) => (AtomicOp::MaxUnsigned, 2, order),
        O::LDUMIN(order) => (AtomicOp::MinUnsigned, 0, order),
        O::LDUMINB(order) => (AtomicOp::MinUnsigned, 1, order),
        O::LDUMINH(order) => (AtomicOp::MinUnsigned, 2, order),
        O::SWP(order) => (AtomicOp::Exchange, 0, order),
        O::SWPB(order) => (AtomicOp::Exchange, 1, order),
        O::SWPH(order) => (AtomicOp::Exchange, 2, order),
        O::CAS(order) => (AtomicOp::CompareExchange, 0, order),
        O::CASB(order) => (AtomicOp::CompareExchange, 1, order),
        O::CASH(order) => (AtomicOp::CompareExchange, 2, order),
        O::LDAR => (AtomicOp::Load, 0, 3),
        O::LDARB => (AtomicOp::Load, 1, 3),
        O::LDARH => (AtomicOp::Load, 2, 3),
        O::LDAPR | O::LDAPUR => (AtomicOp::Load, 0, 2),
        O::LDAPRB | O::LDAPURB => (AtomicOp::Load, 1, 2),
        O::LDAPRH | O::LDAPURH => (AtomicOp::Load, 2, 2),
        O::STLR | O::STLUR => (AtomicOp::Store, 0, 3),
        O::STLRB | O::STLURB => (AtomicOp::Store, 1, 3),
        O::STLRH | O::STLURH => (AtomicOp::Store, 2, 3),
        O::CASP(order) => (AtomicOp::CompareExchange, 0, order),
        _ => return None,
    };
    Some((op, (bytes != 0).then_some(bytes), order))
}

pub(super) fn lift(
    lifter: &mut Lifter,
    ins: &Instruction,
    (op, bytes, order): (AtomicOp, Option<u8>, u8),
) -> Option<()> {
    let ops = ins.operands;
    let (mut acquire, release) = (order & 2 != 0, order & 1 != 0);
    if matches!(ops[0], Operand::RegisterPair(..)) {
        return compare_exchange_pair(lifter, ins, ordering((acquire, release)));
    }
    let width = bytes.unwrap_or(register_width(ops[0])? / 8);
    let bits = width * 8;
    let source = lifter.operand(ops[0], bits)?;
    // Loads and stores name one register; the others write their result to the
    // second, but for a compare-exchange, whose second is the replacement.
    let (address, result, operands) = match op {
        AtomicOp::Load => (ops[1], Some(ops[0]), vec![]),
        AtomicOp::Store => (ops[1], None, vec![source]),
        AtomicOp::CompareExchange => {
            let desired = lifter.operand(ops[1], bits)?;
            (ops[2], Some(ops[0]), vec![desired, source])
        }
        _ => {
            // The acquire bit is ignored when the result is discarded.
            acquire &= !matches!(ops[1], Operand::Register(_, 31));
            // `ldclr` clears the bits the source has.
            let source = match op {
                AtomicOp::And => Expr::bin(BinOp::Xor, source, Expr::constant(u64::MAX)),
                _ => source,
            };
            (ops[2], Some(ops[1]), vec![source])
        }
    };
    let mut inputs = vec![memory::memory(address)?.address];
    inputs.extend(operands);
    let output = RegRef {
        index: vlk_ir::ir::temporaries::AARCH64_ATOMIC,
        width: bits,
    };
    lifter.out.preserve(Write::Memory);
    lifter.out.preserve(Write::Register(output.index, None));
    lifter.out.stmts.push(Stmt::machine(
        MachineInstruction::Atomic {
            op,
            width,
            ordering: ordering((acquire, release)),
        },
        inputs,
        result.map(|_| output).into_iter().collect(),
    ));
    match result {
        Some(result) => lifter.put(result, Expr::reg(output.index, bits)),
        None => Some(()),
    }
}
