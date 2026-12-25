use super::settle_comparisons;
use crate::testing::assign;
use vlk_arch::arch::RegisterIndex;
use vlk_arch::arch::x86::X87_STATUS;
use vlk_base::target::Isa;
use vlk_ir::ir::semantics::evaluate;
use vlk_ir::ir::{
    BinOp, Cond, Expr, ExtendedOp, FunctionIr, MachineInstruction, Operation, RELATIONS, RegRef,
    Stmt, StmtKind,
};

const ONE: [u64; 2] = [1 << 63, 0x3fff];
const TWO: [u64; 2] = [1 << 63, 0x4000];
const NAN: [u64; 2] = [3 << 62, 0x7fff];

/// Two registers for each value compared, and one the code computes in.
const VALUES: [RegisterIndex; 4] = [1, 2, 3, 6];
const STORED: RegisterIndex = 0;
const WORD: RegisterIndex = 7;
const EARLIER: RegisterIndex = 8;

fn bits(op: BinOp, value: Expr, with: u64) -> Expr {
    Expr::bin(op, value, Expr::number(with))
}

/// A comparison, its status word stored, and a branch on `test` of it.
fn tested(cond: Cond, test: Expr, against: u64) -> FunctionIr {
    let args = VALUES.map(|index| Expr::reg(index, 64)).to_vec();
    let relation = Expr::apply(Operation::Extended(ExtendedOp::Relation), args);
    let word = Expr::bin(
        BinOp::Or,
        Expr::reg(X87_STATUS, 64),
        bits(BinOp::And, Expr::reg(WORD, 64), 0xbaff),
    );
    FunctionIr::single_block(
        Isa::I386,
        vec![
            assign(X87_STATUS, relation),
            Stmt::machine(
                MachineInstruction::X87Word { status: true },
                Vec::new(),
                vec![RegRef::new(WORD, 64)],
            ),
            assign(STORED, word),
            Stmt::brif(cond, test, Expr::number(against), 0),
        ],
    )
}

fn high(mask: u64) -> Expr {
    let shifted = bits(BinOp::Shr, Expr::reg(STORED, 64), 8);
    bits(BinOp::And, shifted, mask)
}

fn branch(ir: &FunctionIr) -> (Cond, Expr, Expr) {
    let Some(Stmt {
        kind: StmtKind::Brif { cond, lhs, rhs, .. },
        ..
    }) = ir.code.blocks[0].stmts.last()
    else {
        panic!("the branch stays");
    };
    (*cond, lhs.clone(), rhs.clone())
}

/// Every test of the condition bits asks for the relations the word gives it
/// for, whichever they are.
#[test]
fn a_test_of_the_word_asks_for_the_relations_that_pass_it() {
    let pairs = [(TWO, ONE), (ONE, TWO), (ONE, ONE), (ONE, NAN)];
    for mask in [0x01, 0x04, 0x05, 0x40, 0x41, 0x44, 0x45] {
        for against in [0, 0x01, 0x40, 0x45] {
            for cond in [Cond::Eq, Cond::Ne] {
                let mut ir = tested(cond, high(mask), against);
                settle_comparisons(&mut ir);
                let (settled, lhs, rhs) = branch(&ir);
                let test = Expr::truth(settled, lhs, rhs);
                for ((a, b), word) in pairs.into_iter().zip(RELATIONS) {
                    let values = [a[0], a[1], b[0], b[1]];
                    let holds = evaluate(&test, &|register| {
                        let at = VALUES.iter().position(|index| *index == register)?;
                        Some(values[at])
                    });
                    let equal = (word >> 8 & mask) == against;
                    assert_eq!(
                        holds,
                        Some(u64::from(equal == (cond == Cond::Eq))),
                        "{mask:#x} {cond:?} {against:#x} on {word:#x}: {test:?}"
                    );
                }
            }
        }
    }
}

#[test]
fn a_test_of_other_bits_or_of_changed_values_stays() {
    // Bit 13 of the word is no condition bit.
    let mut ir = tested(Cond::Ne, high(0x20), 0);
    let before = branch(&ir);
    settle_comparisons(&mut ir);
    assert_eq!(branch(&ir), before);
    // A value compared is written before the branch, and before it all.
    let mut ir = tested(Cond::Ne, high(0x45), 0);
    ir.code.blocks[0]
        .stmts
        .insert(3, assign(VALUES[0], Expr::number(0)));
    ir.code.blocks[0]
        .stmts
        .insert(0, assign(VALUES[0], Expr::number(1)));
    let before = branch(&ir);
    settle_comparisons(&mut ir);
    assert_eq!(branch(&ir), before);
}

/// A second comparison leaves the bits above its word as the first left them.
#[test]
fn the_bits_a_test_masks_away_do_not_matter() {
    let first = Expr::apply(
        Operation::Extended(ExtendedOp::Relation),
        VALUES
            .map(|index| Expr::reg(index, 64))
            .iter()
            .rev()
            .cloned()
            .collect(),
    );
    let kept = bits(BinOp::And, Expr::reg(EARLIER, 64), !0xffff);
    let beside = |mask| {
        let mut ir = tested(Cond::Ne, high(mask), 0);
        let StmtKind::Assign { value, .. } = &mut ir.code.blocks[0].stmts[2].kind else {
            panic!("the word");
        };
        *value = Expr::bin(
            BinOp::Or,
            kept.clone(),
            bits(BinOp::And, value.clone(), 0xffff),
        );
        ir.code.blocks[0]
            .stmts
            .insert(0, assign(EARLIER, first.clone()));
        let before = branch(&ir);
        settle_comparisons(&mut ir);
        (before, branch(&ir))
    };
    let mut alone = tested(Cond::Ne, high(0x45), 0);
    settle_comparisons(&mut alone);
    assert_eq!(beside(0x45).1, branch(&alone));
    // Bit 16 comes from the first comparison.
    let (before, after) = beside(0x145);
    assert_eq!(before, after);
}

/// Each variable reads the one before twice.
#[test]
fn a_word_is_followed_through_every_variable_it_was_computed_in() {
    let mut alone = tested(Cond::Ne, high(0x45), 0);
    settle_comparisons(&mut alone);
    let mut ir = tested(Cond::Ne, high(0x45), 0);
    let stmts = &mut ir.code.blocks[0].stmts;
    let Some(last) = stmts.pop() else {
        panic!("the branch");
    };
    let first = vlk_ir::ir::VARIABLE_BASE;
    let mut before = STORED;
    for variable in first..first + 40 {
        let part = |mask| bits(BinOp::And, Expr::reg(before, 64), mask);
        stmts.push(assign(
            variable,
            Expr::bin(BinOp::Or, part(0xff00), part(0xff)),
        ));
        before = variable;
    }
    let StmtKind::Brif { cond, rhs, .. } = last.kind else {
        panic!("the branch");
    };
    let shifted = bits(BinOp::Shr, Expr::reg(before, 64), 8);
    stmts.push(Stmt::brif(cond, bits(BinOp::And, shifted, 0x45), rhs, 0));
    settle_comparisons(&mut ir);
    assert_eq!(branch(&ir), branch(&alone));
}
