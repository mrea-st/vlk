use super::finish_instruction;
use crate::lift::flags::Flags;
use crate::lift::machine::{Emitter, Machine};
use vlk_arch::arch::RegisterIndex;
use vlk_ir::ir::visit::reads_register;
use vlk_ir::ir::{Expr, Stmt, StmtKind};

struct Fixed {
    out: Emitter,
    sets_flags: bool,
    reads_flags: bool,
    written: Option<Vec<RegisterIndex>>,
}

impl Fixed {
    fn pending() -> Self {
        Self {
            out: Emitter::pending(Some(Flags::difference(
                64,
                Expr::reg(1, 64),
                Expr::number(2),
            ))),
            sets_flags: false,
            reads_flags: false,
            written: None,
        }
    }
}

impl Machine for Fixed {
    type Instruction = ();

    fn out(&mut self) -> &mut Emitter {
        &mut self.out
    }

    fn branch_target(&self, (): &(), _: u64) -> Option<u64> {
        None
    }

    fn step(&mut self, (): &(), _: u64) -> bool {
        false
    }

    fn written(&mut self, (): &()) -> Option<Vec<RegisterIndex>> {
        self.written.clone()
    }

    fn sets_flags(&self, (): &()) -> bool {
        self.sets_flags
    }

    fn reads_flags(&self, (): &()) -> bool {
        self.reads_flags
    }
}

#[test]
fn an_unsupported_statement_keeps_the_registers_it_names() {
    let mut machine = Fixed::pending();
    machine.written = Some(vec![3]);
    machine.out.stmts.push(Stmt::from(StmtKind::Unsupported {
        text: "frob".to_owned(),
        writes: Some(vec![9]),
        reads: None,
    }));
    finish_instruction(&mut machine, &(), 0);
    assert!(
        matches!(machine.out.stmts.as_slice(), [Stmt { kind: StmtKind::Unsupported { writes: Some(writes), .. }, .. }]
            if writes == &[9]),
        "{:?}",
        machine.out.stmts
    );
    let mut machine = Fixed::pending();
    machine.out.stmts.push(Stmt::unsupported("frob"));
    finish_instruction(&mut machine, &(), 0);
    assert!(matches!(
        machine.out.stmts.last(),
        Some(Stmt {
            kind: StmtKind::Unsupported { writes: None, .. },
            ..
        })
    ));
}

#[test]
fn an_unsupported_instruction_leaves_the_flags_the_values_they_compare() {
    for (written, saved) in [(Some(vec![1]), true), (None, true), (Some(vec![3]), false)] {
        let mut machine = Fixed::pending();
        machine.written = written;
        machine.out.stmts.push(Stmt::unsupported("frob"));
        finish_instruction(&mut machine, &(), 0);
        let reads = machine.out.flags.pending.as_mut().is_some_and(|flags| {
            flags
                .operands_mut()
                .iter()
                .any(|(operand, _)| reads_register(operand, 1))
        });
        assert_eq!(reads, !saved);
        assert_eq!(
            matches!(
                machine.out.stmts.as_slice(),
                [
                    Stmt {
                        kind: StmtKind::Assign { value, .. },
                        ..
                    },
                    Stmt {
                        kind: StmtKind::Unsupported { .. },
                        ..
                    }
                ] if *value == Expr::reg(1, 64)
            ),
            saved,
            "{:?}",
            machine.out.stmts
        );
    }
}

#[test]
fn flags_set_in_a_way_not_modelled_are_unknown() {
    let mut machine = Fixed::pending();
    machine.sets_flags = true;
    machine.out.set_flags(Some(Flags::difference(
        64,
        Expr::reg(5, 64),
        Expr::number(1),
    )));
    finish_instruction(&mut machine, &(), 0);
    assert!(machine.out.flags.pending.is_some());
    assert!(machine.out.flags.touched);
    let mut machine = Fixed::pending();
    machine.sets_flags = true;
    finish_instruction(&mut machine, &(), 0);
    assert!(machine.out.flags.pending.is_none());
    assert!(machine.out.flags.touched);
    let mut machine = Fixed::pending();
    finish_instruction(&mut machine, &(), 0);
    assert!(machine.out.flags.pending.is_some());
    assert!(!machine.out.flags.touched);
}

#[test]
fn an_unsupported_instruction_that_only_reads_the_flags_leaves_them() {
    for (reads_flags, touched) in [(true, false), (false, true)] {
        let mut machine = Fixed::pending();
        machine.reads_flags = reads_flags;
        machine.out.stmts.push(Stmt::unsupported("frob"));
        finish_instruction(&mut machine, &(), 0);
        assert_eq!(machine.out.flags.touched, touched);
        assert!(machine.out.flags.pending.is_some());
    }
}
