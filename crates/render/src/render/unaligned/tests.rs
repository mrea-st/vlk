use super::*;
use vlk_ir::ir::Stmt;

const POINTER: RegisterIndex = 7;
const SIZE: RegisterIndex = 6;
const VARIABLE: RegisterIndex = vlk_ir::ir::VARIABLE_BASE;

fn reg(index: RegisterIndex) -> Expr {
    Expr::reg(index, 64)
}

fn bin(op: BinOp, lhs: Expr, rhs: Expr) -> Expr {
    Expr::bin(op, lhs, rhs)
}

fn and(value: Expr, mask: u64) -> Expr {
    bin(BinOp::And, value, Expr::number(mask))
}

fn assign(index: RegisterIndex, value: Expr) -> Stmt {
    Stmt::assign(vlk_ir::ir::RegRef::new(index, 64), value)
}

fn function(mut stmts: Vec<Stmt>) -> FunctionIr {
    stmts.push(Stmt::ret(Expr::load(reg(POINTER), 8)));
    FunctionIr::single_block(Isa::X86_64, stmts)
}

#[test]
fn accesses_are_unaligned_where_the_low_bits_of_their_address_are_cleared() {
    let sum = |lhs, rhs| bin(BinOp::Add, lhs, rhs);
    for (name, stmts, expected) in [
        (
            "p & ~7",
            vec![assign(VARIABLE, Expr::load(and(reg(POINTER), !7), 8))],
            true,
        ),
        (
            "(p + 15) & ~7 in a variable",
            vec![
                assign(VARIABLE, sum(reg(POINTER), Expr::number(15))),
                assign(VARIABLE + 1, and(reg(VARIABLE), !7)),
                assign(VARIABLE + 2, Expr::load(reg(VARIABLE + 1), 8)),
            ],
            true,
        ),
        (
            "p - (p & 7) + 8",
            vec![
                assign(VARIABLE, and(reg(POINTER), 7)),
                assign(
                    VARIABLE + 1,
                    sum(
                        bin(BinOp::Sub, reg(POINTER), reg(VARIABLE)),
                        Expr::number(8),
                    ),
                ),
                Stmt::store(reg(VARIABLE + 1), Expr::number(0), 8),
            ],
            true,
        ),
        (
            "p + (n & ~7)",
            vec![
                assign(VARIABLE, sum(reg(POINTER), and(reg(SIZE), !7))),
                Stmt::store(reg(VARIABLE), Expr::number(0), 8),
            ],
            false,
        ),
        (
            "a mask that leads to no memory",
            vec![assign(VARIABLE, and(reg(POINTER), !7))],
            false,
        ),
        (
            "a mask of the stack pointer",
            vec![Stmt::store(
                and(reg(vlk_arch::arch::stack_pointer(Isa::X86_64)), !15),
                Expr::number(0),
                8,
            )],
            false,
        ),
        (
            "another address",
            vec![Stmt::store(and(reg(SIZE), !7), Expr::number(0), 8)],
            false,
        ),
    ] {
        let found = bases(&function(stmts), |index| index == POINTER);
        assert_eq!(found.contains(&POINTER), expected, "{name}: {found:?}");
    }
}

#[test]
fn an_unaligned_access_is_of_a_type_the_prelude_defines() {
    let mut ir = function(vec![Stmt::store(and(reg(POINTER), !7), Expr::number(0), 8)]);
    ir.declaration.params = vec![vlk_types::types::Param::new(POINTER, "a0", CType::U64)];
    let text = crate::render::render(&ir, &[], &crate::render::Symbols::default(), &[]);
    let definition = "typedef uint64_t vlk_unaligned_u64 __attribute__((aligned(1), may_alias));";
    assert_eq!(text.matches(definition).count(), 1, "{text}");
    assert!(text.contains("return *(vlk_unaligned_u64 *)a0;"), "{text}");
    assert!(text.contains("*(uint64_t *)(a0 & "), "{text}");
}
