use super::{is_kept, keep, release};
use crate::passes::frame::{drop_dead_frame_stores, elide_callee_saves};
use crate::passes::frame_slots::name_addresses;
use crate::passes::memory::forward_stored_values;
use vlk_base::target::Isa;
use vlk_ir::ir::frame::frame_address;
use vlk_ir::ir::{BinOp, Block, Cond, Expr, FunctionIr, RegRef, Stmt, StmtKind};
use vlk_types::types::Convention;

const RAX: u16 = 0;
const RSP: u16 = 4;
/// Where the save area and the list lie from the stack pointer on entry.
const AREA: i64 = -0xb8;
const LIST: i64 = -0xd8;

fn load(addr: Expr, width: u8) -> Expr {
    Expr::Load {
        addr: Box::new(addr),
        width,
        signed: false,
    }
}

fn assign(index: u16, value: Expr) -> Stmt {
    Stmt::assign(RegRef { index, width: 64 }, value)
}

/// An optimized `int f(int n, ...) { va_list l; va_start(l, n); return va_arg(l, int); }`
/// that reads the address of the save area from the list and takes the argument from there.
fn variadic() -> FunctionIr {
    let at = |offset| frame_address(RSP, offset);
    let convention = Convention::SysV;
    let mut stmts: Vec<Stmt> = (1..6)
        .map(|position| {
            let register = convention.arguments()[position];
            Stmt::store(at(AREA + 8 * position as i64), Expr::reg(register, 64), 8)
        })
        .collect();
    let flag = Expr::bin(BinOp::And, Expr::reg(RAX, 64), Expr::number(0xff));
    stmts.push(Stmt::brif(Cond::Eq, flag, Expr::number(0), 0x20));
    let mut ir = FunctionIr::single_block(Isa::X86_64, stmts);
    ir.declaration.convention = convention;
    let floats = (0..).zip(convention.float_arguments());
    ir.code.blocks.push(Block {
        start: 0x10,
        stmts: floats
            .flat_map(|(position, register)| {
                [0, 1].map(|half| {
                    let to = AREA + 48 + 16 * position + 8 * i64::from(half);
                    Stmt::store(at(to), Expr::reg(register + half, 64), 8)
                })
            })
            .collect(),
    });
    let count = Expr::reg(1, 64);
    ir.code.blocks.push(Block {
        start: 0x20,
        stmts: vec![
            Stmt::store(at(LIST + 16), at(AREA), 8),
            Stmt::store(at(LIST + 8), at(8), 8),
            Stmt::store(at(LIST), Expr::number(0x30_0000_0008), 8),
            assign(1, load(at(LIST), 4)),
            assign(2, load(at(LIST + 16), 8)),
            Stmt::store(
                at(LIST),
                Expr::bin(BinOp::Add, count.clone(), Expr::number(8)),
                4,
            ),
            Stmt::ret(load(Expr::bin(BinOp::Add, Expr::reg(2, 64), count), 4)),
        ],
    });
    ir
}

fn stores(ir: &FunctionIr) -> usize {
    ir.code
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .filter(|stmt| matches!(&stmt.kind, StmtKind::Store { .. }))
        .count()
}

#[test]
fn what_a_list_needs_stays_until_it_is_released() {
    let mut ir = variadic();
    let original = ir.render();
    keep(&mut ir);
    // After the saves in either block, after the setup and before the return.
    let kept: Vec<usize> = ir
        .code
        .blocks
        .iter()
        .map(|block| block.stmts.iter().filter(|stmt| is_kept(stmt)).count())
        .collect();
    assert_eq!(kept, [1, 1, 2], "{}", ir.render());

    name_addresses(&mut ir);
    elide_callee_saves(&mut ir);
    forward_stored_values(&mut ir);
    drop_dead_frame_stores(&mut ir);
    assert_eq!(stores(&ir), 5 + 16 + 4, "{}", ir.render());
    assert!(release(&mut ir));
    assert_eq!(ir.render(), original);
    assert!(!release(&mut ir));
}

#[test]
fn a_function_without_a_list_has_nothing_to_keep() {
    let slot = frame_address(RSP, -8);
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![
            Stmt::store(slot.clone(), Expr::reg(7, 64), 8),
            Stmt::ret(load(slot, 8)),
        ],
    );
    ir.declaration.convention = Convention::SysV;
    keep(&mut ir);
    assert!(!release(&mut ir), "{}", ir.render());
}
