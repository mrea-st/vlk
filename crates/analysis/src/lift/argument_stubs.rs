//! Calls of the stubs that set arguments themselves: each is a call of the
//! function the stub leads to, with those arguments.

use vlk_ir::ir::{Expr, RegRef, Stmt};
use vlk_loader::loader::{ArgumentStub, Held};
use vlk_program::program::Program;
use vlk_types::types::CallKind;

fn value(held: Held) -> Expr {
    match held {
        Held::Address(address) => Expr::address(address),
        Held::Pointer(slot) => Expr::load(Expr::address(slot), 8),
        Held::Register(register) => Expr::reg(register, 64),
    }
}

/// What a call of `stub` does, as an instruction gives it.
pub(super) fn call(kind: CallKind, program: &Program, stub: &ArgumentStub) -> Vec<Stmt> {
    let set = stub.arguments.iter().map(|&(index, held)| {
        let dest = RegRef { index, width: 64 };
        Stmt::assign(dest, value(held))
    });
    let call = match stub.function {
        Held::Address(target) => super::calls::bare(kind, program, Some(target)),
        through => super::call_through(kind, program.image(), value(through)),
    };
    set.chain([call]).collect()
}

/// A jump to `stub` out of the function.
pub(super) fn tail(program: &Program, stub: &ArgumentStub, at: Option<u64>) -> Vec<Stmt> {
    let returned = Stmt::ret(super::calls::returned(program.image().isa));
    let called = call(CallKind::Tail, program, stub).into_iter();
    called
        .map(|stmt| stmt.with_origin(at))
        .chain([returned])
        .collect()
}
