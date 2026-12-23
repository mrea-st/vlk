use rustc_hash::{FxHashMap, FxHashSet};

use vlk_base::target::Isa;
use vlk_ir::ir::{Block, Call, Expr, Stmt, StmtKind};
use vlk_loader::loader::Image;
use vlk_program::program::Program;
use vlk_prototypes::prototypes;
use vlk_types::types::Precision;

use super::results::left_alone_by_callers;

/// The register the code of a function shows to return a float in. ARM code tells too
/// little of a value's precision, and i386 code returns one on the x87 stack.
pub(super) fn float_return_slot(image: &Image) -> Option<u16> {
    vlk_types::types::Convention::of(image.isa, image.format, false)
        .float_result()
        .filter(|_| !matches!(image.isa, Isa::Arm32 | Isa::I386))
}

/// The integer return register may hold what the function used last to reach memory, so
/// where its body does not decide, its callers do. A float the ABI has no register for is
/// returned as integer bits.
pub(super) fn float_result_of(
    blocks: &[Block],
    program: &Program,
    addr: u64,
    callee_float: &dyn Fn(u64) -> u8,
) -> Option<Precision> {
    let image = program.image();
    let read = || {
        let after_calls =
            |register| read_after_calls(program, addr, register, &mut FxHashSet::default());
        float_return_slot(image).is_some_and(after_calls) && !after_calls(vlk_arch::arch::RETURN)
    };
    let only_float = |results: CallResults| {
        let slot = float_return_slot(image)?;
        let made = made_to_return(
            super::summary::whole(image, addr, blocks),
            addr,
            &[vlk_arch::arch::RETURN, slot],
            &|stmt| {
                returned_precision(image, stmt, callee_float).map(|_| match results {
                    CallResults::Returned => vec![slot],
                    CallResults::Dropped => Vec::new(),
                })
            },
        )?;
        // What a call or an instruction made for another value leaves in the integer
        // register may be nobody's result; a float the function itself puts in the register
        // for nothing else is one.
        let integer = vlk_arch::arch::RETURN;
        Some(match made[..] {
            [_, Made::Nothing] => false,
            [Made::Nothing, _] => true,
            [Made::Beside | Made::Call, Made::Own] => {
                left_alone_by_callers(program, addr, integer, slot)
            }
            _ => false,
        })
    };
    let ignored = || {
        float_return_slot(image)
            .is_some_and(|slot| left_alone_by_callers(program, addr, slot, vlk_arch::arch::RETURN))
    };
    float_result_read(blocks, image, callee_float, read, ignored, only_float).filter(|precision| {
        image
            .float_abi
            .in_registers(u64::from(precision.bits() / 8))
    })
}

/// Whether a caller of the function at `addr` reads what the function leaves in
/// `register`, right after a call or where it ends in one after its own calls.
fn read_after_calls(
    program: &Program,
    addr: u64,
    register: u16,
    seen: &mut FxHashSet<u64>,
) -> bool {
    use vlk_ir::ir::visit::{reads_register, statement_writes_register};
    use vlk_types::types::CallKind;
    seen.insert(addr)
        && super::results::callers(program, addr)
            .iter()
            .any(|&caller| {
                let Some(blocks) = super::results::body(program, caller) else {
                    return false;
                };
                let mut ends_in_call = false;
                let read = blocks.iter().any(|block| {
                    let mut called = false;
                    block.stmts.iter().any(|stmt| {
                        if let StmtKind::Call(Call {
                            kind,
                            target,
                            through,
                            ..
                        }) = &stmt.kind
                        {
                            let this = *target == Some(addr) && through.is_none();
                            called = this && *kind == CallKind::Invoke;
                            ends_in_call |= this && *kind == CallKind::Tail;
                            return false;
                        }
                        if !called {
                            return false;
                        }
                        // Every return names the integer register, whatever the function
                        // returns: it hands on what the call left.
                        if matches!(&stmt.kind, StmtKind::Ret { .. }) {
                            ends_in_call = true;
                            return false;
                        }
                        // A write of one half of the register reads the other only to keep it.
                        called = !statement_writes_register(stmt, register);
                        stmt.operands().into_iter().any(|operand| {
                            super::import_arguments::used_as(operand, register).is_some()
                                || called && reads_register(operand, register)
                        })
                    })
                });
                read || ends_in_call && read_after_calls(program, caller, register, seen)
            })
}

/// What the floats that the calls of a function return tell of its own result.
#[derive(Clone, Copy, PartialEq)]
pub(super) enum CallResults {
    /// One left in the register is the result, as one computed there is.
    Returned,
    /// Nothing, as no caller reads the register.
    Dropped,
}

/// Who makes a value that serves nothing but the return of a function.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Made {
    /// There is no such value.
    Nothing,
    /// An instruction leaves it that makes a value the function uses as well, as a division
    /// leaves the quotient beside the remainder.
    Beside,
    /// A call leaves it.
    Call,
    /// The function's own code does.
    Own,
}

/// Who makes the values `ir` leaves in each of `registers` that serve nothing but its return: a
/// counter, an address or the bits another result is made of may be left in one, and a pop
/// that only frees the stack fills the integer one. What a call of the function at `addr`
/// itself leaves tells nothing; `float_call` lists the results in float registers of one
/// that returns such, which leaves no integer.
pub(super) fn made_to_return(
    mut ir: vlk_ir::ir::FunctionIr,
    addr: u64,
    registers: &[u16],
    float_call: &dyn Fn(&Stmt) -> Option<Vec<u16>>,
) -> Option<Vec<Made>> {
    let results = registers.iter().map(|&register| Expr::reg(register, 64));
    super::lifted::set_returns(
        &mut ir.blocks,
        &Expr::apply(vlk_ir::ir::Operation::Results, results.collect()),
    );
    let sp = vlk_arch::arch::stack_pointer(ir.isa);
    let at_stack = |addr: &Expr| matches!(addr, Expr::Reg { index, .. } if *index == sp);
    let pushed = pushes_result(&ir.blocks, sp);
    let ssa = crate::ssa::build(&ir)?;
    let mut sources: FxHashMap<u16, Vec<u16>> = FxHashMap::default();
    for phi in ssa.phis.iter().flatten() {
        sources.insert(phi.value, phi.args.clone());
    }
    let joined: FxHashSet<u16> = sources.keys().copied().collect();
    // The values the function makes, but the ones that free the stack.
    let mut made: FxHashMap<u16, Made> = FxHashMap::default();
    let mut together: FxHashMap<u64, Vec<u16>> = FxHashMap::default();
    let mut returned: Vec<Vec<u16>> = vec![Vec::new(); registers.len()];
    let mut pending = Vec::new();
    for (block, body) in ssa.ir.blocks.iter().enumerate() {
        for (position, stmt) in body.stmts.iter().enumerate() {
            match stmt {
                Stmt {
                    kind:
                        StmtKind::Ret {
                            value: Expr::Apply { args, .. },
                            ..
                        },
                    ..
                } => {
                    for (values, arg) in returned.iter_mut().zip(args) {
                        vlk_ir::ir::visit::for_each_expr_read(arg, &mut |value| values.push(value));
                    }
                }
                Stmt {
                    kind: StmtKind::Assign { dest, value, .. },
                    ..
                } => {
                    let mut read = Vec::new();
                    vlk_ir::ir::visit::for_each_expr_read(value, &mut |value| read.push(value));
                    sources.insert(dest.index, read);
                    let frees = pushed
                        && matches!(&ir.blocks[block].stmts[position].kind, StmtKind::Assign {
                            dest,
                            value: Expr::Load { addr, width: 8, .. },
                            ..
                        } if dest.index == vlk_arch::arch::RETURN && at_stack(addr));
                    if !frees {
                        made.insert(dest.index, Made::Own);
                    }
                    if let Some(at) = stmt.at {
                        together.entry(at).or_default().push(dest.index);
                    }
                }
                stmt => {
                    vlk_ir::ir::visit::for_each_read(stmt, |value| pending.push(value));
                    let implicit = ssa.implicit_reads.get(&(block, position));
                    pending.extend(implicit.into_iter().flatten().map(|(_, value)| *value));
                    let itself = matches!(&stmt.kind, StmtKind::Call(Call { target: Some(target), .. })
                        if *target == addr);
                    let written = ssa.implicit_writes.get(&(block, position));
                    if itself {
                        continue;
                    }
                    if let Some(results) = float_call(&ir.blocks[block].stmts[position]) {
                        let defined = ssa.defined((block, position));
                        made.extend(
                            defined
                                .filter(|value| results.contains(&ssa.register_of(*value)))
                                .map(|value| (value, Made::Call)),
                        );
                    } else {
                        made.extend(
                            written
                                .into_iter()
                                .flatten()
                                .filter(|(register, _)| *register == vlk_arch::arch::RETURN)
                                .map(|(_, value)| (*value, Made::Call)),
                        );
                        let by = if matches!(&stmt.kind, StmtKind::Call(_)) {
                            Made::Call
                        } else {
                            Made::Own
                        };
                        vlk_ir::ir::visit::for_each_write(stmt, |value| {
                            made.insert(value, by);
                        });
                    }
                }
            }
        }
    }
    let made_of = |mut pending: Vec<u16>| {
        let mut found = FxHashSet::default();
        while let Some(value) = pending.pop() {
            if found.insert(value) {
                pending.extend(sources.get(&value).into_iter().flatten());
            }
        }
        found
    };
    let used = made_of(pending);
    for values in together.values() {
        let serves =
            |value: &u16| ssa.register_of(*value) < vlk_ir::ir::TEMP_BASE && used.contains(value);
        if values.iter().any(serves) {
            let mut results = values.iter();
            if let Some(result) =
                results.find(|value| ssa.register_of(**value) == vlk_arch::arch::RETURN)
                && let Some(by) = made.get_mut(result)
            {
                *by = Made::Beside;
            }
        }
    }
    let sources_of: Vec<FxHashSet<u16>> = returned.iter().cloned().map(made_of).collect();
    let maker = |(register, mut pending): (usize, Vec<u16>)| {
        let serves_another = |value: u16| {
            let mut others = sources_of.iter().enumerate();
            others.any(|(other, sources)| other != register && sources.contains(&value))
        };
        let mut seen = FxHashSet::default();
        let mut most = Made::Nothing;
        while let Some(value) = pending.pop() {
            if !seen.insert(value) {
                continue;
            }
            if joined.contains(&value) {
                pending.extend(&sources[&value]);
            } else if let Some(by) = made.get(&value)
                && !used.contains(&value)
                && !serves_another(value)
            {
                most = most.max(*by);
            }
        }
        most
    };
    Some(returned.into_iter().enumerate().map(maker).collect())
}

/// Whether the function pushes the integer return register on entry, which
/// only makes room on the stack.
fn pushes_result(blocks: &[Block], sp: u16) -> bool {
    blocks[0]
        .stmts
        .iter()
        .take_while(|stmt| !matches!(&stmt.kind, StmtKind::Call(_)))
        .any(|stmt| {
            matches!(&stmt.kind, StmtKind::Store {
                addr: Expr::Reg { index: base, .. },
                value: Expr::Reg { index, .. },
                width: 8,
                ..
            } if *index == vlk_arch::arch::RETURN && *base == sp)
        })
}

/// What the float return register holds.
#[derive(Clone, Copy, Default, PartialEq)]
enum Held {
    #[default]
    Unknown,
    /// Zero, or what the caller passed: a value of either precision.
    Either,
    Float(Precision),
}

impl Held {
    fn of(precision: Option<Precision>) -> Self {
        precision.map_or(Held::Unknown, Held::Float)
    }

    fn join(self, other: Self) -> Self {
        match (self, other) {
            (Held::Either, held) | (held, Held::Either) => held,
            _ if self == other => self,
            _ => Held::Unknown,
        }
    }
}

#[derive(Clone, Copy, Default, PartialEq)]
struct Written {
    float: bool,
    int: bool,
    float_last: bool,
    /// Some path leaves the float register as the caller passed it.
    entered: bool,
    held: Held,
}

impl Written {
    fn join(self, other: Self) -> Self {
        Written {
            float: self.float && other.float,
            int: self.int && other.int,
            float_last: self.float_last && other.float_last,
            entered: self.entered || other.entered,
            held: self.held.join(other.held),
        }
    }
}

fn returned_precision(
    image: &Image,
    stmt: &Stmt,
    callee_float: &dyn Fn(u64) -> u8,
) -> Option<Precision> {
    match prototypes::called(image, stmt) {
        Some(prototype) => prototype.ret.precision(),
        None => match &stmt.kind {
            StmtKind::Call(Call {
                target: Some(target),
                through: None,
                ..
            }) => match callee_float(*target) {
                4 => Some(Precision::Single),
                8 => Some(Precision::Double),
                _ => None,
            },
            _ => None,
        },
    }
}

fn written_at_returns(
    blocks: &[Block],
    image: &Image,
    slot: u16,
    returned: &dyn Fn(&Stmt) -> Option<Precision>,
) -> Vec<Written> {
    use vlk_ir::ir::cfg;
    // A push of the integer return register on entry, which only aligns
    // the stack: the pop that undoes it gives the register what it had.
    let sp = vlk_arch::arch::stack_pointer(image.isa);
    let at_stack = |addr: &Expr| matches!(addr, Expr::Reg { index, .. } if *index == sp);
    let pushed = pushes_result(blocks, sp);
    let mut analysis = cfg::analysis(
        |state: &mut Written, _, stmt| match &stmt.kind {
            StmtKind::Assign {
                dest,
                value: Expr::Load { addr, width: 8, .. },
                ..
            } if pushed && dest.index == vlk_arch::arch::RETURN && at_stack(addr) => {}
            StmtKind::Assign { dest, .. } if dest.index == vlk_arch::arch::RETURN => {
                state.int = true;
                state.float_last = false;
            }
            StmtKind::Assign { dest, value, .. } if dest.index == slot => {
                state.float = true;
                state.float_last = true;
                state.entered = false;
                state.held = match value {
                    Expr::Const(0, _) => Held::Either,
                    _ => Held::of(written_precision(value, slot)),
                };
            }
            StmtKind::Call(_) => {
                let written = vlk_ir::ir::visit::statement_writes(stmt);
                if written.contains(&slot) {
                    state.float = false;
                    state.float_last = false;
                    state.entered = false;
                    state.held = Held::Unknown;
                }
                if written.contains(&vlk_arch::arch::RETURN) {
                    state.int = true;
                    state.float_last = false;
                }
                if written.contains(&slot)
                    && let Some(precision) = returned(stmt)
                {
                    state.float = true;
                    state.float_last = true;
                    state.held = Held::Float(precision);
                }
            }
            _ => {}
        },
        |known, other| cfg::replace(known, known.join(*other)),
    );
    let passed = Written {
        float: true,
        entered: true,
        held: Held::Either,
        ..Written::default()
    };
    let entries = cfg::forward_on_known_ways(
        &mut analysis,
        blocks,
        &cfg::Cfg::normal(blocks),
        [(0, passed)],
    );
    let mut returns = Vec::new();
    let mut parameter = false;
    cfg::visit(&mut analysis, blocks, &entries, |state, _, stmt| {
        if matches!(&stmt.kind, StmtKind::Ret { .. }) {
            returns.push(*state);
        } else if state.entered {
            // A write of one half of the register reads the other only to keep it.
            let merges = matches!(&stmt.kind, StmtKind::Assign { dest, .. } if dest.index == slot);
            parameter |= stmt.operands().into_iter().any(|operand| {
                super::import_arguments::used_as(operand, slot).is_some()
                    || !merges && vlk_ir::ir::visit::reads_register(operand, slot)
            });
        }
    });
    // Only a parameter is a value on the paths that leave it.
    for state in &mut returns {
        state.float &= parameter || !state.entered;
    }
    returns
}

fn always_left(returns: &[Written]) -> bool {
    !returns.is_empty() && returns.iter().all(|state| state.float)
}

/// The precision of the value left, where the code tells one.
fn precision_left(returns: &[Written]) -> Option<Precision> {
    let holds = |precision| {
        returns
            .iter()
            .any(|state| state.held == Held::Float(precision))
    };
    if holds(Precision::Double) {
        Some(Precision::Double)
    } else {
        holds(Precision::Single).then_some(Precision::Single)
    }
}

/// Whether the code leaves a float in the register `slot` on every path to a return, with
/// its precision where the code tells one. `returned` is the one a call leaves there.
pub(super) fn left_on_every_path(
    blocks: &[Block],
    image: &Image,
    slot: u16,
    returned: &dyn Fn(&Stmt) -> Option<Precision>,
) -> Option<Option<Precision>> {
    if blocks.is_empty() {
        return None;
    }
    let returns = written_at_returns(blocks, image, slot, returned);
    always_left(&returns).then(|| precision_left(&returns))
}

/// Every path to a return writes the float return register, and some path leaves
/// the integer one as it came in or every path writes it first. On `AArch64` an
/// untouched integer register is the first argument, which says nothing. Where a path
/// returns the register as it was passed, or all callers leave alone what it holds, the
/// value another leaves there has to serve nothing else.
pub(super) fn float_result_read(
    blocks: &[Block],
    image: &Image,
    callee_float: &dyn Fn(u64) -> u8,
    read_by_callers: impl FnOnce() -> bool,
    ignored_by_callers: impl FnOnce() -> bool,
    only_float: impl FnOnce(CallResults) -> Option<bool>,
) -> Option<Precision> {
    let Some(slot) = float_return_slot(image) else {
        return None;
    };
    if blocks.is_empty() {
        return None;
    }
    let returns = written_at_returns(blocks, image, slot, &|stmt| {
        returned_precision(image, stmt, callee_float)
    });
    let floats = always_left(&returns);
    let integer_unwritten_or_float_last = returns
        .iter()
        .all(|state| !state.entered && (!state.int || state.float_last));
    // What a caller reads is the function's own where that writes the register.
    let left = || {
        !returns.is_empty()
            && blocks
                .iter()
                .flat_map(|block| &block.stmts)
                .any(|stmt| vlk_ir::ir::visit::statement_writes(stmt).contains(&slot))
            && read_by_callers()
    };
    let returned = floats && {
        let ignored = ignored_by_callers();
        let results = if ignored {
            CallResults::Dropped
        } else {
            CallResults::Returned
        };
        integer_unwritten_or_float_last && !ignored || only_float(results) == Some(true)
    };
    (returned || left()).then(|| precision_left(&returns).unwrap_or(Precision::Double))
}

/// x86 merges a single into the register's other bits, and `AArch64` clears them.
pub(super) fn written_precision(value: &Expr, slot: u16) -> Option<Precision> {
    use vlk_ir::ir::BinOp;
    match value {
        Expr::Apply { op, .. } => op.result_precision(),
        Expr::Load { width: 4, .. } => Some(Precision::Single),
        Expr::Load { width: 8, .. } => Some(Precision::Double),
        Expr::Bin {
            op: op @ (BinOp::And | BinOp::Or),
            lhs,
            rhs,
            ..
        } => {
            let kept = |side: &Expr| match side {
                Expr::Const(..) => true,
                Expr::Bin { lhs, rhs, .. } => {
                    matches!(lhs.as_ref(), Expr::Reg { index, .. } if *index == slot)
                        && matches!(rhs.as_ref(), Expr::Const(..))
                }
                _ => false,
            };
            let found = match (kept(lhs), kept(rhs)) {
                (true, false) => written_precision(rhs, slot),
                (false, true) => written_precision(lhs, slot),
                _ => None,
            };
            // Bits above a single are zero or, on RISC-V, all ones.
            let single = matches!(
                (op, rhs.as_ref()),
                (BinOp::And, Expr::Const(0xffff_ffff, _))
                    | (BinOp::Or, Expr::Const(0xffff_ffff_0000_0000, _))
            );
            found.or(single.then_some(Precision::Single))
        }
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lift;

    /// `sub(a, b)`, which returns the difference of two singles, and `pass(a, b)`, which jumps
    /// to it. Neither writes x0, which their return names too.
    #[test]
    fn a_function_returning_a_float_takes_no_integer_for_it() {
        // fsub s0, s0, s1; ret; b sub
        let words = [0x1e21_3800_u32, 0xd65f_03c0, 0x17ff_fffe];
        let code: Vec<u8> = words.iter().flat_map(|word| word.to_le_bytes()).collect();
        let mut image = Image::from_code(Isa::AArch64, 0, code);
        for (addr, size) in [(0, 8), (8, 4)] {
            let function = vlk_loader::loader::Function {
                addr,
                size: Some(size),
                size_estimated: false,
                name: None,
                aliases: Vec::new(),
                library: None,
                sources: Vec::new(),
            };
            image.functions.insert(addr, function);
        }
        let program = Program::new(image);
        for addr in [0, 8] {
            let summary = super::super::summary::summary(&program, addr);
            let arguments = summary.arguments.expect("known arguments");
            assert_eq!(
                arguments.registers().collect::<Vec<_>>(),
                [32, 34],
                "{addr}"
            );
            assert_eq!(arguments.singles().collect::<Vec<_>>(), [32, 34], "{addr}");
        }
    }

    #[test]
    fn a_float_alone_in_its_register_is_a_single() {
        use vlk_ir::ir::BinOp;
        let low = Expr::reg(50, 64).low(32);
        assert_eq!(written_precision(&low, 32), Some(Precision::Single));
        let boxed = Expr::bin(BinOp::Or, low, Expr::number(0xffff_ffff_0000_0000));
        assert_eq!(written_precision(&boxed, 32), Some(Precision::Single));
        assert_eq!(written_precision(&Expr::reg(50, 64), 32), None);
    }

    /// `runtime.modf` clears bits of its argument in the integer return register and moves
    /// them back, and returns a zero as it got it. `runtime.floor` returns what it does.
    #[test]
    fn the_bits_a_returned_float_is_made_of_are_no_integer_result() {
        let path = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
            .join("tests/fixtures/go_probe_arm64_1_27");
        let program = Program::new(lift::load(&path).unwrap());
        for name in ["runtime.modf", "runtime.floor"] {
            let mut functions = program.image().functions.values();
            let function = functions
                .find(|function| function.name.as_deref() == Some(name))
                .expect(name);
            let summary = super::super::summary::summary(&program, function.addr);
            assert_eq!(summary.float_return, 8, "{name}");
        }
    }

    #[test]
    fn a_float_made_only_to_return_is_the_result_though_the_callers_ignore_it() {
        let words = [
            // str x30, [sp, #-16]!; blr x0; fmov s0, #1.0; ldr x30, [sp], #16; ret
            0xf81f_0ffe_u32,
            0xd63f_0000,
            0x1e2e_1000,
            0xf841_07fe,
            0xd65f_03c0,
            // Its caller: str x30, [sp, #-16]!; bl; mov w0, #1; ldr x30, [sp], #16; ret
            0xf81f_0ffe,
            0x97ff_fffa,
            0x5280_0020,
            0xf841_07fe,
            0xd65f_03c0,
        ];
        let aarch64 = words.iter().flat_map(|word| word.to_le_bytes()).collect();
        let x86_64 = vec![
            // push rax; call rdi; movss xmm0, [rip + 0x25]; add rsp, 8; ret
            0x50, 0xff, 0xd7, 0xf3, 0x0f, 0x10, 0x05, 0x25, 0, 0, 0, 0x48, 0x83, 0xc4, 0x08, 0xc3,
            // Its caller, which then calls a third: push rax; call; call; mov eax, 1;
            // add rsp, 8; ret; nop; nop; nop
            0x50, 0xe8, 0xea, 0xff, 0xff, 0xff, 0xe8, 0x0d, 0, 0, 0, 0xb8, 1, 0, 0, 0, 0x48, 0x83,
            0xc4, 0x08, 0xc3, 0x90, 0x90, 0x90, // mov eax, 2; ret; nop; nop; 1.0f
            0xb8, 2, 0, 0, 0, 0xc3, 0x90, 0x90, 0, 0, 0x80, 0x3f,
        ];
        let divided = vec![
            // mov rax, rdi; cqo; idiv rsi; mov [rcx], rdx; cvtss2sd xmm0, xmm0; ret
            0x48, 0x89, 0xf8, 0x48, 0x99, 0x48, 0xf7, 0xfe, 0x48, 0x89, 0x11, 0xf3, 0x0f, 0x5a,
            0xc0, 0xc3, // Its caller: push rax; call; mov eax, 1; add rsp, 8; ret
            0x50, 0xe8, 0xea, 0xff, 0xff, 0xff, 0xb8, 1, 0, 0, 0, 0x48, 0x83, 0xc4, 0x08, 0xc3,
        ];
        let programs = [
            (Isa::AArch64, aarch64, vec![(0, 0x14), (0x14, 0x14)], 4),
            (
                Isa::X86_64,
                x86_64,
                vec![(0, 0x10), (0x10, 0x15), (0x28, 6)],
                4,
            ),
            (Isa::X86_64, divided, vec![(0, 0x10), (0x10, 0x10)], 8),
        ];
        for (isa, code, functions, bytes) in programs {
            let mut image = Image::from_code(isa, 0, code);
            for (addr, size) in functions {
                let function = vlk_loader::loader::Function {
                    addr,
                    size: Some(size),
                    size_estimated: false,
                    name: None,
                    aliases: Vec::new(),
                    library: None,
                    sources: Vec::new(),
                };
                image.functions.insert(addr, function);
            }
            let program = Program::new(image);
            let summary = super::super::summary::summary(&program, 0);
            assert_eq!(summary.float_return, bytes, "{isa:?}");
        }
    }
}
