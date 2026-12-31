//! How many words each argument of a call fills on a machine of 32-bit registers, which its
//! value does not tell: the callee finds those after it in the next registers or slots.

use std::collections::{BTreeMap, BTreeSet};

use rustc_hash::FxHashMap;
use vlk_arch::arch::RegisterIndex;
use vlk_ir::ir::semantics::value_width_in;
use vlk_ir::ir::visit::statement_destinations;
use vlk_ir::ir::{Call, Expr, FunctionIr, Stmt, StmtKind};

/// The arguments of the calls at an address that are the words of one value joined.
pub(crate) type Joined = BTreeMap<u64, BTreeSet<usize>>;

/// Whether a call of `after` passes an argument in another number of words than every call of
/// `before` it may be. A parameter that a declaration gives a type has the words of that.
pub(crate) fn differ(before: &FunctionIr, after: &FunctionIr, joined: &Joined) -> bool {
    if !vlk_arch::arch::register_pairs(after.isa) {
        return false;
    }
    let old = calls(before, joined);
    let new = calls(after, &Joined::new());
    new.iter().any(|(call, passed)| {
        let same = |known: &&Passed| known.len() == passed[0].len();
        let Some(known) = old.get(call) else {
            return false;
        };
        passed.iter().any(|passed| {
            let mut alike = known.iter().filter(same).peekable();
            alike.peek().is_some()
                && !alike.any(|known| {
                    let mut pairs = known.iter().zip(passed);
                    pairs.all(|(old, new)| old.is_none() || new.is_none() || old == new)
                })
        })
    })
}

/// Whether each argument fills two words, none where something else tells that.
type Passed = Vec<Option<bool>>;

/// What each call passes, by its address, or that of its callee where it has none.
fn calls(ir: &FunctionIr, joined: &Joined) -> BTreeMap<Option<u64>, Vec<Passed>> {
    let known = widths(ir);
    let mut found: BTreeMap<_, Vec<Passed>> = BTreeMap::new();
    for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
        let Some((call, args)) = stmt
            .call()
            .and_then(|call| Some((call, call.args.as_ref()?)))
        else {
            continue;
        };
        let joined = stmt.at.and_then(|at| joined.get(&at));
        let floats = call.convention.float_arguments();
        let words = args.iter().enumerate().map(|(position, arg)| {
            let float = matches!(arg, Expr::Reg { index, .. } if floats.contains(index));
            if float || declared(ir, stmt, call, position) {
                None
            } else if joined.is_some_and(|joined| joined.contains(&position)) {
                Some(true)
            } else if value_width_in(arg, &known) <= 32 {
                Some(false)
            } else {
                (!of_words(arg, &known)).then_some(true)
            }
        });
        let at = stmt.at.or(call.target);
        found.entry(at).or_default().push(words.collect());
    }
    found
}

/// Whether `value` is computed from words, as an address in the frame or a difference is. Its
/// operation is one of 64 bits also where the result is known to stay in a word.
fn of_words(value: &Expr, known: &FxHashMap<RegisterIndex, u32>) -> bool {
    let word = |value: &Expr| {
        let negative = matches!(value, Expr::Const(value, _) if (i64::from(i32::MIN)..0).contains(&(*value as i64)));
        negative || value_width_in(value, known) <= 32
    };
    matches!(value, Expr::Bin { lhs, rhs, .. } if word(lhs) && word(rhs))
}

/// Whether something but its value gives the argument at `position` a type.
fn declared(ir: &FunctionIr, stmt: &Stmt, call: &Call, position: usize) -> bool {
    let at_call = stmt.at.is_some_and(|at| {
        let doubles = ir.calls.double_arguments.get(&at);
        doubles.is_some_and(|doubles| doubles.contains(&position))
            || ir.calls.pointer_calls.contains_key(&at)
            || ir.calls.pointer_signatures.contains_key(&at)
    });
    let of_callee = call.target.and_then(|target| ir.callee(target));
    at_call
        || of_callee.is_some_and(|callee| {
            let signatures = [&callee.signature, &callee.composite, &callee.method];
            let mut signatures = signatures.into_iter().flatten();
            signatures.any(|known| !known.variadic || position < known.params.len())
                || (callee.named_parameters.as_ref()).is_some_and(|named| position < named.len())
                || callee.wide.contains(&position)
                || callee.arguments.is_some()
                || callee.import_arguments.is_some()
        })
}

/// The registers known to hold no more than 32 bits: those of the machine that are no wider,
/// those of the frame, and the variables that nothing wider is assigned to.
fn widths(ir: &FunctionIr) -> FxHashMap<RegisterIndex, u32> {
    let frame = [
        vlk_arch::arch::stack_pointer(ir.isa),
        vlk_arch::arch::frame_pointer(ir.isa),
    ];
    let machine = vlk_arch::arch::narrow_registers(ir.isa)
        .chain(vlk_arch::arch::word_registers(ir.isa))
        .chain(frame)
        .map(|register| (register, 32));
    let mut known: FxHashMap<RegisterIndex, u32> = machine.collect();
    let stmts = || ir.code.blocks.iter().flat_map(|block| &block.stmts);
    let assigned = stmts().flat_map(statement_destinations);
    known.extend(
        assigned
            .filter(|dest| dest.index >= vlk_ir::ir::VARIABLE_BASE)
            .map(|dest| (dest.index, 32)),
    );
    for param in &ir.declaration.params {
        let narrow =
            param.ty.is_pointer() || param.ty.integer().is_some_and(|(bits, _)| bits <= 32);
        if param.index >= vlk_ir::ir::VARIABLE_BASE && !narrow {
            known.remove(&param.index);
        }
    }
    loop {
        let wide = stmts().find_map(|stmt| {
            let value = match &stmt.kind {
                StmtKind::Assign { value, .. } => Some(value),
                _ => None,
            };
            statement_destinations(stmt)
                .find(|dest| {
                    let bits = value.map_or(64, |value| value_width_in(value, &known));
                    let variable = known.contains_key(&dest.index) && !frame.contains(&dest.index);
                    dest.width > 32 && bits > 32 && variable
                })
                .map(|dest| dest.index)
        });
        match wide {
            Some(register) => known.remove(&register),
            None => return known,
        };
    }
}
