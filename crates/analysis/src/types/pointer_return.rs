//! The pointer a function returns.

use vlk_arch::arch::RegisterIndex;
use vlk_ir::ir::{FunctionIr, Stmt};
use vlk_prototypes::prototypes::Prototype;
use vlk_types::types::CType;

pub fn apply_pointer_return(ir: &mut FunctionIr) {
    let bits = 8 * vlk_arch::arch::pointer_bytes(ir.isa);
    if ir.code.blocks.iter().flat_map(|block| &block.stmts).any(|stmt| {
        matches!(&stmt.kind, vlk_ir::ir::StmtKind::Ret { value, .. } if !matches!(value,
            vlk_ir::ir::Expr::Reg { index, width }
            if *width == bits
                && ir.declaration.params.iter().any(|param| param.index == *index && param.ty.is_pointer())))
    }) {
        return;
    }
    apply_pointer_return_with(ir, &|_| None);
}

pub(crate) fn apply_pointer_return_with(ir: &mut FunctionIr, callees: CalleePrototypeLookup<'_>) {
    use rustc_hash::FxHashMap;
    use vlk_ir::ir::{Expr, StmtKind};

    /// The type of a pointer, or none for a null one, which has any.
    type Pointer = Option<CType>;

    fn joined(one: Pointer, other: Pointer) -> Option<Pointer> {
        match (one, other) {
            (None, ty) | (ty, None) => Some(ty),
            (Some(one), Some(other)) => (one == other).then_some(Some(one)),
        }
    }

    fn known(value: &Expr, types: &FxHashMap<RegisterIndex, Pointer>, bits: u8) -> Option<Pointer> {
        match value {
            Expr::Const(0, _) => Some(None),
            Expr::Reg { index, width } if *width == bits => types.get(index).cloned(),
            Expr::Select(select) => joined(
                known(&select.then, types, bits)?,
                known(&select.els, types, bits)?,
            ),
            _ => None,
        }
    }

    let bytes = vlk_arch::arch::pointer_bytes(ir.isa);
    let bits = 8 * bytes;
    if ir.declaration.signature.is_some()
        || !matches!(ir.declaration.ret_type, CType::Int { bytes: size, .. } if size == bytes)
        || ir.code.blocks.is_empty()
    {
        return;
    }
    if !vlk_ir::ir::cfg::closed(
        &ir.code.blocks,
        &ir.code.landing_pads,
        vlk_ir::ir::cfg::Closure::Function,
    ) {
        return;
    }
    let mut stmts = ir.code.blocks.iter().flat_map(|block| &block.stmts);
    if !(ir.declaration.params.iter()).any(|param| param.ty.is_pointer())
        && !stmts.any(|stmt| callees(stmt).is_some_and(|callee| callee.ret.is_pointer()))
    {
        return;
    }
    if vlk_ir::ir::cfg::Cfg::normal(&ir.code.blocks)
        .loops()
        .iter()
        .any(Option::is_some)
    {
        return;
    }
    let Some(ssa) = crate::ssa::build(ir) else {
        return;
    };
    let mut types = FxHashMap::default();
    for param in &ir.declaration.params {
        if param.ty.is_pointer()
            && let Some(value) = ssa.entry.get(&param.index)
        {
            let ty = Some(param.ty.clone());
            if types.get(value).is_some_and(|known| *known != ty) {
                return;
            }
            types.insert(*value, ty);
        }
    }
    for (original, renamed) in ir.code.blocks.iter().zip(&ssa.ir.code.blocks) {
        for (stmt, renamed) in original.stmts.iter().zip(&renamed.stmts) {
            let Some(prototype) = callees(stmt) else {
                continue;
            };
            if prototype.ret.is_pointer()
                && let Some(output) =
                    vlk_prototypes::prototypes::scalar_call_output(renamed, &prototype.ret)
                && output.dest.width == bits
            {
                types.insert(output.dest.index, Some(prototype.ret.clone()));
            }
        }
    }
    loop {
        let before = types.len();
        for stmt in ssa.ir.code.blocks.iter().flat_map(|block| &block.stmts) {
            if let StmtKind::Assign {
                dest: vlk_ir::ir::RegRef { index, width },
                value,
                ..
            } = &stmt.kind
                && *width == bits
                && let Some(ty) = known(value, &types, bits)
            {
                types.insert(*index, ty);
            }
        }
        for phi in ssa.phis.iter().flatten() {
            if let Some(ty) = phi
                .args
                .iter()
                .try_fold(None, |ty, arg| joined(ty, types.get(arg)?.clone()))
            {
                types.insert(phi.value, ty);
            }
        }
        if types.len() == before {
            break;
        }
    }
    let mut returned: Pointer = None;
    for stmt in ssa.ir.code.blocks.iter().flat_map(|block| &block.stmts) {
        let StmtKind::Ret { value, .. } = &stmt.kind else {
            continue;
        };
        let Some(ty) = known(value, &types, bits).and_then(|ty| joined(returned.take(), ty)) else {
            return;
        };
        returned = ty;
    }
    if let Some(ty) = returned {
        ir.declaration.ret_type = ty;
    }
}

pub type CalleePrototypeLookup<'a> = &'a dyn Fn(&Stmt) -> Option<&'static Prototype>;
