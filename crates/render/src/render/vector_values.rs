use super::int::Printed;
use super::lines::{Body, Code, Line};
use super::stmt::Assignment;
use rustc_hash::{FxHashMap, FxHashSet};
use std::collections::BTreeMap;
use vlk_arch::arch::RegisterIndex;

use vlk_ir::ir::{BinOp, Expr, FunctionIr, Operation, Stmt, StmtKind};
use vlk_types::types::CType;

pub(super) struct Group {
    pub(super) name: String,
    pub(super) fields: [(RegisterIndex, String); 2],
}

#[derive(Clone, Copy)]
enum Use {
    Value,
    Scalar,
    Address,
}

pub(super) fn groups(
    ir: &FunctionIr,
    given: &FxHashMap<RegisterIndex, String>,
    types: &mut BTreeMap<RegisterIndex, CType>,
    reserved: &mut super::names::Names<'_>,
) -> Vec<Group> {
    let origin = |index| {
        ir.code
            .variable_registers
            .get(&index)
            .copied()
            .unwrap_or(index)
    };
    if !types
        .keys()
        .any(|index| vlk_arch::arch::vector_half(ir.isa, origin(*index)) == Some(true))
    {
        return Vec::new();
    }
    let mut separate = FxHashSet::default();
    for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
        match &stmt.kind {
            StmtKind::Assign { value, .. } | StmtKind::Ret { value, .. } => {
                separate_uses(value, Use::Value, &mut separate);
            }
            StmtKind::Store { addr, value, .. } => {
                separate_uses(addr, Use::Address, &mut separate);
                separate_uses(value, Use::Value, &mut separate);
            }
            StmtKind::Brif { lhs, rhs, .. } => {
                separate_uses(lhs, Use::Scalar, &mut separate);
                separate_uses(rhs, Use::Scalar, &mut separate);
            }
            _ => {
                let (writes, reads) = vlk_ir::ir::visit::statement_registers(stmt);
                separate.extend(writes);
                separate.extend(reads);
            }
        }
    }
    let mut used = FxHashSet::default();
    let mut groups = Vec::new();
    for block in &ir.code.blocks {
        for pair in block.stmts.windows(2) {
            let [
                Stmt {
                    kind: StmtKind::Assign { dest: low, .. },
                    at,
                },
                Stmt {
                    kind: StmtKind::Assign { dest: high, .. },
                    at: after,
                },
            ] = pair
            else {
                continue;
            };
            // Two double registers of ARM beside each other may hold values of their own.
            if ir.isa == vlk_base::target::Isa::Arm32 && at != after {
                continue;
            }
            if low.width != 64
                || high.width != 64
                || vlk_arch::arch::vector_half(ir.isa, origin(low.index)) != Some(false)
                || origin(low.index).checked_add(1) != Some(origin(high.index))
            {
                continue;
            }
            let indices = [low.index, high.index];
            if indices.iter().any(|index| {
                used.contains(index)
                    || separate.contains(index)
                    || !types.get(index).is_some_and(|ty| member(ty).is_some())
                    || ir
                        .declaration
                        .params
                        .iter()
                        .any(|param| param.index == *index)
            }) {
                continue;
            }
            // A half that only ever holds a small value, as zero, still is a
            // lane as wide as the other.
            let lane = CType::int(8, false);
            if indices.iter().any(|index| types[index] == lane) {
                for index in &indices {
                    if matches!(types[index].integer(), Some((_, false))) {
                        types.insert(*index, lane.clone());
                    }
                }
            }
            let name = (given.get(&low.index).cloned())
                .unwrap_or_else(|| super::names::vacant_name("vector", reserved));
            let member = |index, half| {
                let lane = member(&types[&index]).expect("candidate types have a lane member");
                (index, format!("{name}.{half}.{lane}"))
            };
            groups.push(Group {
                fields: [member(low.index, "low"), member(high.index, "high")],
                name,
            });
            used.extend(indices);
        }
    }
    groups
}

fn member(ty: &CType) -> Option<&'static str> {
    match ty.integer() {
        Some((8, false)) => Some("u8"),
        Some((8, true)) => Some("s8"),
        Some((16, false)) => Some("u16"),
        Some((16, true)) => Some("s16"),
        Some((32, false)) => Some("u32"),
        Some((32, true)) => Some("s32"),
        Some((64, false)) => Some("u64"),
        Some((64, true)) => Some("s64"),
        _ => ty.precision().map(|precision| match precision {
            vlk_types::types::Precision::Single => "f32",
            vlk_types::types::Precision::Double => "f64",
        }),
    }
}

fn separate_uses(expr: &Expr, usage: Use, separate: &mut FxHashSet<RegisterIndex>) {
    if let Expr::Reg { index, width } = expr {
        if matches!(usage, Use::Address) || (matches!(usage, Use::Scalar) && *width == 64) {
            separate.insert(*index);
        }
        return;
    }
    let extraction = match expr {
        Expr::Bin {
            op: BinOp::And,
            rhs,
            ..
        } => {
            matches!(rhs.as_ref(), Expr::Const(mask, _) if *mask != u64::MAX)
        }
        Expr::Bin {
            op: BinOp::Shl | BinOp::Shr | BinOp::Sar,
            rhs,
            ..
        } => {
            matches!(rhs.as_ref(), Expr::Const(1..=63, _))
        }
        Expr::SignExtend { width, .. } => *width < 64,
        _ => false,
    };
    let usage = match (usage, expr) {
        (Use::Address, _) | (_, Expr::Load { .. }) => Use::Address,
        _ if extraction => Use::Value,
        (
            Use::Value,
            Expr::Bin {
                op: BinOp::And | BinOp::Or | BinOp::Xor | BinOp::Shl | BinOp::Shr,
                ..
            }
            | Expr::SignExtend { .. }
            | Expr::Apply {
                op: Operation::Lanes(..),
                ..
            },
        ) => Use::Value,
        _ => Use::Scalar,
    };
    for child in vlk_ir::ir::visit::children(expr) {
        separate_uses(child, usage, separate);
    }
}

/// The conversion of a vector's halves to the whole.
pub(super) const WHOLE: &str = "(struct vlk_vector)";

/// Writes of both halves of a vector, one after the other, as one of the whole.
pub(super) fn whole_writes(body: &mut Body, groups: &[Group]) {
    let mut position = 0;
    while let Some([first, second]) = body.lines.get(position..position + 2) {
        let whole = (first.depth == second.depth)
            .then(|| {
                groups
                    .iter()
                    .find_map(|group| whole_write(first, second, group))
            })
            .flatten();
        if let Some(whole) = whole {
            let origin = first.origin.filter(|_| first.origin == second.origin);
            let line = &mut body.lines[position];
            line.code = whole.into();
            line.origin = origin;
            body.lines.remove(position + 1);
        }
        position += 1;
    }
}

fn whole_write(first: &Line, second: &Line, group: &Group) -> Option<Assignment> {
    let written = |line: &Line, field: &str| match &line.code {
        Code::Assignment(assignment, comment)
            if assignment.target == field
                && assignment.operator.is_none()
                && comment.is_empty()
                && !super::variables::mentions(&assignment.value.text, &group.name) =>
        {
            Some(assignment.value.text.clone())
        }
        _ => None,
    };
    let [(.., low), (.., high)] = &group.fields;
    let (low_value, high_value) = (written(first, low)?, written(second, high)?);
    let (low, high) = (&low[group.name.len()..], &high[group.name.len()..]);
    Some(Assignment::plain(
        group.name.clone(),
        Printed::opaque(
            format!("{WHOLE}{{ {low} = {low_value}, {high} = {high_value} }}"),
            12,
        ),
    ))
}

#[cfg(test)]
mod tests {
    use super::*;
    use vlk_base::target::Isa;
    use vlk_ir::ir::RegRef;

    #[test]
    fn combined_writes_keep_only_a_shared_instruction_origin() {
        let groups = [Group {
            name: "vector".into(),
            fields: [
                (18, "vector.low.u64".into()),
                (19, "vector.high.u64".into()),
            ],
        }];
        for (high, at) in [(Some(0x10), Some(0x10)), (Some(0x20), None), (None, None)] {
            let mut body = Body::default();
            let write = |half: &str, value: &str| {
                Assignment::plain(
                    format!("vector.{half}.u64"),
                    Printed::opaque(value.to_owned(), 13),
                )
            };
            body.line(1, write("low", "1"), Some(0x10));
            body.line(1, write("high", "2"), high);
            whole_writes(&mut body, &groups);
            assert_eq!(
                body.text(),
                "    vector = (struct vlk_vector){ .low.u64 = 1, .high.u64 = 2 };\n"
            );
            assert_eq!(body.lines[0].origin, at);
        }
    }

    #[test]
    fn independent_half_arithmetic_keeps_scalar_storage() {
        let ir = FunctionIr::single_block(
            Isa::X86_64,
            vec![
                Stmt::assign(RegRef::new(18, 64), Expr::number(1)),
                Stmt::assign(RegRef::new(19, 64), Expr::number(2)),
                Stmt::ret(Expr::bin(BinOp::Add, Expr::reg(18, 64), Expr::reg(19, 64))),
            ],
        );
        let mut types = [(18, CType::U64), (19, CType::U64)].into();
        assert!(
            groups(
                &ir,
                &FxHashMap::default(),
                &mut types,
                &mut crate::render::names::Names::default()
            )
            .is_empty()
        );
    }

    #[test]
    fn a_zero_half_is_a_lane_as_wide_as_the_other() {
        let assign = |index, value| Stmt::assign(vlk_ir::ir::RegRef::new(index, 64), value);
        let ir = FunctionIr::single_block(
            Isa::X86_64,
            vec![
                assign(18, Expr::number(0)),
                assign(19, Expr::number(1 << 40)),
            ],
        );
        let mut types = [(18, CType::int(1, false)), (19, CType::U64)].into();
        let groups = groups(
            &ir,
            &FxHashMap::default(),
            &mut types,
            &mut crate::render::names::Names::default(),
        );
        assert_eq!(groups[0].fields[0].1, "vector.low.u64");
        assert_eq!(types[&18], CType::U64);
    }
}
