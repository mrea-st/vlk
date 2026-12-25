use std::collections::BTreeMap;
use vlk_arch::arch::RegisterIndex;

use rustc_hash::{FxHashMap, FxHashSet};
use vlk_base::target::Isa;
use vlk_ir::ir::cfg::{self, Cfg};
use vlk_ir::ir::visit::for_each_write;
use vlk_ir::ir::{BinOp, Block, Call, Expr, Stmt, StmtKind};
use vlk_loader::loader::Image;
use vlk_program::program::{Program, Summary};

use crate::lift::known_registers;

/// What the registers hold: constants, and what was loaded from an entry.
#[derive(Default, Clone)]
struct Held {
    constants: FxHashMap<RegisterIndex, Expr>,
    loaded: FxHashMap<RegisterIndex, u64>,
}

impl Held {
    fn entry(&self, expr: &Expr, entries: &BTreeMap<u64, String>) -> Option<u64> {
        match expr {
            Expr::Reg { index, .. } => self.loaded.get(index).copied(),
            Expr::Bin {
                op: BinOp::And,
                lhs,
                rhs,
                ..
            } if matches!(**rhs, Expr::Const(..)) => self.entry(lhs, entries),
            Expr::Load { addr, .. } => match known_registers::resolve(addr, &self.constants) {
                Expr::Const(entry, _) => entries.contains_key(&entry).then_some(entry),
                _ => None,
            },
            _ => None,
        }
    }

    fn step(&mut self, stmt: &Stmt, entries: &BTreeMap<u64, String>) {
        let assigned = match &stmt.kind {
            StmtKind::Assign { dest, value, .. } => {
                self.entry(value, entries).map(|entry| (dest.index, entry))
            }
            _ => None,
        };
        known_registers::advance(stmt, &mut self.constants);
        for_each_write(stmt, |register| {
            self.loaded.remove(&register);
        });
        self.loaded.extend(assigned);
    }

    fn join(&mut self, other: &Self) -> bool {
        cfg::agree(&mut self.constants, &other.constants)
            | cfg::agree(&mut self.loaded, &other.loaded)
    }
}

fn called_in(blocks: &[Block], entries: &BTreeMap<u64, String>, found: &mut FxHashSet<u64>) {
    let held = cfg::forward(
        &mut cfg::analysis(
            |held: &mut Held, _, stmt| held.step(stmt, entries),
            Held::join,
        ),
        blocks,
        &Cfg::normal(blocks),
        [(0, Held::default())],
    );
    for (block, held) in blocks.iter().zip(held) {
        let mut held = held.unwrap_or_default();
        for stmt in &block.stmts {
            if let StmtKind::Call(Call {
                through: Some(target),
                ..
            })
            | StmtKind::BrIndirect { target, .. } = &stmt.kind
            {
                found.extend(held.entry(target, entries));
            }
            held.step(stmt, entries);
        }
    }
}

/// The `entries` whose addresses the functions of `image` call or jump to.
/// Each is read as the entry of an import, so a call through one shows it.
pub(super) fn called(image: &mut Image, entries: &BTreeMap<u64, String>) -> Vec<u64> {
    let empty = || Image::from_code(Isa::Unsupported, 0, Vec::new());
    let imports = image.imports.clone();
    image
        .imports
        .extend(entries.iter().map(|(entry, name)| (*entry, name.clone())));
    let mut program = Program::new(std::mem::replace(image, empty()));
    let mut found = FxHashSet::default();
    for function in program.image().functions.values() {
        let Some(size) = function.size.filter(|_| !function.is_import_stub()) else {
            continue;
        };
        let Ok(blocks) = crate::lift::lift_unpaired(
            &program,
            function.addr,
            size,
            &FxHashSet::default(),
            &|_| Summary::default(),
        ) else {
            continue;
        };
        called_in(&blocks, entries, &mut found);
    }
    *image = std::mem::replace(program.image_mut(), empty());
    image.imports = imports;
    let mut found: Vec<u64> = found.into_iter().collect();
    found.sort_unstable();
    found
}
