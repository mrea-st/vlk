//! The arguments of calls through pointers whose type the debug information
//! declares, on the targets that pass a 64-bit value as two words.

use crate::analysis::word_calls;
use crate::analysis::word_calls::Declared;
use std::collections::BTreeSet;
use vlk_arch::arch::RegisterIndex;

use rustc_hash::FxHashMap;

use vlk_base::target::Isa;
use vlk_ir::ir::frame::{Address, Rules};
use vlk_ir::ir::visit::low_word;
use vlk_ir::ir::{BinOp, Call, Expr, FunctionIr, Stmt, StmtKind};
use vlk_loader::loader::Image;
use vlk_types::types::{CType, CallKind, Convention};

/// What a register or a word of the stack holds.
#[derive(Clone, PartialEq)]
enum Held {
    /// The address this far from the stack pointer on entry.
    Frame(i64),
    Typed(CType),
}

#[derive(Clone, PartialEq)]
struct State {
    /// The stack pointer, from its value on entry.
    frame: Option<i64>,
    registers: FxHashMap<RegisterIndex, Held>,
    stack: FxHashMap<i64, Held>,
    /// The words of the stack stored since the last call.
    stored: BTreeSet<i64>,
}

impl State {
    fn merge(&mut self, other: &Self) {
        if self.frame != other.frame {
            self.frame = None;
        }
        self.registers
            .retain(|register, held| other.registers.get(register) == Some(held));
        self.stack
            .retain(|slot, held| other.stack.get(slot) == Some(held));
        self.stored.retain(|slot| other.stored.contains(slot));
    }

    fn store(&mut self, address: Option<Held>, width: u8, value: Option<Held>) {
        let Some(Held::Frame(slot)) = address else {
            return;
        };
        let end = slot + i64::from(width);
        self.stack.retain(|at, _| *at + 4 <= slot || *at >= end);
        if width == 4
            && let Some(value) = value
        {
            self.stack.insert(slot, value);
        }
        self.stored
            .extend((slot..end).step_by(4).filter(|word| word + 4 <= end));
    }
}

/// A call whose pointer has a declared type, by its block and position.
struct Site {
    block: usize,
    position: usize,
    function: CType,
    convention: Convention,
}

struct Pointers<'a> {
    ir: &'a FunctionIr,
    image: &'a Image,
    declared: &'a Declared,
    rules: Rules,
    /// The convention of a type that names none. Not every i386 compiler
    /// records one that is not the default.
    unnamed: Convention,
    abi: vlk_base::target::FloatAbi,
}

impl Pointers<'_> {
    fn entry(&self) -> State {
        let mut state = State {
            frame: Some(0),
            registers: FxHashMap::default(),
            stack: FxHashMap::default(),
            stored: BTreeSet::new(),
        };
        let params: Option<Vec<CType>> =
            (!crate::conventions::declared::has_aggregate(&self.declared.types))
                .then(|| {
                    self.declared
                        .types
                        .params
                        .iter()
                        .map(|(_, ty)| ty.clone())
                        .collect()
                })
                .flatten();
        let places = params.and_then(|params| {
            let places = crate::conventions::words::locations(
                self.ir.isa,
                self.ir.declaration.convention,
                super::pairs32::named_float_abi(self.ir, self.declared.types.variadic),
                &params,
                self.ir.declaration.stack_removed,
            )?;
            Some(params.into_iter().zip(places))
        });
        for (ty, (location, _)) in places.into_iter().flatten() {
            match location {
                crate::conventions::words::Location::Register(register) => {
                    state.registers.insert(register, Held::Typed(ty));
                }
                crate::conventions::words::Location::Stack(offset) => {
                    state.stack.insert(offset, Held::Typed(ty));
                }
                crate::conventions::words::Location::Split(..)
                | crate::conventions::words::Location::Float(_)
                | crate::conventions::words::Location::Whole(_) => {}
            }
        }
        state
    }

    fn eval(&self, expr: &Expr, state: &State) -> Option<Held> {
        match low_word(expr) {
            Expr::Reg { index, .. } if *index == self.rules.sp => state.frame.map(Held::Frame),
            Expr::Reg {
                index,
                width: 32 | 64,
            } => state.registers.get(index).cloned(),
            Expr::Bin {
                op: op @ (BinOp::Add | BinOp::Sub),
                lhs,
                rhs,
                ..
            } => {
                let Expr::Const(delta, _) = rhs.as_ref() else {
                    return None;
                };
                // A sum is taken in 32 bits.
                let delta = i64::from(*delta as u32 as i32);
                match self.eval(lhs, state)? {
                    Held::Frame(slot) if *op == BinOp::Add => Some(Held::Frame(slot + delta)),
                    Held::Frame(slot) => Some(Held::Frame(slot - delta)),
                    Held::Typed(_) => None,
                }
            }
            Expr::Bin {
                op: BinOp::And,
                lhs,
                rhs,
                ..
            } => {
                let Held::Frame(slot) = self.eval(lhs, state)? else {
                    return None;
                };
                let Expr::Const(mask, _) = rhs.as_ref() else {
                    return None;
                };
                self.rules
                    .with_bits(BinOp::And, Address::stack(slot), *mask)?
                    .stack()
                    .map(Held::Frame)
            }
            Expr::Load { addr, width: 4, .. } => self.loaded(addr, state),
            _ => None,
        }
    }

    /// The word at `address`.
    fn loaded(&self, address: &Expr, state: &State) -> Option<Held> {
        if let Some(Held::Frame(slot)) = self.eval(address, state) {
            return state.stack.get(&slot).cloned().or_else(|| {
                let mut locals = self.declared.types.locals.iter().filter(|local| {
                    (local.slot..local.slot.saturating_add_unsigned(local.size)).contains(&slot)
                });
                let local = locals.next().filter(|_| locals.next().is_none())?;
                self.part(&local.ty, Some(slot - local.slot))
            });
        }
        if let Expr::Const(address, _) = low_word(address) {
            let (start, ty, _) = self.declared.unit.globals.iter().find(|(start, _, size)| {
                address
                    .checked_sub(*start)
                    .is_some_and(|offset| offset < *size)
            })?;
            return self.part(ty, i64::try_from(address - start).ok());
        }
        let (pointed, offset) = self.pointed(address, state)?;
        self.part(&pointed, offset)
    }

    /// What the address points into, with the offset where it is known.
    fn pointed(&self, address: &Expr, state: &State) -> Option<(CType, Option<i64>)> {
        let address = low_word(address);
        if let Some(Held::Typed(CType::Pointer(target))) = self.eval(address, state) {
            return Some((*target, Some(0)));
        }
        let Expr::Bin {
            op: BinOp::Add,
            lhs,
            rhs,
            ..
        } = address
        else {
            return None;
        };
        if let Expr::Const(delta, _) = rhs.as_ref() {
            let delta = i64::from(*delta as u32 as i32);
            let (target, offset) = self.pointed(lhs, state)?;
            return Some((target, offset.map(|offset| offset + delta)));
        }
        let ((Some((target, _)), None) | (None, Some((target, _)))) =
            (self.pointed(lhs, state), self.pointed(rhs, state))
        else {
            return None;
        };
        Some((target, None))
    }

    /// The pointer `offset` bytes into an object of type `ty`, or into an
    /// array of them. An unknown offset is a multiple of the element.
    fn part(&self, ty: &CType, offset: Option<i64>) -> Option<Held> {
        match ty {
            CType::Pointer(_) => offset
                .is_none_or(|offset| offset % 4 == 0)
                .then(|| Held::Typed(ty.clone())),
            CType::Array(element) => match element.as_ref() {
                CType::Pointer(_) => self.part(element, offset),
                _ => None,
            },
            CType::Named(name) => {
                let offset = offset?;
                let mut members = self
                    .declared
                    .unit
                    .members
                    .iter()
                    .chain(&self.declared.unit.embedded_members);
                let declared = name
                    .strip_prefix("struct ")
                    .and_then(|structure| {
                        members.find(|member| {
                            member.structure == structure.trim() && member.offset == offset
                        })
                    })
                    .map(|member| member.ty.clone());
                declared
                    .or_else(|| self.library_field(name, offset))
                    .filter(CType::is_pointer)
                    .map(Held::Typed)
            }
            _ => None,
        }
    }

    /// The type of the word `offset` bytes into the structure a library header declares as
    /// `name`.
    fn library_field(&self, name: &str, offset: i64) -> Option<CType> {
        let offset = u64::try_from(offset).ok()?;
        vlk_prototypes::prototypes::record(name, self.image)?
            .fields
            .iter()
            .find(|field| field.offset == offset && field.width == 4)
            .map(|field| vlk_prototypes::prototypes::parse_type(&field.c_type))
    }

    /// The words of the stack from the return address on that the function's own
    /// parameters end at.
    fn own_words(&self) -> Option<i64> {
        let types = &self.declared.types;
        let words = crate::conventions::declared::own_words(
            self.image,
            self.ir.declaration.convention,
            types,
        )?;
        Some(words as i64 + 1)
    }

    /// The declared function `call` reaches, with the convention it is
    /// called under and the bytes it removes from the stack.
    fn declared(&self, call: &Stmt, state: &State) -> Option<(CType, Convention, u16)> {
        let StmtKind::Call(Call {
            target: None,
            through: Some(through),
            args: None,
            kind,
            ..
        }) = &call.kind
        else {
            return None;
        };
        let Some(Held::Typed(CType::Pointer(function))) = self.eval(through, state) else {
            return None;
        };
        let CType::Function {
            params,
            ret,
            variadic: false,
            convention,
        } = function.as_ref()
        else {
            return None;
        };
        if *convention != Convention::Cdecl {
            let (_, removed) = crate::conventions::words::declared_places(
                self.ir.isa,
                *convention,
                self.abi,
                params,
                ret,
            )?;
            return Some((*function.clone(), *convention, removed));
        }
        // The caller stores every argument the call takes on the stack. One it ends in may
        // take the function's own where they are.
        let kept = match kind {
            CallKind::Invoke => 0,
            CallKind::Tail if state.frame == Some(0) => self.own_words()?,
            _ => return None,
        };
        let (places, removed) = crate::conventions::words::declared_places(
            self.ir.isa,
            self.unnamed,
            self.abi,
            params,
            ret,
        )?;
        let stored = |offset: i64, pair: bool| {
            let Some(frame) = state.frame else {
                return false;
            };
            kind.stack_offset(self.ir.isa, self.unnamed, offset)
                .is_some_and(|offset| {
                    let given = |offset: i64| {
                        state.stored.contains(&(frame + offset))
                            || (0..kept).contains(&(offset / 4))
                    };
                    given(offset) && (!pair || given(offset + 4))
                })
        };
        places
            .iter()
            .all(|(location, pair)| match location {
                crate::conventions::words::Location::Stack(offset) => stored(*offset, *pair),
                crate::conventions::words::Location::Split(_, offset) => stored(*offset, false),
                crate::conventions::words::Location::Register(_)
                | crate::conventions::words::Location::Float(_)
                | crate::conventions::words::Location::Whole(_) => true,
            })
            .then(|| (*function.clone(), self.unnamed, removed))
    }

    /// Follows `stmt`, and returns the declared function it calls.
    fn step(&self, stmt: &Stmt, state: &mut State) -> Option<(CType, Convention)> {
        match &stmt.kind {
            StmtKind::Assign { dest, value, .. } if dest.index == self.rules.sp => {
                state.frame = match self.eval(value, state) {
                    Some(Held::Frame(frame)) => Some(frame),
                    _ => None,
                };
            }
            StmtKind::Assign { dest, value, .. } => {
                match self.eval(value, state).filter(|_| dest.width >= 32) {
                    Some(held) => state.registers.insert(dest.index, held),
                    None => state.registers.remove(&dest.index),
                };
            }
            StmtKind::Store {
                addr, value, width, ..
            } => {
                let (address, value) = (self.eval(addr, state), self.eval(value, state));
                state.store(address, *width, value);
            }
            StmtKind::Call(Call { convention, .. }) => {
                let declared = self.declared(stmt, state);
                if let (Some((_, _, removed)), Some(frame)) = (&declared, &mut state.frame) {
                    *frame += i64::from(*removed);
                }
                for register in convention.clobbered() {
                    state.registers.remove(&register);
                }
                // The callee may change the words of its arguments.
                for slot in std::mem::take(&mut state.stored) {
                    state.stack.remove(&slot);
                }
                return declared.map(|(function, convention, _)| (function, convention));
            }
            _ => vlk_ir::ir::visit::for_each_write(stmt, |register| {
                state.registers.remove(&register);
            }),
        }
        None
    }

    /// The calls through declared pointers, and whether the stack pointer is
    /// back at its value on entry at every return.
    fn sites(&self) -> (Vec<Site>, bool) {
        let successors = vlk_ir::ir::cfg::Cfg::normal(&self.ir.code.blocks).successors;
        let mut entries: Vec<Option<State>> = vec![None; self.ir.code.blocks.len()];
        entries[0] = Some(self.entry());
        let mut pending = BTreeSet::from([0]);
        while let Some(block) = pending.pop_first() {
            let Some(mut state) = entries[block].clone() else {
                continue;
            };
            for stmt in &self.ir.code.blocks[block].stmts {
                self.step(stmt, &mut state);
            }
            for &next in &successors[block] {
                let merged = match &entries[next] {
                    Some(entry) => {
                        let mut merged = entry.clone();
                        merged.merge(&state);
                        merged
                    }
                    None => state.clone(),
                };
                if entries[next].as_ref() != Some(&merged) {
                    entries[next] = Some(merged);
                    pending.insert(next);
                }
            }
        }
        let mut sites = Vec::new();
        let mut balanced = true;
        for (block, entry) in entries.into_iter().enumerate() {
            let Some(mut state) = entry else { continue };
            for (position, stmt) in self.ir.code.blocks[block].stmts.iter().enumerate() {
                if matches!(&stmt.kind, StmtKind::Ret { .. }) {
                    balanced &= state.frame == Some(0);
                }
                if let Some((function, convention)) = self.step(stmt, &mut state) {
                    sites.push(Site {
                        block,
                        position,
                        function,
                        convention,
                    });
                }
            }
        }
        (sites, balanced)
    }
}

/// Gives each call through a pointer to a declared function its arguments,
/// its result and the bytes the callee removes from the stack.
pub(super) fn place_arguments(ir: &mut FunctionIr, image: &Image, declared: Option<&Declared>) {
    let Some(declared) =
        declared.filter(|_| vlk_arch::arch::register_pairs(ir.isa) && !ir.code.blocks.is_empty())
    else {
        return;
    };
    let through_pointer = |stmt: &Stmt| {
        matches!(
            &stmt.kind,
            StmtKind::Call(Call {
                through: Some(_),
                args: None,
                ..
            })
        )
    };
    if !ir
        .code
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .any(through_pointer)
    {
        return;
    }
    let abi = image.float_abi;
    let under = |unnamed| {
        Pointers {
            ir,
            image,
            declared,
            rules: Rules::of(ir),
            unnamed,
            abi,
        }
        .sites()
    };
    let named = |site: &Site| {
        matches!(&site.function, CType::Function { convention, .. } if *convention == site.convention)
            && site.convention != Convention::Cdecl
    };
    let i386 = ir.isa == Isa::I386;
    let (mut sites, balanced) = under(if i386 {
        Convention::Cdecl
    } else {
        ir.declaration.convention
    });
    if i386 && !balanced && !sites.iter().all(named) {
        let (removed, balanced) = under(Convention::Stdcall);
        if balanced {
            sites = removed;
        } else {
            sites.retain(named);
        }
    }
    let mut added = Vec::new();
    for site in sites {
        let CType::Function { params, ret, .. } = &site.function else {
            continue;
        };
        let stmt = &mut ir.code.blocks[site.block].stmts[site.position];
        let Some(after) = word_calls::declared_call(image, stmt, site.convention, abi, params, ret)
        else {
            continue;
        };
        if let Stmt {
            at: Some(at),
            kind: StmtKind::Call(_),
        } = stmt
        {
            ir.calls.pointer_calls.insert(*at, site.function);
        }
        added.push((site.block, site.position + 1, after));
    }
    for (block, position, after) in added.into_iter().rev() {
        ir.code.blocks[block]
            .stmts
            .splice(position..position, after);
    }
}

#[cfg(test)]
mod tests;
