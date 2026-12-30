//! The arguments of calls through pointers whose type the debug information
//! declares.

use crate::analysis::word_calls;
use crate::analysis::word_calls::Declared;
use std::collections::BTreeSet;
use vlk_arch::arch::RegisterIndex;

use rustc_hash::FxHashMap;

use vlk_base::target::Isa;
use vlk_ir::ir::frame::{Address, Rules};
use vlk_ir::ir::visit::unmasked;
use vlk_ir::ir::{BinOp, Call, Expr, FunctionIr, Stmt, StmtKind};
use vlk_loader::loader::Image;
use vlk_types::types::{CType, CallKind, Convention};

/// What a register or a word of the stack holds.
#[derive(Clone, PartialEq)]
enum Held {
    /// The address this far from the stack pointer on entry.
    Frame(i64),
    /// An address in the image, or a number.
    Constant(u64),
    Typed(CType),
    /// The address this far into an object of the type, where that is known.
    Within(CType, Option<i64>),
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

    fn store(&mut self, address: Option<Held>, width: u8, value: Option<Held>, word: i64) {
        let Some(Held::Frame(slot)) = address else {
            return;
        };
        let end = slot + i64::from(width);
        self.stack.retain(|at, _| *at + word <= slot || *at >= end);
        if i64::from(width) == word
            && let Some(value) = value
        {
            self.stack.insert(slot, value);
        }
        self.stored.extend(
            (slot..end)
                .step_by(word as usize)
                .filter(|at| at + word <= end),
        );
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
    /// The bytes of an address.
    word: u8,
    /// Whether the types of the functions are asked for, not where their arguments go.
    types_only: bool,
}

impl Pointers<'_> {
    fn entry(&self) -> State {
        let mut state = State {
            // What an i386 callee removes from the stack goes with where its arguments are.
            frame: (!self.types_only || self.ir.isa != Isa::I386).then_some(0),
            registers: FxHashMap::default(),
            stack: FxHashMap::default(),
            stored: BTreeSet::new(),
        };
        if self.types_only {
            let convention = self.ir.declaration.convention;
            for &register in convention.arguments() {
                let ty = crate::conventions::declared::parameter_in(
                    &self.declared.types,
                    convention,
                    register,
                );
                if let Some(ty) = ty.filter(|ty| ty.is_pointer()) {
                    state.registers.insert(register, Held::Typed(ty.clone()));
                }
            }
            return state;
        }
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

    /// `expr` without the masks an address may have.
    fn bare<'a>(&self, expr: &'a Expr) -> &'a Expr {
        unmasked(expr, u32::from(self.word) * 8)
    }

    /// A distance between addresses, whose sums are taken in the bits of one.
    fn distance(&self, value: u64) -> i64 {
        if self.word == 4 {
            i64::from(value as u32 as i32)
        } else {
            value as i64
        }
    }

    fn eval(&self, expr: &Expr, state: &State) -> Option<Held> {
        match self.bare(expr) {
            Expr::Reg { index, .. } if *index == self.rules.sp => state.frame.map(Held::Frame),
            Expr::Reg { index, width } if *width >= self.word * 8 => {
                state.registers.get(index).cloned()
            }
            Expr::Const(value, _) => Some(Held::Constant(*value)),
            Expr::Bin {
                op: op @ (BinOp::Add | BinOp::Sub),
                lhs,
                rhs,
                ..
            } => {
                let (left, right) = (self.eval(lhs, state), self.eval(rhs, state));
                if let (Some(held), Some(Held::Constant(delta))) = (&left, &right) {
                    let delta = self.distance(*delta);
                    let delta = if *op == BinOp::Add {
                        delta
                    } else {
                        delta.wrapping_neg()
                    };
                    if let Some(moved) = self.moved(held, delta) {
                        return Some(moved);
                    }
                }
                if *op == BinOp::Sub {
                    return None;
                }
                // The index of an element is added to the address of an array.
                let of = |held: Option<Held>| self.pointed(held?);
                match (of(left), of(right)) {
                    (Some((ty, _)), None) | (None, Some((ty, _))) => Some(Held::Within(ty, None)),
                    _ => None,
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
            Expr::Load { addr, width, .. } if *width == self.word => self.loaded(addr, state),
            _ => None,
        }
    }

    /// The word at `address`.
    fn moved(&self, held: &Held, delta: i64) -> Option<Held> {
        match held {
            Held::Frame(slot) => Some(Held::Frame(slot.wrapping_add(delta))),
            Held::Constant(value) => {
                let kept = vlk_ir::ir::semantics::mask(u32::from(self.word) * 8);
                Some(Held::Constant(value.wrapping_add_signed(delta) & kept))
            }
            Held::Typed(CType::Pointer(target)) => {
                Some(Held::Within(target.as_ref().clone(), Some(delta)))
            }
            Held::Typed(_) => None,
            Held::Within(ty, offset) => {
                let offset = offset.map(|offset| offset.wrapping_add(delta));
                Some(Held::Within(ty.clone(), offset))
            }
        }
    }

    fn loaded(&self, address: &Expr, state: &State) -> Option<Held> {
        if let Some(Held::Frame(slot)) = self.eval(address, state) {
            // The type a variable is declared with goes before that of what was stored in it.
            let mut locals = self.declared.types.locals.iter().filter(|local| {
                (local.slot..local.slot.saturating_add_unsigned(local.size)).contains(&slot)
            });
            let local = locals.next().filter(|_| locals.next().is_none());
            return local
                .and_then(|local| self.part(&local.ty, Some(slot - local.slot)))
                .or_else(|| state.stack.get(&slot).cloned());
        }
        let (pointed, offset) = self.pointed(self.eval(address, state)?)?;
        self.part(&pointed, offset)
    }

    /// What the address points into, with the offset where it is known.
    fn pointed(&self, address: Held) -> Option<(CType, Option<i64>)> {
        match address {
            Held::Typed(CType::Pointer(target)) => Some((*target, Some(0))),
            Held::Within(ty, offset) => Some((ty, offset)),
            Held::Constant(address) => self.global(address),
            Held::Frame(_) | Held::Typed(_) => None,
        }
    }

    /// The type of the global `address` is in, with how far.
    fn global(&self, address: u64) -> Option<(CType, Option<i64>)> {
        self.declared
            .unit
            .globals
            .iter()
            .find_map(|(start, ty, size)| {
                let offset = address.checked_sub(*start).filter(|offset| offset < size)?;
                Some((ty.clone(), Some(i64::try_from(offset).ok()?)))
            })
    }

    /// The pointer `offset` bytes into an object of type `ty`, or into an
    /// array of them. An unknown offset is a multiple of the element.
    fn part(&self, ty: &CType, offset: Option<i64>) -> Option<Held> {
        match ty {
            CType::Pointer(_) => offset
                .is_none_or(|offset| offset % i64::from(self.word) == 0)
                .then(|| Held::Typed(ty.clone())),
            CType::Array(element) => match element.as_ref() {
                CType::Pointer(_) => self.part(element, offset),
                _ => None,
            },
            CType::Named(name) => {
                let offset = offset?;
                self.member(ty, offset)
                    .or_else(|| self.library_field(name, offset).map(Held::Typed))
                    .filter(|held| matches!(held, Held::Typed(ty) if ty.is_pointer()))
            }
            _ => None,
        }
    }

    /// The pointer `offset` bytes into the structure or union `ty`, unless members of a
    /// union make it one of several.
    fn member(&self, ty: &CType, offset: i64) -> Option<Held> {
        let (_, tag) = ty.record()?.split_once(' ')?;
        let unit = &self.declared.unit;
        let mut pointers = (unit.members.iter().chain(&unit.union_members))
            .filter(|member| member.structure == tag && member.offset == offset)
            .filter(|member| member.ty.is_pointer());
        let first = &pointers.next()?.ty;
        pointers
            .all(|member| member.ty == *first)
            .then(|| Held::Typed(first.clone()))
    }

    /// The type of the word `offset` bytes into the structure a library header declares as
    /// `name`.
    fn library_field(&self, name: &str, offset: i64) -> Option<CType> {
        let offset = u64::try_from(offset).ok()?;
        vlk_prototypes::prototypes::record(name, self.image)?
            .fields
            .iter()
            .find(|field| field.offset == offset && field.width == u64::from(self.word))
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
        let Some(Call {
            target: None,
            through: Some(through),
            kind,
            ..
        }) = call.call()
        else {
            return None;
        };
        let Some(Held::Typed(CType::Pointer(function))) = self.eval(through, state) else {
            return None;
        };
        if self.types_only {
            return matches!(*function, CType::Function { .. })
                .then(|| (*function, self.unnamed, 0));
        }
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
                match (self.eval(value, state)).filter(|_| dest.width >= self.word * 8) {
                    Some(held) => state.registers.insert(dest.index, held),
                    None => state.registers.remove(&dest.index),
                };
            }
            StmtKind::Store {
                addr, value, width, ..
            } => {
                let (address, value) = (self.eval(addr, state), self.eval(value, state));
                state.store(address, *width, value, i64::from(self.word));
            }
            StmtKind::Call(call) => {
                let declared = self.declared(stmt, state);
                if let (Some((_, _, removed)), Some(frame)) = (&declared, &mut state.frame) {
                    *frame += i64::from(*removed);
                }
                let written = vlk_ir::ir::visit::statement_writes(stmt);
                for register in call.convention.clobbered().into_iter().chain(written) {
                    state.registers.remove(&register);
                }
                // The callee may change what the stack holds, but not of what type it is.
                state.stack.retain(|_, held| matches!(held, Held::Typed(_)));
                state.stored.clear();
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

fn calls_through_pointer(ir: &FunctionIr) -> bool {
    let mut stmts = ir.code.blocks.iter().flat_map(|block| &block.stmts);
    stmts.any(|stmt| stmt.call().is_some_and(|call| call.through.is_some()))
}

/// The calls through pointers to declared functions: the block and position of each, and the
/// type of the function.
pub(super) fn declared_functions(
    ir: &FunctionIr,
    image: &Image,
    declared: &Declared,
) -> Vec<(usize, usize, CType)> {
    if !calls_through_pointer(ir) {
        return Vec::new();
    }
    let pointers = Pointers {
        ir,
        image,
        declared,
        rules: Rules::of(ir),
        unnamed: ir.declaration.convention,
        abi: image.float_abi,
        word: vlk_arch::arch::pointer_bytes(ir.isa),
        types_only: true,
    };
    let (sites, _) = pointers.sites();
    let sites = sites.into_iter();
    sites
        .map(|site| (site.block, site.position, site.function))
        .collect()
}

/// Gives each call through a pointer to a declared function its arguments,
/// its result and the bytes the callee removes from the stack, on the targets that pass a
/// 64-bit value as two words.
pub(super) fn place_arguments(ir: &mut FunctionIr, image: &Image, declared: Option<&Declared>) {
    let Some(declared) =
        declared.filter(|_| vlk_arch::arch::register_pairs(ir.isa) && !ir.code.blocks.is_empty())
    else {
        return;
    };
    if !calls_through_pointer(ir) {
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
            word: 4,
            types_only: false,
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
            kind: StmtKind::Call(call),
        } = stmt
        {
            call.undecided = false;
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
