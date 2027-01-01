//! What the calls through pointers pass. Those through one variable reach functions of one
//! type, wherever in the program they are, as do those of a function through one parameter of
//! it or one member of what that points to.

use std::cell::LazyCell;
use std::collections::BTreeMap;
use std::sync::Arc;

use rustc_hash::{FxHashMap, FxHashSet};
use vlk_arch::arch::RegisterIndex;
use vlk_base::target::Isa;
use vlk_ir::ir::visit::{for_each_expr_read, for_each_write, low_word};
use vlk_ir::ir::{Block, Expr, Stmt, StmtKind};
use vlk_loader::loader::Image;
use vlk_loader::loader::discover::Reference;
use vlk_program::program::{EntryReads, IntegersShown, PointerCall, Program};
use vlk_types::types::Convention;

use super::counts::{self, Count};
use super::{
    Register, Site, argument_registers, arguments, drop_lift, float_given, float_registers, given,
    handing, is_target, landing_pads, last_set, lifted, may_pass, parameters_of, passed_by_each,
    reads_of, sites_of, through_pointer,
};
use crate::analysis::call_arguments::pass_on_stack;
use crate::analysis::indirect::{self, Pointer};
use crate::registers::RegisterSet;

/// The calls through pointers in a function, by the address of each.
struct Calls {
    /// What each shows, once for every way its code is laid out.
    sites: BTreeMap<u64, Vec<Site>>,
    pointers: FxHashMap<u64, Pointer>,
    /// What those through each pointer show together.
    shown: BTreeMap<Pointer, IntegersShown>,
}

impl Calls {
    fn of(program: &Program, address: u64, blocks: &[Block]) -> Option<Self> {
        let image = program.image();
        let convention = crate::lift::convention_of(program, address);
        if image.go_code(address) || convention.arguments().is_empty() {
            return None;
        }
        // Each call stands for a callee of its own, at an address no code has.
        let mut calls = FxHashMap::default();
        let mut holders: FxHashMap<u64, Holders> = FxHashMap::default();
        for (block, body) in blocks.iter().enumerate() {
            for (position, stmt) in body.stmts.iter().enumerate() {
                if let Some(through) = through_pointer(image, convention, stmt)
                    && let Some(at) = stmt.at
                {
                    calls.insert((block, position), !at);
                    let holders = holders.entry(!at).or_default();
                    holders.add(through);
                    holders.loaded(&body.stmts[..position], stmt);
                }
            }
        }
        if calls.is_empty() {
            return None;
        }
        let registers = argument_registers(image, convention);
        let read = LazyCell::new(|| reads_of(program, address, blocks));
        let leaves = |stmt: &_| given::left(program, stmt);
        let targets: FxHashSet<u64> = calls.values().copied().collect();
        let pointers: FxHashMap<u64, Pointer> = indirect::pointers(program, blocks)
            .into_iter()
            .filter_map(|(at, pointer)| Some((!calls.get(&at)?, pointer)))
            .collect();
        let mut sites: BTreeMap<u64, Vec<Site>> = BTreeMap::new();
        let variadic = || super::declared_named(program, address).is_some();
        for site in sites_of(
            image,
            blocks,
            convention,
            &|target| targets.contains(&target),
            &calls,
            &leaves,
            &variadic,
        ) {
            let mut site = handing(site, &registers, |register| {
                read.parameters.contains(register)
            });
            let holders = &holders[&site.target];
            let integers = site.integers.len();
            let states = site.integers.iter_mut().chain(&mut site.floats);
            for (position, (register, state)) in registers.iter().zip(states).enumerate() {
                if holders.hold(*register, position) {
                    *state = Register::Held;
                    if position < integers {
                        site.values.drop(position);
                    }
                } else if (1..integers).contains(&position) && holders.before.contains(register) {
                    site.values.computed |= 1 << position;
                }
            }
            let pointer = pointers.get(&!site.target);
            let led = pointer.is_some_and(|pointer| pointer.parameter() == Some(registers[0]));
            site.values.led = u16::from(led);
            // A function called through a pointer seldom takes nothing.
            site.values.dropped = 0;
            sites.entry(!site.target).or_default().push(site);
        }
        let mut through: BTreeMap<&Pointer, Vec<&Site>> = BTreeMap::new();
        for (at, sites) in &sites {
            if let Some(pointer) = pointers.get(at) {
                through.entry(pointer).or_default().extend(sites);
            }
        }
        let shown = (through.into_iter())
            .map(|(pointer, sites)| (pointer.clone(), counts::shown(sites)))
            .collect();
        Some(Self {
            sites,
            pointers,
            shown,
        })
    }

    /// Adds what the other functions of the program show of the variables this one, at
    /// `address`, calls through.
    fn join(&mut self, program: &Program, address: u64) {
        for (pointer, shown) in &mut self.shown {
            let Some(variable) = pointer.variable() else {
                continue;
            };
            let functions = reaching(program, variable);
            let others = (program.facts().others_calls)
                .get_or(variable, || Self::of_others(program, variable, functions));
            let own = functions.binary_search(&address);
            *shown = shown.with(others[own.unwrap_or(functions.len())]);
        }
    }

    /// What the calls through `variable` show in all of `functions` but each in turn, and last
    /// in all of them.
    fn of_others(program: &Program, variable: u64, functions: &[u64]) -> Arc<[IntegersShown]> {
        let shown = functions.iter().map(|function| {
            let calls = program.facts().variable_calls.get_or(*function, || {
                let blocks = lifted(program, *function);
                let calls = blocks.and_then(|blocks| Self::of(program, *function, &blocks));
                drop_lift(program, *function);
                let shown = calls.into_iter().flat_map(|calls| calls.shown);
                shown
                    .filter_map(|(pointer, shown)| Some((pointer.variable()?, shown)))
                    .collect()
            });
            (calls.iter().filter(|(held, _)| *held == variable))
                .fold(IntegersShown::default(), |shown, (_, calls)| {
                    shown.with(*calls)
                })
        });
        let shown: Vec<IntegersShown> = shown.collect();
        let mut others = Vec::with_capacity(shown.len() + 1);
        let mut before = IntegersShown::default();
        for own in &shown {
            others.push(before);
            before = before.with(*own);
        }
        others.push(before);
        let mut after = IntegersShown::default();
        for (others, own) in others.iter_mut().zip(&shown).rev() {
            *others = others.with(after);
            after = after.with(*own);
        }
        others.into()
    }
}

/// The registers that lead a call to where it goes.
#[derive(Default)]
struct Holders {
    /// Those with the address of the code.
    code: FxHashSet<RegisterIndex>,
    /// Those the address is loaded through.
    table: FxHashSet<RegisterIndex>,
    /// Those that either was made from.
    before: FxHashSet<RegisterIndex>,
}

impl Holders {
    fn add(&mut self, through: &Expr) {
        let of = match through {
            Expr::Load { .. } => &mut self.table,
            _ => &mut self.code,
        };
        crate::analysis::call_arguments::collect_used_by_target(through, of);
    }

    /// Adds the registers that `before`, the statements up to the call `stmt`, load the address
    /// to, where the call names what it loads.
    fn loaded(&mut self, before: &[Stmt], stmt: &Stmt) {
        let Some(call) = stmt.call() else { return };
        let since = before.iter().rev();
        let mut written = RegisterSet::default();
        let mut trail: FxHashSet<RegisterIndex> = self.code.union(&self.table).copied().collect();
        for stmt in since.take_while(|stmt| stmt.call().is_none()) {
            if let StmtKind::Assign { dest, value } = &stmt.kind
                && !written.contains(dest.index)
            {
                let mut changed = false;
                for_each_expr_read(value, &mut |register| changed |= written.contains(register));
                if is_target(dest.index, value, changed, call) {
                    self.code.insert(dest.index);
                }
                // The call may go through a copy of the register.
                if self.code.contains(&dest.index)
                    && let Expr::Reg { index, .. } = low_word(value)
                    && !written.contains(*index)
                {
                    self.code.insert(*index);
                }
            }
            for_each_write(stmt, |register| {
                written.insert(register);
            });
            if let StmtKind::Assign { dest, value } = &stmt.kind
                && trail.remove(&dest.index)
            {
                for_each_expr_read(value, &mut |register| {
                    trail.insert(register);
                    if !written.contains(register) {
                        self.before.insert(register);
                    }
                });
            }
        }
    }

    /// Whether `register`, the argument register at `position`, holds no argument for it. A
    /// function is often given the structure it was found in, as the first.
    fn hold(&self, register: RegisterIndex, position: usize) -> bool {
        self.code.contains(&register) || position != 0 && self.table.contains(&register)
    }
}

/// What the code of the function at `address` shows of its calls through pointers.
pub(super) fn of(program: &Program, address: u64) -> Arc<FxHashMap<u64, PointerCall>> {
    let calls = &program.facts().pointer_calls;
    calls.get_or(address, || Arc::new(find(program, address)))
}

fn find(program: &Program, address: u64) -> FxHashMap<u64, PointerCall> {
    let mut found = FxHashMap::default();
    let Some(blocks) = lifted(program, address) else {
        return found;
    };
    let Some(mut calls) = Calls::of(program, address, &blocks) else {
        return found;
    };
    calls.join(program, address);
    let image = program.image();
    let convention = crate::lift::convention_of(program, address);
    let stmts = blocks.iter().flat_map(|block| &block.stmts);
    let messages: FxHashMap<u64, (usize, bool)> = stmts
        .filter_map(|stmt| {
            let call = stmt.call()?;
            let arguments = crate::lift::messages::arguments(image, call.message?)?;
            let further = crate::lift::messages::with_format(image, call).is_some();
            Some((stmt.at?, (arguments, further)))
        })
        .collect();
    let read = || reads_of(program, address, &blocks);
    let known = LazyCell::new(|| parameters_of(program, address, read()));
    let stacked = LazyCell::new(|| -> FxHashSet<u64> {
        let big_endian = image.abi(convention).big_endian;
        let pads = landing_pads(image, &blocks);
        let calls = pass_on_stack(image.isa, big_endian, convention, &pads, &blocks);
        let at = |(block, position): (usize, usize)| blocks[block].stmts[position].at;
        calls.into_iter().filter_map(at).collect()
    });
    for (at, sites) in &calls.sites {
        let shown = calls.pointers.get(at).map(|pointer| calls.shown[pointer]);
        let shown = shown.unwrap_or_else(|| counts::shown(sites));
        let mut sites = sites.clone();
        let (mut open, mut handed) = (false, false);
        for site in &mut sites {
            if site.full {
                site.integers.fill(Register::Set);
                continue;
            }
            let mut count = counts::count(site, shown, true);
            let next = site.integers.get(count.known);
            if matches!(next, Some(Register::Entered | Register::Handed)) {
                let read = read();
                let further = (count.known < shown.empty)
                    .then(|| further_in_place(site, count.known, convention, &read));
                if let Some(known) = further.flatten() {
                    count = Count { known, open: true };
                } else {
                    hand_on(site, count.known, convention, &known, &read.parameters);
                    count = counts::count(site, shown, true);
                }
            }
            count = counts::with_unused(site, count, shown);
            // Those on the stack come after every register.
            let more = count.known == site.integers.len() && stacked.contains(at);
            handed |= !more
                && site.integers[..count.known]
                    .iter()
                    .any(|state| matches!(state, Register::Handed | Register::Entered));
            site.settle(count.known);
            open |= count.open;
        }
        let integers = sites.iter().filter_map(|site| last_set(&site.integers));
        let call = PointerCall {
            integers: integers.max().unwrap_or(0),
            open,
            handed,
            ..floats(image, convention, &sites)
        };
        let call = match messages.get(at) {
            Some((arguments, true)) => PointerCall {
                integers: call.integers.max(*arguments),
                undecided: true,
                ..call
            },
            Some((arguments, false)) => of_message(call, *arguments, &sites, image, convention),
            None => call,
        };
        found.insert(*at, call);
    }
    found
}

/// `call`, which shows `sites`, with what a message passes whose selector gives it
/// `arguments`: where the registers the code sets hold fewer, those that follow them hold the
/// rest. A structure may take several.
fn of_message(
    call: PointerCall,
    arguments: usize,
    sites: &[Site],
    image: &Image,
    convention: Convention,
) -> PointerCall {
    let set = sites.iter().filter_map(|site| last_set(&site.floats)).max();
    let mut floats = set.unwrap_or(0);
    let mut integers = call.integers.max(2);
    let missing = arguments.saturating_sub(integers + floats);
    let passed =
        |state: Option<&Register>| !matches!(state, None | Some(Register::Lost | Register::Held));
    let may_pass = |floats: usize| sites.iter().any(|site| passed(site.floats.get(floats)));
    if missing > 0 && may_pass(floats) {
        let sure = |site: &Site| {
            let more = site.integers.get(integers..integers + missing);
            more.is_some_and(|more| !more.iter().any(|state| passed(Some(state))))
        };
        if !sites.iter().all(sure) {
            return PointerCall { integers, ..call };
        }
        floats += missing;
    } else {
        integers += missing;
    }
    integers = integers.min(convention.arguments().len());
    let float_registers = float_registers(image, convention);
    let registers = convention.arguments()[..integers].iter();
    let registers = registers.chain(float_registers.iter().take(floats));
    PointerCall {
        registers: (floats > 0).then(|| registers.copied().collect()),
        undecided: false,
        given: false,
        integers,
        open: false,
        handed: call.handed,
    }
}

/// How many arguments the call at `site` lists that passes at least `passed`, where registers
/// after those still hold further arguments of the function: the callee may take any of them.
/// Where the function saves them all for a list, none of them is listed; where it saves some,
/// it hands on those too that it uses for nothing else.
fn further_in_place(
    site: &Site,
    passed: usize,
    convention: Convention,
    read: &EntryReads,
) -> Option<usize> {
    let registers = convention.arguments();
    let named = (registers.iter()).position(|register| read.further.contains(register))?;
    let from = named.max(passed);
    let in_place = site.integers[passed..]
        .iter()
        .take_while(|state| matches!(state, Register::Entered | Register::Handed));
    let end = passed + in_place.count();
    if end <= from {
        return None;
    }
    let every = read.saved.len() == read.further.len();
    let used = site.values.computed | site.values.elsewhere;
    let saved = (from..end)
        .take_while(|&position| used >> position & 1 == 0)
        .take_while(|&position| read.saved.contains(&registers[position]));
    Some(from + if every { 0 } else { saved.count() })
}

/// Tells the registers of `site` past the first `passed` apart that still hold what the
/// function was entered with, by whether `known` has them as parameters and `read` as ones it reads.
fn hand_on(
    site: &mut Site,
    passed: usize,
    convention: Convention,
    (known, left): &(FxHashMap<RegisterIndex, bool>, FxHashSet<RegisterIndex>),
    read: &FxHashSet<RegisterIndex>,
) {
    let registers = convention.arguments().iter().zip(&mut site.integers);
    let first = convention.arguments()[0];
    let mut handed = known.get(&first) == Some(&true) || read.contains(&first);
    for (position, (register, state)) in registers.enumerate() {
        if position < passed || !matches!(state, Register::Entered | Register::Handed) {
            continue;
        }
        match known.get(register) {
            Some(true) => {
                *state = Register::Handed;
                let unused = !read.contains(register) && !left.contains(register);
                site.unused |= u16::from(unused) << position;
            }
            Some(false) => *state = Register::Lost,
            // A function that takes nothing in the first takes nothing in a later one.
            None if position != 0 && !handed => *state = Register::Lost,
            None => {}
        }
        handed |= *state == Register::Handed;
    }
}

/// The floats a call passes that shows `sites`, and with them its integers.
fn floats(image: &Image, convention: Convention, sites: &[Site]) -> PointerCall {
    let none = PointerCall {
        registers: None,
        undecided: false,
        given: false,
        integers: 0,
        open: false,
        handed: false,
    };
    let floats = float_registers(image, convention);
    if floats.is_empty() || vlk_arch::arch::pointer_bits(image.isa) != 64 {
        return none;
    }
    let set = sites.iter().any(|site| last_set(&site.floats).is_some());
    let site = &sites[0];
    if !set || sites.iter().any(|site| site.full) {
        let mut states = sites.iter().flat_map(|site| &site.floats);
        return PointerCall {
            undecided: set || states.any(|state| state.in_place()),
            given: float_given(site, sites, None, convention).is_some(),
            ..none
        };
    }
    let Some(mut shown) = arguments(sites, convention, floats) else {
        return PointerCall {
            undecided: true,
            ..none
        };
    };
    let own = &passed_by_each(sites, &mut shown, convention, floats)[0];
    let more = may_pass(
        site,
        sites,
        Some(&shown),
        Some(own),
        false,
        convention,
        floats,
    );
    let undecided = more.is_some();
    let more = more.into_iter().flat_map(|more| more.handed);
    let mut registers: Vec<RegisterIndex> = own.registers().chain(more).collect();
    registers.sort_by_key(|register| floats.contains(register));
    PointerCall {
        registers: Some(registers),
        undecided,
        ..none
    }
}

/// The functions whose code reaches the variable at `address`, in order.
fn reaching(program: &Program, address: u64) -> &[u64] {
    let functions = program.facts().reaching.get_or_init(|| {
        let image = program.image();
        let bytes = u64::from(vlk_arch::arch::pointer_bytes(image.isa));
        let mut found: FxHashMap<u64, Vec<u64>> = FxHashMap::default();
        for function in image.functions.values() {
            let Some(code) = (function.size).and_then(|size| image.bytes_from(function.addr, size))
            else {
                continue;
            };
            for_each_address(image, code, function.addr, &mut |address| {
                let variable = address.is_multiple_of(bytes)
                    && (image.section_at(address)).is_some_and(|section| !section.fixed());
                if variable {
                    let functions = found.entry(address).or_default();
                    if functions.last() != Some(&function.addr) {
                        functions.push(function.addr);
                    }
                }
            });
        }
        found
    });
    functions.get(&address).map_or(&[], Vec::as_slice)
}

/// Gives `found` each address that `code`, which begins at `start`, forms or reaches.
fn for_each_address(image: &Image, code: &[u8], start: u64, found: &mut dyn FnMut(u64)) {
    if image.isa == Isa::Arm32 {
        // The code loads addresses from words between its instructions.
        let words = (start.next_multiple_of(4)..start + code.len() as u64).step_by(4);
        words
            .filter_map(|at| image.read_vaddr(at, 4))
            .for_each(|word| found(image.value(word)));
    } else if let Some(scan) = crate::lift::scan(image.isa) {
        scan.references(code, start, &mut |reference| {
            if let Reference::Data(address) = reference {
                found(address);
            }
        });
    }
}
