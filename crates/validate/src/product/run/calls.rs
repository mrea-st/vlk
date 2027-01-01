//! What both sides do at a call.

use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;
use vlk_arch::arch::RegisterIndex;

use vlk_ir::ir::memory::{CallReach, call_reach, sp_offset};
use vlk_ir::ir::{Call, Expr, RegRef, Stmt, StmtKind};
use vlk_smt::smt::term::{Sort, Term};

use super::{Execution, UNRELATED_STACK, stack_origin};
use crate::product::side::{Kept, Layer, Side, Writes};
use crate::product::{Assumption, entry, poison, slots, walk};
use crate::{BITS, MEMORY, Script};

type Input = (Expr, Expr, u32);

/// The values two calls of one kind hand their callees, original side first, each with
/// the low bits the callee reads; and the registers whose values are compared so, as
/// an argument one side names and the other reads where the convention passes it.
/// An error for arguments that do not pair so: a different number named on each side,
/// or more named than travel in registers one each, unless those are the registers
/// themselves and what follows is loaded from the stack. A call may also list more than it did
/// before, where that is what the callee finds next on the stack: once every register is used,
/// or under a convention that leaves the others unused.
fn call_inputs(
    old: &Stmt,
    new: &Stmt,
    (sp, pointer_bits, big_endian): (RegisterIndex, u32, bool),
    singles: &BTreeMap<u64, BTreeSet<(usize, RegisterIndex)>>,
) -> Result<(Vec<Input>, Vec<RegisterIndex>), &'static str> {
    let (
        Some(Call {
            target,
            through: old_through,
            args: old_args,
            closure: old_closure,
            convention,
            ..
        }),
        Some(Call {
            through: new_through,
            args: new_args,
            closure: new_closure,
            ..
        }),
    ) = (old.call(), new.call())
    else {
        return Ok((Vec::new(), Vec::new()));
    };
    let mut inputs: Vec<Input> = old_through
        .iter()
        .zip(new_through)
        .map(|(old, new)| (old.clone(), new.clone(), 64))
        .collect();
    let mut new_args = new_args.clone();
    match (old_closure, new_closure) {
        (None, None) => {}
        (Some(old), Some(new)) => inputs.push((old.clone(), new.clone(), 64)),
        // The original reads the register unnamed.
        (None, Some(new)) => {
            let Some(register) = convention.closure() else {
                return Err("a call passes a closure in no register");
            };
            inputs.push((Expr::reg(register, 64), new.clone(), 64));
        }
        // Once the arguments are known, the closure is listed among them.
        (Some(old), None) => {
            let listed = new_args.as_mut().and_then(|args| {
                let position = args.iter().rposition(|arg| arg == old)?;
                Some(args.remove(position))
            });
            let Some(new) = listed else {
                return Err("a call passes its closure no more");
            };
            inputs.push((old.clone(), new, 64));
        }
    }
    // Once a call is known to pass the address of a result in memory, that comes last, from
    // the register the original reads unnamed.
    let address = convention.indirect_result().filter(|register| {
        let address = Expr::reg(*register, 64);
        let lists =
            |args: &Option<Vec<Expr>>| args.as_deref().and_then(<[_]>::last) == Some(&address);
        let longer = (old_args.iter().zip(&new_args)).all(|(old, new)| old.len() < new.len());
        longer && !lists(old_args) && lists(&new_args)
    });
    if let Some(register) = address {
        new_args.as_mut().and_then(Vec::pop);
        inputs.push((Expr::reg(register, 64), Expr::reg(register, 64), 64));
    }
    let mut paired: Vec<RegisterIndex> = address.into_iter().collect();
    let named = match (old_args, &new_args) {
        (Some(old), Some(new)) if old.len() == new.len() => {
            let singles = target.and_then(|target| singles.get(&target));
            inputs.extend(
                old.iter()
                    .zip(new)
                    .enumerate()
                    .map(|(position, (old, new))| {
                        let single = matches!(old, Expr::Reg { index, width: 64 }
                    if singles.is_some_and(|singles| singles.contains(&(position, *index))));
                        (old.clone(), new.clone(), if single { 32 } else { 64 })
                    }),
            );
            return Ok((inputs, paired));
        }
        (None, None) => return Ok((inputs, paired)),
        (Some(listed), Some(all)) if listed.len() < all.len() && convention.further_on_stack() => {
            let Some(words) = further_words(listed.len(), all, old, (sp, pointer_bits, big_endian))
            else {
                return Err("a call lists further arguments that are no words of the stack");
            };
            inputs
                .extend((listed.iter().zip(all)).map(|(old, new)| (old.clone(), new.clone(), 64)));
            inputs.extend(words);
            return Ok((inputs, paired));
        }
        (Some(listed), Some(all))
            if let Some(words) =
                words_past_registers(listed, all, old, (sp, pointer_bits, big_endian)) =>
        {
            inputs
                .extend((listed.iter().zip(all)).map(|(old, new)| (old.clone(), new.clone(), 64)));
            inputs.extend(words);
            return Ok((inputs, paired));
        }
        (Some(_), Some(_)) => return Err("a call names another number of arguments"),
        (None, Some(named)) if convention.further_on_stack() => {
            let is_word = |arg: &Expr| matches!(arg, Expr::Load { .. });
            let in_registers = named.iter().position(is_word).unwrap_or(named.len());
            match further_words(in_registers, named, old, (sp, pointer_bits, big_endian)) {
                Some(words) => {
                    inputs.extend(words);
                    &named[..in_registers]
                }
                None => named,
            }
        }
        (Some(named), None) | (None, Some(named)) => named,
    };
    let registers = convention.arguments();
    if named.len() > convention.register_arguments() {
        let unnaming = if old_args.is_some() { new } else { old };
        let Some(words) = stack_words(named, unnaming, (sp, pointer_bits, big_endian)) else {
            return Err("a call names arguments on one side only, past those in registers");
        };
        inputs.extend(words.into_iter().map(|(arg, read, bits)| {
            if old_args.is_some() {
                (arg, read, bits)
            } else {
                (read, arg, bits)
            }
        }));
        paired.extend(registers.iter().take(named.len()));
        return Ok((inputs, paired));
    }
    for (arg, &register) in named.iter().zip(registers) {
        let bits = match vlk_ir::ir::semantics::width(arg) {
            0 => pointer_bits,
            bits if bits <= pointer_bits => bits,
            _ => return Err("a call names arguments on one side only, wider than a register"),
        };
        let read = Expr::reg(register, 64);
        inputs.push(if old_args.is_some() {
            (arg.clone(), read, bits)
        } else {
            (read, arg.clone(), bits)
        });
        paired.push(register);
    }
    Ok((inputs, paired))
}

/// What a callee reads for each argument `named` of a call that `unnaming` makes without
/// naming any: every argument register, named as itself, and then the words the convention
/// places on the stack, named as loads. None where they are named otherwise, as a value of
/// two words or a floating-point one takes other places.
fn stack_words(
    named: &[Expr],
    unnaming: &Stmt,
    (sp, pointer_bits, big_endian): (RegisterIndex, u32, bool),
) -> Option<Vec<Input>> {
    let registers = unnaming.call()?.convention.arguments();
    let mut inputs = Vec::new();
    for (position, arg) in named.iter().enumerate() {
        inputs.push(match (registers.get(position), arg) {
            (Some(register), Expr::Reg { index, width })
                if index == register && u32::from(*width) <= pointer_bits =>
            {
                (arg.clone(), Expr::reg(*register, 64), u32::from(*width))
            }
            (None, arg) => {
                let past = position - registers.len();
                let (read, bits) = stack_word(arg, past, unnaming, (sp, pointer_bits, big_endian))?;
                (arg.clone(), read, bits)
            }
            _ => return None,
        });
    }
    Some(inputs)
}

/// What `all` lists past `listed`, where that is every argument register of the convention of
/// `call`, each after the word of the stack that the callee finds in its place.
fn words_past_registers(
    listed: &[Expr],
    all: &[Expr],
    call: &Stmt,
    frame: (RegisterIndex, u32, bool),
) -> Option<Vec<Input>> {
    let convention = call.call()?.convention;
    let registers = convention.arguments();
    let every = listed.len() == registers.len()
        && (listed.iter().zip(registers))
            .all(|(arg, register)| matches!(arg, Expr::Reg { index, .. } if index == register));
    if !every || all.len() <= listed.len() {
        return None;
    }
    let words = all[listed.len()..].iter().enumerate().map(|(past, arg)| {
        let (read, bits) = stack_word(arg, past, call, frame)?;
        Some((read, arg.clone(), bits))
    });
    words.collect()
}

/// The words of the stack that `all` lists past the first `listed` arguments, each after what
/// the callee of `call` finds in its place. None where one after the registers is no word.
fn further_words(
    listed: usize,
    all: &[Expr],
    call: &Stmt,
    frame: (RegisterIndex, u32, bool),
) -> Option<Vec<Input>> {
    let in_registers = all
        .iter()
        .take_while(|arg| matches!(arg, Expr::Reg { .. }))
        .count();
    let mut inputs = Vec::new();
    for (past, arg) in all[in_registers..].iter().enumerate() {
        let (read, bits) = stack_word(arg, past, call, frame)?;
        if in_registers + past >= listed {
            inputs.push((read, arg.clone(), bits));
        }
    }
    (in_registers <= listed).then_some(inputs)
}

/// What the callee of `call` reads for `arg`, `past` words after the first its convention
/// places on the stack, and how wide. None where `arg` is no load of a word or of its low part.
fn stack_word(
    arg: &Expr,
    past: usize,
    call: &Stmt,
    (sp, pointer_bits, big_endian): (RegisterIndex, u32, bool),
) -> Option<(Expr, u32)> {
    let Call {
        kind, convention, ..
    } = call.call()?;
    let pushed = match kind {
        vlk_types::types::CallKind::Invoke => convention.pushed_by_call(),
        vlk_types::types::CallKind::Tail => 0,
        vlk_types::types::CallKind::Syscall => return None,
    };
    let first = convention.stack_arguments()? - pushed - stack_depth(call);
    let word = u8::try_from(pointer_bits / 8).ok()?;
    let width = match arg {
        Expr::Load { width, .. } => *width,
        Expr::Reg { index, width } if !convention.float_arguments().contains(index) => width / 8,
        _ => return None,
    };
    if width != word && (width > word || big_endian) {
        return None;
    }
    let at = first + i64::try_from(past).ok()? * i64::from(word);
    let read = Expr::Load {
        addr: Box::new(Expr::bin(
            vlk_ir::ir::BinOp::Add,
            Expr::reg(sp, 64),
            Expr::number(at as u64),
        )),
        width,
        signed: false,
    };
    Some((read, u32::from(width) * 8))
}

/// How far below the stack pointer a call was made, where the frame is settled.
fn stack_depth(stmt: &Stmt) -> i64 {
    match &stmt.kind {
        StmtKind::Call(call) => call.stack_depth as i64,
        _ => 0,
    }
}

impl Execution<'_> {
    pub(super) fn call(
        &mut self,
        old_stmt: &Stmt,
        new_stmt: &Stmt,
        (at_old, at_new): (usize, usize),
    ) -> Result<(), &'static str> {
        let (application, masked) = (self.application, self.masked);
        let paired = self.call_arguments(old_stmt, new_stmt)?;
        self.callee_stack(old_stmt, new_stmt);
        let more = [old_stmt, new_stmt]
            .into_iter()
            .filter_map(Stmt::call)
            .any(|call| call.args.is_some() && call.may_pass_more());
        if more {
            self.script.trust(Assumption::PassedByScratch);
        }
        self.callee_reads(old_stmt, at_old, &paired);
        let fresh = self.call_results(old_stmt);
        // A changed register an output takes leaves its value in the
        // output's destination alone, as the passes read a call: the
        // register itself keeps what it held. One whose output only the rewritten
        // side leaves out holds nothing to rely on there, unless the callee
        // preserves it.
        let [routed, kept] = [old_stmt, new_stmt].map(|stmt| -> BTreeSet<RegisterIndex> {
            stmt.call_outputs()
                .iter()
                .map(|output| output.register)
                .collect()
        });
        let dropped: BTreeMap<RegisterIndex, Term> = routed
            .difference(&kept)
            .filter(|register| fresh.contains_key(register))
            .map(|&register| (register, self.script.havoc(BITS)))
            .collect();
        let pads: Vec<u64> = walk::unwinds(
            &application.before,
            &application.landing_pads,
            self.index,
            old_stmt,
        )
        .collect();
        let unwound = (!pads.is_empty())
            .then(|| [self.before.registers.clone(), self.after.registers.clone()]);
        for (side, stmt) in [(&mut self.before, old_stmt), (&mut self.after, new_stmt)] {
            let outputs: Vec<(RegRef, Term)> = stmt
                .call_outputs()
                .iter()
                .map(|output| {
                    let value = fresh
                        .get(&output.register)
                        .copied()
                        .unwrap_or_else(|| side.term(&mut self.script, output.register));
                    (output.dest, value)
                })
                .collect();
            for (&register, &term) in &fresh {
                if !routed.contains(&register) {
                    side.registers.insert(register, term);
                    self.left_by_calls.insert(term);
                }
            }
            for (dest, value) in outputs {
                side.set(&self.script.terms, dest, value);
            }
        }
        self.after.registers.extend(dropped);
        let written = fresh.keys().copied().chain(
            old_stmt
                .call_outputs()
                .iter()
                .chain(new_stmt.call_outputs())
                .map(|output| output.dest.index),
        );
        for register in written.filter(|register| masked.contains(register)) {
            let none = self.script.terms.constant(0);
            poison::set(&mut self.before, &mut self.after, register, none);
        }
        self.stack_slots((at_old, at_new), more)?;
        let memory = self.script.havoc(MEMORY);
        self.keep_frame(old_stmt, new_stmt, (at_old, at_new), memory);
        self.before.memory = memory;
        self.after.memory = memory;
        if let Some(registers) = unwound {
            self.unwind(old_stmt, new_stmt, registers, fresh, &pads)?;
        }
        Ok(())
    }

    /// A call that throws leaves no outputs: the landing pads it unwinds to
    /// start with what it changed, the exception and its selector, and the
    /// stack pointer as it was at the call, less the arguments pushed for it.
    fn unwind(
        &mut self,
        old_stmt: &Stmt,
        new_stmt: &Stmt,
        [old_registers, new_registers]: [BTreeMap<RegisterIndex, Term>; 2],
        mut fresh: BTreeMap<RegisterIndex, Term>,
        pads: &[u64],
    ) -> Result<(), &'static str> {
        let (masked, sp, pointer_bits) = (self.masked, self.sp, self.pointer_bits);
        let Some(Call { convention, .. }) = old_stmt.call() else {
            unreachable!("a call");
        };
        // A summary says what a callee changes until it returns. The unwinder
        // restores only what the convention has callees preserve.
        for register in convention.clobbered() {
            fresh
                .entry(register)
                .or_insert_with(|| self.script.havoc(BITS));
        }
        let thrown = [vlk_ir::ir::EXCEPTION, vlk_ir::ir::SELECTOR]
            .map(|register| (register, self.script.havoc(BITS)));
        let mut unwinding = [self.before.clone(), self.after.clone()];
        for ((side, registers), stmt) in unwinding
            .iter_mut()
            .zip([old_registers, new_registers])
            .zip([old_stmt, new_stmt])
        {
            side.registers = registers;
            for (register, term) in fresh.iter().map(|(&r, &t)| (r, t)).chain(thrown) {
                if register != sp {
                    side.registers.insert(register, term);
                }
            }
            side.follow_frame(stmt, sp);
            if let Some(frame) = &mut side.frame {
                frame.unwind(*convention, sp);
            }
            // The unwinder takes the arguments pushed for the call off the
            // stack before it enters the landing pad.
            if let Some(Call { pushed_args, .. }) = stmt.call()
                && *pushed_args != 0
            {
                let stack = Expr::reg(sp, pointer_bits);
                side.assign(
                    &mut self.script,
                    RegRef {
                        index: sp,
                        width: pointer_bits,
                    },
                    &Expr::bin(vlk_ir::ir::BinOp::Add, stack, Expr::number(*pushed_args)),
                    &[],
                );
            }
        }
        let [mut old_side, mut new_side] = unwinding;
        // The original finds nothing it relies on in what the unwinder loses.
        let lost: BTreeSet<RegisterIndex> = poison::lost(old_stmt).collect();
        let given = thrown.iter().map(|&(register, _)| register);
        for register in fresh.keys().copied().chain(given) {
            if masked.contains(&register) {
                let undefined = lost.contains(&register);
                let undefined = if undefined { u64::MAX } else { 0 };
                let undefined = self.script.terms.constant(undefined);
                poison::set(&mut old_side, &mut new_side, register, undefined);
            }
        }
        let throws = self.script.havoc(Sort::Bool);
        let t = Rc::clone(&self.script.terms);
        for &pad in pads {
            let taken = self.script.define(t.test("and", &[self.path, throws]));
            self.edges.push((
                self.target(pad)
                    .map_err(|_| "exceptions unwind outside the blocks")?,
                taken,
                old_side.clone(),
                new_side.clone(),
            ));
        }
        self.path = self
            .script
            .define(t.test("and", &[self.path, t.not(throws)]));
        Ok(())
    }

    /// Compares what the two calls hand their callee, and gives the registers that are
    /// compared so.
    fn call_arguments(
        &mut self,
        old_stmt: &Stmt,
        new_stmt: &Stmt,
    ) -> Result<Vec<RegisterIndex>, &'static str> {
        let (application, pointer_bits) = (self.application, self.pointer_bits);
        let (inputs, paired) = call_inputs(
            old_stmt,
            new_stmt,
            (
                application.stack_entries.0,
                u32::from(pointer_bits),
                application.big_endian,
            ),
            &application.single_arguments,
        )?;
        if (old_stmt.at).is_some_and(|at| application.declared_calls.contains(&at)) {
            self.script.trust(Assumption::DeclaredPointer);
        }
        if (old_stmt.at).is_some_and(|at| application.passing_by.contains(&at)) {
            self.script.trust(Assumption::PassedByScratch);
        }
        if paired.is_empty()
            && inputs
                .iter()
                .any(|(old, new, bits)| *bits < 64 && old != new)
        {
            self.script.trust(Assumption::SingleArgument);
        }
        // Where one side names the arguments, the other hands on whole registers.
        if !paired.is_empty() && inputs.iter().any(|(.., bits)| *bits < pointer_bits.into()) {
            self.script.trust(Assumption::NarrowArgument);
        }
        for (old, new, bits) in &inputs {
            let (a, b) = self.compare(old, new, *bits, true);
            self.before.assume(&mut self.script, a.defined);
            self.after.assume(&mut self.script, b.defined);
        }
        Ok(paired)
    }

    fn callee_stack(&mut self, old_stmt: &Stmt, new_stmt: &Stmt) {
        let application = self.application;
        // Both sides enter the callee with one stack pointer: where it stands,
        // less how much lower the call records it was made, as settling the
        // frame records it.
        let depth = (stack_depth(old_stmt), stack_depth(new_stmt));
        let stack = application.stack_entries.0;
        let entering = |side: &mut Side, script: &mut Script, depth: i64| {
            let stack = side.term(script, stack);
            let depth = script.terms.constant(depth as u64);
            script.terms.apply("bvsub", &[stack, depth])
        };
        let old = entering(&mut self.before, &mut self.script, depth.0);
        let new = entering(&mut self.after, &mut self.script, depth.1);
        if old != new {
            let mut entered = format!(
                "{}: the stack pointer the callee is entered with",
                self.what
            );
            if !self.related && depth.0 == depth.1 {
                entered = format!("{entered}, {UNRELATED_STACK}");
            }
            self.obligations.push((entered, self.unequal(old, new)));
        }
    }

    /// That the original side comes this far, defined, and the two terms differ.
    fn unequal(&self, old: Term, new: Term) -> Term {
        let t = &self.script.terms;
        let differ = t.not(t.equal(old, new));
        t.test("and", &[self.path, self.before.defined, differ])
    }

    fn callee_reads(&mut self, old_stmt: &Stmt, at_old: usize, paired: &[RegisterIndex]) {
        let (application, index, masked) = (self.application, self.index, self.masked);
        // Both sides make one call, and the callee reads what the original says
        // it reads: a pass may name a register anew, as one the call goes through,
        // without changing what the callee takes.
        let mut read: BTreeSet<RegisterIndex> = old_stmt.unnamed_call_reads().collect();
        // An argument one side names is compared with the register the other
        // side's call reads it from, above.
        read.retain(|register| !paired.contains(register));
        // A callee known to take no result address does not read the register that would
        // carry one; nor does one through a pointer that is known to keep it, as the
        // function that gives the address of a thread-local variable is.
        if let Some(Call {
            target,
            args,
            convention,
            clobbers,
            result_address_known,
            ..
        }) = old_stmt.call()
            && let Some(address) = convention.indirect_result()
        {
            let keeps = target.is_none()
                && args.is_some()
                && clobbers.is_some_and(|clobbers| !clobbers.contains(address));
            if *result_address_known || keeps && read.remove(&address) {
                self.script.trust(Assumption::NoResultAddress);
            }
        }
        // Scratch a call passes by in a register it reads unnamed is
        // not what it reads, as `split_variables` takes it.
        if let Some(scratch) = application
            .scratch_reads
            .get(&(application.before[index].start, at_old))
        {
            let vectors = match &old_stmt.kind {
                StmtKind::Call(call) => call.convention.float_arguments(),
                _ => &[],
            };
            read.retain(|register| {
                let passed_by = scratch.contains(register);
                if passed_by {
                    self.script.trust(if vectors.contains(register) {
                        Assumption::VectorScratch
                    } else {
                        Assumption::PassedByScratch
                    });
                }
                !passed_by
            });
        }
        for register in read {
            let undefined = poison::mask(
                &mut self.script,
                &mut self.before,
                (&Expr::reg(register, 64), 64),
                masked,
                &[],
            );
            let old = self.before.term(&mut self.script, register);
            let new = self.after.term(&mut self.script, register);
            if old != new {
                if undefined.is_some() {
                    self.script.trust(Assumption::UndefinedApart);
                }
                let bits = old_stmt
                    .call()
                    .map_or(u64::MAX, |call| call.convention.unnamed_bits(register));
                let t = &self.script.terms;
                let [old, new] = [old, new].map(|mut term| {
                    if let Some(undefined) = undefined {
                        term = t.apply("bvand", &[term, t.apply("bvnot", &[undefined])]);
                    }
                    if bits != u64::MAX {
                        term = t.apply("bvand", &[term, t.constant(bits)]);
                    }
                    term
                });
                self.obligations.push((
                    format!("{}: register {register} read by the callee", self.what),
                    self.unequal(old, new),
                ));
            }
        }
    }

    /// What the registers the call changes hold after it.
    fn call_results(&mut self, old_stmt: &Stmt) -> BTreeMap<RegisterIndex, Term> {
        let application = self.application;
        let changed = old_stmt.call_clobbers();
        let mut fresh: BTreeMap<RegisterIndex, Term> = changed
            .iter()
            .map(|register| (register, self.script.havoc(BITS)))
            .collect();
        if let Some(Call {
            target: Some(target),
            ..
        }) = old_stmt.call()
            && application.narrow_results.contains(target)
            && let Some(primary) = old_stmt.primary_call_output()
            && let Some(value) = fresh.get_mut(&primary.register)
        {
            let low = self.script.havoc(Sort::Bits(32));
            self.script.trust(Assumption::NarrowCallee);
            *value = self.script.define(self.script.terms.zero_extend(low, 32));
        }
        if let Some(extension) = application.result_extensions.of(old_stmt)
            && let Some(primary) = old_stmt.primary_call_output()
            && let Some(value) = fresh.get_mut(&primary.register)
        {
            *value = self
                .script
                .define(entry::extended(&self.script.terms, *value, extension));
            self.script.trust(Assumption::ExtendedResult);
        }
        fresh
    }

    /// A callee reaches a slot only from its own stack pointer: it reads every
    /// slot where it may read all the frame, and writes those below its stack
    /// pointer plus what the convention lets it.
    fn stack_slots(
        &mut self,
        (at_old, at_new): (usize, usize),
        more: bool,
    ) -> Result<(), &'static str> {
        let (application, index, masked) = (self.application, self.index, self.masked);
        if let Some(separated) = &application.separated {
            let reach = |side: usize, at: usize| {
                separated.reaches[side]
                    .get(&(index, at))
                    .copied()
                    .ok_or("a callee may write any memory")
            };
            let reaches = [reach(0, at_old)?, reach(1, at_new)?];
            let entire = reaches.contains(&CallReach::Entry);
            // Both sides make one call, from where the original has its stack
            // pointer: a pass describes the frame anew, as settling it does, but
            // does not move where the callee runs. The callee writes the same
            // slots alike on both sides.
            let at = separated.calls_at.get(&(index, at_old)).copied();
            let written = slots::written(&separated.slots, reaches[0], at);
            if entire || more {
                // Up to where its listed arguments end, the callee reads those alone.
                let listed = |slot| !entire && at.is_some() && written.contains(&(slot, true));
                for slot in separated.slots.iter().filter(|slot| !listed(*slot)) {
                    let old = self.before.term(&mut self.script, slot.register);
                    let new = self.after.term(&mut self.script, slot.register);
                    if old != new {
                        let t = &self.script.terms;
                        let [old, new] =
                            [old, new].map(|term| t.low(term, u32::from(slot.width) * 8));
                        self.obligations.push((
                            format!("{}: {}", self.what, slots::UNSEEN_STACK_READ),
                            self.unequal(old, new),
                        ));
                    }
                }
            }
            for (slot, whole) in written {
                let term = self.script.havoc(BITS);
                // The bytes the callee leaves may differ between the sides.
                let other = if whole { term } else { self.script.havoc(BITS) };
                let dest = RegRef {
                    index: slot.register,
                    width: slot.width * 8,
                };
                self.before.set(&self.script.terms, dest, term);
                self.after.set(&self.script.terms, dest, other);
            }
            for slot in &separated.slots {
                if masked.contains(&slot.register) {
                    poison::set(
                        &mut self.before,
                        &mut self.after,
                        slot.register,
                        self.script.terms.constant(0),
                    );
                }
            }
        }
        Ok(())
    }

    /// Records in `memory`, which the callee leaves, what of the frame it kept.
    fn keep_frame(
        &mut self,
        old_stmt: &Stmt,
        new_stmt: &Stmt,
        (at_old, at_new): (usize, usize),
        memory: Term,
    ) {
        let (application, index) = (self.application, self.index);
        let (sp, pointer_bits) = (self.sp, self.pointer_bits);
        // The stack pointer, what each side takes from it for the place the
        // callee may write below: where the call was made, which a settled
        // frame records, or where the function entered; and how far past that
        // the frame is kept.
        let first = || {
            let frame = self
                .before
                .frame
                .as_ref()
                .filter(|_| application.private_first)?;
            let named = crate::product::frame::named(old_stmt, new_stmt);
            frame
                .kept_past(named.as_ref().unwrap_or(old_stmt), sp)
                .then_some(sp)
        };
        let owned = application
            .private_frame
            .or(application.unseen_frame)
            .or_else(first)
            .and_then(|sp| {
                match call_reach(old_stmt, application.convention, |addr| sp_offset(addr, sp))? {
                    CallReach::Stack { past, kept } => {
                        let depth = (stack_depth(old_stmt), stack_depth(new_stmt));
                        let kept = Kept::Past {
                            bound: past + depth.0,
                            gap: (kept.0 + depth.0, kept.1 + depth.0),
                        };
                        Some((sp, depth, kept))
                    }
                    CallReach::Entry => {
                        let frames = application.frames.as_ref()?;
                        match (frames.before[index][at_old], frames.after[index][at_new]) {
                            (Some(old), Some(new)) => Some((
                                sp,
                                (old, new),
                                Kept::Past {
                                    bound: 0,
                                    gap: (0, 0),
                                },
                            )),
                            _ => None,
                        }
                    }
                }
            });
        // The callee may write from the stack pointer to past its stack arguments, but
        // what its convention keeps. A pass may move one side's stack pointer, so a
        // byte is kept only where both sides place it so.
        if let Some((sp, (old_offset, new_offset), owned)) = owned {
            self.script.trust(Assumption::KeptFrame);
            let t = Rc::clone(&self.script.terms);
            let entry = |term: Term, offset: i64| {
                if offset == 0 {
                    term
                } else {
                    t.apply("bvsub", &[term, t.constant(offset as u64)])
                }
            };
            let stack = [
                entry(self.before.term(&mut self.script, sp), old_offset),
                entry(self.after.term(&mut self.script, sp), new_offset),
            ];
            self.before.layers.borrow_mut().push(Layer {
                memory,
                inner: self.before.memory,
                writes: Some(Writes::Keeps {
                    sp: (sp, pointer_bits),
                    stack,
                    origin: [
                        stack_origin(&self.before, sp, old_offset),
                        stack_origin(&self.after, sp, new_offset),
                    ],
                    kept: owned,
                }),
                stored: None,
            });
        }
    }
}
