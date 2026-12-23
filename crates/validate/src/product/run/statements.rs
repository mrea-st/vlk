//! What both sides do at one statement that is not an assignment, by its kind.

use vlk_ir::ir::memory::{MayWrite, may_write};
use vlk_ir::ir::semantics::{case, case_taken};
use vlk_ir::ir::{Cond, Expr, RegRef, Stmt};
use vlk_smt::smt::constant;

use super::{
    Execution, MAY_BE_READ, UNFOLLOWED_RETURN, arguments_apart, frame_outside, same, stack_origin,
    truth, undefined_after,
};
use crate::product::side::{Kept, Layer, Side, Writes};
use crate::product::{Assumption, Compared, frame, poison};
use crate::{BITS, MEMORY, Script};

impl Execution<'_> {
    /// Whether the two stores pair: where they are to places apart they do not, and nothing
    /// is done.
    pub(super) fn store(
        &mut self,
        (addr, value): (&Expr, &Expr),
        (new_addr, new_value): (&Expr, &Expr),
        width: u8,
    ) -> bool {
        let application = self.application;
        let places = {
            let [a, b] = [(&mut self.before, addr), (&mut self.after, new_addr)]
                .map(|(side, addr)| side.evaluate(&mut self.script, addr, &[]).term);
            [
                self.before.place(&mut self.script, addr, &a, width),
                self.after.place(&mut self.script, new_addr, &b, width),
            ]
        };
        if places[0].apart(&places[1]) {
            return false;
        }
        let (a, b) = self.compare(addr, new_addr, application.pointer_bits(), false);
        let (v, w) = self.compare(value, new_value, u32::from(width) * 8, false);
        self.before.assume(&mut self.script, &a.defined);
        self.before.assume(&mut self.script, &v.defined);
        self.after.assume(&mut self.script, &b.defined);
        self.after.assume(&mut self.script, &w.defined);
        if let Some(outside) = frame_outside(
            &mut self.script,
            &self.before,
            addr,
            &places[0],
            &application.loaded,
        ) {
            self.before.assume(&mut self.script, &outside);
            self.after.assume(&mut self.script, &outside);
        }
        if let Some(apart) = application
            .own_arguments
            .and_then(|own| arguments_apart(&mut self.script, &self.before, addr, &places[0], own))
        {
            self.before.assume(&mut self.script, &apart);
            self.after.assume(&mut self.script, &apart);
        }
        // The obligations above make the rewritten store write the original's bytes,
        // so both sides go on with one memory, as they enter each block with one.
        self.before.store(&mut self.script, &places[0], &v.term);
        self.after.memory.clone_from(&self.before.memory);
        true
    }

    pub(super) fn branch(
        &mut self,
        (cond, width, lhs, rhs): (Cond, u8, &Expr, &Expr),
        (new_cond, new_width, new_lhs, new_rhs): (Cond, u8, &Expr, &Expr),
        address: u64,
    ) -> Result<(), &'static str> {
        let old = truth(&mut self.script, &mut self.before, cond, width, lhs, rhs);
        let new = truth(
            &mut self.script,
            &mut self.after,
            new_cond,
            new_width,
            new_lhs,
            new_rhs,
        );
        if !same(&self.before, &self.after, &old, &new) {
            self.obligations.push((
                self.what.clone(),
                format!(
                    "(and {} {} {} (or (not {}) (not {}) (not (= {} {}))))",
                    self.path,
                    self.before.defined,
                    old.defined,
                    self.after.defined,
                    new.defined,
                    old.term,
                    new.term
                ),
            ));
        }
        self.before.assume(&mut self.script, &old.defined);
        self.after.assume(&mut self.script, &new.defined);
        let taken = self
            .script
            .define("Bool", format!("(and {} {})", self.path, old.term));
        self.edges.push((
            self.target(address)?,
            taken,
            self.before.clone(),
            self.after.clone(),
        ));
        self.path = self
            .script
            .define("Bool", format!("(and {} (not {}))", self.path, old.term));
        Ok(())
    }

    pub(super) fn jump(&mut self, address: u64) -> Result<(), &'static str> {
        self.edges.push((
            self.target(address)?,
            self.path.clone(),
            self.before.clone(),
            self.after.clone(),
        ));
        Ok(())
    }

    pub(super) fn switch(
        &mut self,
        (index, new_index): (&Expr, &Expr),
        width: u8,
        cases: &[(i64, u64)],
        (default, new_default): (Option<u64>, Option<u64>),
    ) -> Result<(), &'static str> {
        let tests = |script: &mut Script, before: &mut Side, chosen: &Expr| {
            let Expr::Const(number, _) = chosen else {
                return None;
            };
            let way = case_taken(*number, width, cases, default)?;
            let old = before.evaluate(script, &index.clone().low(width), &[]);
            let is = |number| format!("(= {} {})", old.term, constant(case(number, width)));
            let mut goes = vec!["false".to_owned()];
            goes.extend(
                cases
                    .iter()
                    .filter(|(_, target)| *target == way)
                    .map(|(number, _)| is(*number)),
            );
            if default == Some(way) {
                let others = cases.iter().map(|(number, _)| is(*number));
                let others: Vec<String> = others.collect();
                goes.push(format!("(not (or false {}))", others.join(" ")));
            }
            Some((old, goes))
        };
        let [old_index, new_index] = [index, new_index].map(|it| it.clone().low(width));
        let old = if let Some((old, goes)) = tests(&mut self.script, &mut self.before, &new_index) {
            // A rewritten side that goes one way needs no more than that the original
            // goes there.
            self.obligations.push((
                self.what.clone(),
                format!(
                    "(and {} {} {} (not (or {})))",
                    self.path,
                    self.before.defined,
                    old.defined,
                    goes.join(" ")
                ),
            ));
            old
        } else {
            let (old, new) = self.compare(&old_index, &new_index, 64, false);
            self.after.assume(&mut self.script, &new.defined);
            old
        };
        self.before.assume(&mut self.script, &old.defined);
        let mut others = Vec::new();
        for (number, address) in cases {
            let test = format!("(= {} {})", old.term, constant(case(*number, width)));
            let taken = self
                .script
                .define("Bool", format!("(and {} {test})", self.path));
            self.edges.push((
                self.target(*address)?,
                taken,
                self.before.clone(),
                self.after.clone(),
            ));
            others.push(format!("(not {test})"));
        }
        if let Some(address) = default {
            let taken = self
                .script
                .define("Bool", format!("(and {} {})", self.path, others.join(" ")));
            if new_default.is_some() {
                self.edges.push((
                    self.target(address)?,
                    taken,
                    self.before.clone(),
                    self.after.clone(),
                ));
            } else {
                self.obligations.push((
                    format!("{}: the index is one of its cases", self.what),
                    format!("(and {taken} {})", self.before.defined),
                ));
            }
        }
        Ok(())
    }

    pub(super) fn ret(&mut self, value: &Expr, new_value: &Expr) {
        let application = self.application;
        if let Some(bits) = application.returned {
            self.compare(value, new_value, bits, true);
        } else if let Some(undefined) = undefined_after(&self.path, &self.before, &self.after) {
            self.obligations.push((self.what.clone(), undefined));
        }
        if application.addressed_saves {
            self.script.trust(Assumption::UnaddressedSaves);
        }
        if !application.own_return.is_empty() {
            self.script.trust(Assumption::OwnReturn);
        }
        for (&register, &(bits, compared)) in &application.compared {
            let why = match compared {
                Compared::Changed => "which the function changes",
                Compared::Read => "which a caller reads",
                Compared::MayRead => MAY_BE_READ,
                Compared::Unfollowed => UNFOLLOWED_RETURN,
                Compared::FramePointer => {
                    self.script.trust(Assumption::UnreadFramePointer);
                    continue;
                }
            };
            let held = Expr::reg(register, 64);
            let first = self.obligations.len();
            self.compare(&held, &held, bits, true);
            for (compared, _) in &mut self.obligations[first..] {
                *compared = format!("{}: register {register}, {why}", self.what);
            }
        }
    }

    pub(super) fn exception_return(&mut self) {
        if let Some(undefined) = undefined_after(&self.path, &self.before, &self.after) {
            self.obligations.push((self.what.clone(), undefined));
        }
        self.script.trust(Assumption::ResumedRegisters);
    }

    pub(super) fn trap(&mut self) {
        self.obligations.push((
            self.what.clone(),
            format!(
                "(and {} {} (not {}))",
                self.path, self.before.defined, self.after.defined
            ),
        ));
    }

    pub(super) fn machine(
        &mut self,
        old_stmt: &Stmt,
        (inputs, new_inputs): (&[Expr], &[Expr]),
        outputs: &[RegRef],
        (at_old, at_new): (usize, usize),
    ) {
        let application = self.application;
        let (index, masked, pointer_bits) = (self.index, self.masked, self.pointer_bits);
        let mut given = Vec::new();
        for (old, new) in inputs.iter().zip(new_inputs) {
            let (a, b) = self.compare(old, new, 64, false);
            self.before.assume(&mut self.script, &a.defined);
            self.after.assume(&mut self.script, &b.defined);
            given.push(a.term);
        }
        for output in outputs {
            let term = self.script.havoc(BITS);
            self.before.set(*output, &term);
            self.after.set(*output, &term);
            if masked.contains(&output.index) {
                poison::set(
                    &mut self.before,
                    &mut self.after,
                    output.index,
                    &constant(0),
                );
            }
        }
        // The inputs are the same on both sides, so both go on with one memory.
        match may_write(old_stmt) {
            MayWrite::Nothing => {}
            MayWrite::Bytes(addr, bytes) => {
                let place = self.before.place(&mut self.script, addr, &given[0], bytes);
                let memory = self.script.havoc(MEMORY);
                self.before.change(&place, memory);
                self.after.memory.clone_from(&self.before.memory);
            }
            MayWrite::Anything => {
                let memory = self.script.havoc(MEMORY);
                // The frame is kept below where each side's stack pointer
                // was on entry.
                let sp = self.sp;
                let offsets = if application.private_frame.is_some() {
                    application
                        .frames
                        .as_ref()
                        .map(|frames| (frames.before[index][at_old], frames.after[index][at_new]))
                } else if application.private_first
                    && frame::orders_memory(old_stmt)
                    && let Some(followed) = &self.before.frame
                    && followed.kept_past(old_stmt, sp)
                {
                    Some((
                        stack_origin(&self.before, sp, 0),
                        stack_origin(&self.after, sp, 0),
                    ))
                } else {
                    None
                };
                if let Some((Some(old_offset), Some(new_offset))) = offsets
                    && vlk_ir::ir::memory::memory_ordering_barrier(old_stmt)
                {
                    let stack = (
                        format!(
                            "(bvsub {} {})",
                            self.before.term(&mut self.script, sp),
                            constant(old_offset as u64)
                        ),
                        format!(
                            "(bvsub {} {})",
                            self.after.term(&mut self.script, sp),
                            constant(new_offset as u64)
                        ),
                    );
                    self.before.layers.borrow_mut().push(Layer {
                        memory: memory.clone(),
                        inner: self.before.memory.clone(),
                        writes: Some(Writes::Keeps {
                            sp: (sp, pointer_bits),
                            stack,
                            origin: [
                                stack_origin(&self.before, sp, old_offset),
                                stack_origin(&self.after, sp, new_offset),
                            ],
                            kept: Kept::Below,
                        }),
                        stored: None,
                    });
                }
                self.before.memory.clone_from(&memory);
                self.after.memory = memory;
            }
        }
    }
}
