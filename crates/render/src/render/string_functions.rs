//! Loops that search or compare strings, replaced by the library call that does the same.

use rustc_hash::{FxHashMap, FxHashSet};
use std::collections::{BTreeMap, BTreeSet};
use vlk_arch::arch::RegisterIndex;

use crate::render::structure::node;
use crate::render::{Ctx, InlineFunction, Node};
use vlk_ir::ir::semantics::{self, Constant, difference};
use vlk_ir::ir::{
    BinOp, Cond, Expr, FunctionIr, Operation, Origin, RegRef, Select, Stmt, StmtKind,
    StringFunction,
};

/// How many statements a loop and the code it leaves to may take, on all paths together.
const STATEMENTS: usize = 256;
/// The longest chain of byte comparisons read as one.
const CHAIN: usize = 32;

/// Whether the function printed is the one called `function`, which would call itself.
pub(super) fn is_current_function(function: &str, ctx: &Ctx<'_>) -> bool {
    let name = ctx
        .symbols
        .functions
        .get(&ctx.ir.addr)
        .or(ctx.ir.name.as_ref());
    match name {
        Some(name) => vlk_types::types::sanitize(name) == function,
        None => false,
    }
}

// Addition is modulo 2^64, including pointer values in the machine IR.
fn sum(value: Expr) -> Expr {
    fn collect(value: Expr, negative: bool, terms: &mut Vec<(Expr, u64)>, constant: &mut Constant) {
        match value {
            Expr::Const(value, origin) => {
                let combined = if negative { difference } else { semantics::sum };
                *constant = combined(*constant, (value, origin));
            }
            Expr::Bin {
                op: BinOp::Add,
                lhs,
                rhs,
                ..
            } => {
                collect(*lhs, negative, terms, constant);
                collect(*rhs, negative, terms, constant);
            }
            Expr::Bin {
                op: BinOp::Sub,
                lhs,
                rhs,
                ..
            } => {
                collect(*lhs, negative, terms, constant);
                collect(*rhs, !negative, terms, constant);
            }
            value => {
                let coefficient = if negative { u64::MAX } else { 1 };
                if let Some((_, count)) = terms.iter_mut().find(|(term, _)| *term == value) {
                    *count = count.wrapping_add(coefficient);
                } else {
                    terms.push((value, coefficient));
                }
            }
        }
    }
    let mut terms = Vec::new();
    let mut constant = (0, Origin::Number);
    collect(value, false, &mut terms, &mut constant);
    terms.retain(|(_, coefficient)| *coefficient != 0);
    terms.sort_by_cached_key(|(term, _)| format!("{term:?}"));
    let mut result = Expr::literal(constant.0, constant.1);
    for (term, coefficient) in terms {
        result = if coefficient == u64::MAX {
            Expr::bin(BinOp::Sub, result, term)
        } else {
            Expr::bin(
                BinOp::Add,
                result,
                Expr::bin(BinOp::Mul, term, Expr::number(coefficient)),
            )
        };
    }
    result
}

fn add(lhs: Expr, rhs: Expr) -> Expr {
    sum(Expr::bin(BinOp::Add, lhs, rhs))
}

fn subtract(lhs: Expr, rhs: Expr) -> Expr {
    sum(Expr::bin(BinOp::Sub, lhs, rhs))
}

fn byte(value: &Expr) -> bool {
    matches!(
        value,
        Expr::Load {
            width: 1,
            signed: false,
            ..
        }
    ) || matches!(value, Expr::Const(value, _) if *value <= 255)
        || matches!(value, Expr::Bin { op: BinOp::And, rhs, .. } if matches!(rhs.as_ref(), Expr::Const(mask, _) if *mask <= 255))
}

/// The low `bits` bits of `value`.
fn narrow(value: Expr, bits: u8) -> Expr {
    if let Expr::SignExtend {
        value: inner,
        width,
    } = &value
        && bits <= *width * 8
    {
        return narrow(*inner.clone(), bits);
    }
    if bits == 64 || (bits >= 8 && byte(&value)) {
        value
    } else {
        let mask = vlk_ir::ir::semantics::mask(u32::from(bits));
        if let Expr::Bin {
            op: BinOp::And,
            lhs,
            rhs,
            ..
        } = &value
            && let Expr::Const(previous, _) = rhs.as_ref()
        {
            return Expr::bin(BinOp::And, *lhs.clone(), Expr::number(mask & previous));
        }
        Expr::bin(BinOp::And, value, Expr::number(mask))
    }
}

/// Registers with the value and the width last written to each. One without an entry holds
/// what it did at the start.
type Values = BTreeMap<RegisterIndex, (Expr, u8)>;

/// The value of a register read at `width`; `None` where that is wider than a write that
/// leaves the bits above it alone.
fn read(values: &Values, index: RegisterIndex, width: u8) -> Option<Expr> {
    let Some((value, written)) = values.get(&index) else {
        return Some(narrow(Expr::reg(index, 64), width));
    };
    (width <= *written || *written >= 32).then(|| narrow(value.clone(), width))
}

fn evaluate(value: &Expr, values: &Values, reads: &mut Vec<Expr>) -> Option<Expr> {
    let result = match value {
        Expr::Const(..) => value.clone(),
        Expr::Reg { index, width } => read(values, *index, *width)?,
        Expr::Bin {
            op: BinOp::And,
            lhs,
            rhs,
            ..
        } if let (
            Expr::Reg { index, width },
            Expr::Const(mask @ (0xff | 0xffff | 0xffff_ffff), _),
        ) = (lhs.as_ref(), rhs.as_ref()) =>
        {
            read(values, *index, (*width).min(mask.count_ones() as u8))?
        }
        Expr::Bin { op, lhs, rhs, .. } => {
            let lhs = evaluate(lhs, values, reads)?;
            let rhs = evaluate(rhs, values, reads)?;
            match (op, &rhs) {
                (BinOp::Add | BinOp::Sub, _) => sum(Expr::bin(*op, lhs, rhs)),
                (BinOp::And, Expr::Const(mask @ (0xff | 0xffff | 0xffff_ffff), _)) => {
                    narrow(lhs, mask.count_ones() as u8)
                }
                (BinOp::And | BinOp::Or | BinOp::Xor, _) => Expr::bin(*op, lhs, rhs),
                _ => return None,
            }
        }
        Expr::Load {
            addr,
            width: 1,
            signed: false,
        } => {
            let addr = evaluate(addr, values, reads)?;
            reads.push(addr.clone());
            load(addr)
        }
        Expr::Select(select) => {
            let Select {
                cond,
                width,
                lhs,
                rhs,
                then,
                els,
                ..
            } = &**select;
            let test = Test::of(*cond, *width, lhs, rhs, values, reads)?;
            Expr::select(
                *cond,
                *width,
                test.lhs,
                test.rhs,
                evaluate(then, values, reads)?,
                evaluate(els, values, reads)?,
            )
        }
        Expr::SignExtend { value, width } => match evaluate(value, values, reads)? {
            value if byte(&value) && *width >= 2 => value,
            Expr::Const(value, _) => Expr::number(vlk_ir::ir::semantics::sign_extend(
                value,
                u32::from(*width) * 8,
            ) as u64),
            value => Expr::SignExtend {
                value: Box::new(value),
                width: *width,
            },
        },
        _ => return None,
    };
    (vlk_analysis::passes::copies::expr_size(&result) <= 128).then_some(result)
}

fn load(addr: Expr) -> Expr {
    Expr::Load {
        addr: Box::new(addr),
        width: 1,
        signed: false,
    }
}

/// A condition and whether it holds on a path.
#[derive(Clone)]
struct Test {
    cond: Cond,
    lhs: Expr,
    rhs: Expr,
    holds: bool,
}

impl Test {
    /// The condition over the values of the registers. A signed one is taken only of two
    /// bytes, whose order it shares with an unsigned one.
    fn of(
        cond: Cond,
        width: u8,
        lhs: &Expr,
        rhs: &Expr,
        values: &Values,
        reads: &mut Vec<Expr>,
    ) -> Option<Self> {
        let lhs = evaluate(lhs, values, reads)?;
        let rhs = evaluate(rhs, values, reads)?;
        let signed = matches!(cond, Cond::Lt | Cond::Le | Cond::Gt | Cond::Ge);
        if signed && (width < 32 || !byte(&lhs) || !byte(&rhs)) {
            return None;
        }
        Some(Self {
            cond,
            lhs: narrow(lhs, width),
            rhs: narrow(rhs, width),
            holds: true,
        })
    }

    fn holding(self, holds: bool) -> Self {
        Self { holds, ..self }
    }

    /// What the outcome says of each comparison of a joined condition: a side it rules out
    /// was not chosen, and the other one gave it.
    fn parts(self) -> Vec<Self> {
        if matches!(self.cond, Cond::Eq | Cond::Ne)
            && let (Expr::Select(select), Expr::Const(expected, _)) = (&self.lhs, &self.rhs)
        {
            for (ruled_out, chosen, holds) in [
                (&select.then, &select.els, false),
                (&select.els, &select.then, true),
            ] {
                if let Expr::Const(value, _) = *ruled_out
                    && ((value == *expected) == (self.cond == Cond::Eq)) != self.holds
                {
                    let choice = Self {
                        cond: select.cond,
                        lhs: select.lhs.clone(),
                        rhs: select.rhs.clone(),
                        holds,
                    };
                    let rest = Self {
                        lhs: chosen.clone(),
                        ..self.clone()
                    };
                    return [choice, rest].into_iter().flat_map(Self::parts).collect();
                }
            }
        }
        vec![self]
    }

    /// The sides of the condition and of those by which its sides choose a value.
    fn comparisons(&self) -> Vec<[&Expr; 2]> {
        fn choices<'e>(value: &'e Expr, found: &mut Vec<[&'e Expr; 2]>) {
            if let Some(Select { lhs, rhs, .. }) = value.as_select() {
                found.push([lhs, rhs]);
            }
            for child in vlk_ir::ir::visit::children(value) {
                choices(child, found);
            }
        }
        let mut found = vec![[&self.lhs, &self.rhs]];
        choices(&self.lhs, &mut found);
        choices(&self.rhs, &mut found);
        found
    }
}

/// The values, conditions and accesses of one path since the register values it starts from.
#[derive(Clone, Default)]
struct State {
    values: Values,
    tests: Vec<Test>,
    reads: Vec<Expr>,
    /// Registers read before the path writes them.
    required: BTreeSet<RegisterIndex>,
    written: BTreeSet<RegisterIndex>,
}

impl State {
    fn used(&mut self, value: &Expr) {
        let Self {
            required, written, ..
        } = self;
        vlk_ir::ir::visit::for_each_expr_read(value, &mut |register| {
            if !written.contains(&register) {
                required.insert(register);
            }
        });
    }

    fn assign(&mut self, dest: RegRef, value: &Expr) -> Option<()> {
        self.used(value);
        let value = evaluate(value, &self.values, &mut self.reads)?;
        if dest.width == 0 || dest.width > 64 {
            return None;
        }
        self.values
            .insert(dest.index, (narrow(value, dest.width), dest.width));
        self.written.insert(dest.index);
        Some(())
    }

    fn test(&mut self, cond: Cond, width: u8, lhs: &Expr, rhs: &Expr) -> Option<Test> {
        self.used(lhs);
        self.used(rhs);
        Test::of(cond, width, lhs, rhs, &self.values, &mut self.reads)
    }

    /// What this state says at its end in terms of the registers as they are then.
    fn restarted(&self) -> Self {
        let kept = |value: &Expr| {
            let mut kept = true;
            vlk_ir::ir::visit::for_each_expr_read(value, &mut |register| {
                kept &= !self.values.contains_key(&register);
            });
            kept
        };
        Self {
            values: self
                .values
                .iter()
                .filter(|(_, (value, _))| kept(value))
                .map(|(index, value)| (*index, value.clone()))
                .collect(),
            tests: self
                .tests
                .iter()
                .filter(|test| kept(&test.lhs) && kept(&test.rhs))
                .cloned()
                .collect(),
            ..Self::default()
        }
    }
}

#[derive(Clone, PartialEq)]
enum Flow {
    Continue,
    Leave,
    Goto(u64),
    Return(Expr),
    /// Control reaches the `if` after the loop, whose condition holds or not.
    Branch(bool),
}

struct Path {
    state: State,
    flow: Flow,
    /// The condition of the `if` the path reaches.
    branch: Option<Test>,
}

/// Statements and what runs after them.
#[derive(Clone, Copy)]
struct Following<'n> {
    nodes: &'n [Node],
    after: Option<&'n Following<'n>>,
}

impl<'n> Following<'n> {
    fn only(nodes: &'n [Node]) -> Self {
        Self { nodes, after: None }
    }

    fn split_first(mut self) -> Option<(&'n Node, Self)> {
        loop {
            if let Some((node, nodes)) = self.nodes.split_first() {
                return Some((node, Self { nodes, ..self }));
            }
            self = *self.after?;
        }
    }
}

/// Follows every path of `nodes`, which only assigns and branches.
fn execute(
    nodes: Following<'_>,
    mut state: State,
    paths: &mut Vec<Path>,
    budget: &mut usize,
) -> Option<()> {
    *budget = budget.checked_sub(1)?;
    let Some((node, rest)) = nodes.split_first() else {
        paths.push(Path {
            state,
            flow: Flow::Leave,
            branch: None,
        });
        return Some(());
    };
    let flow = match node {
        Node::Stmt(Stmt {
            kind: StmtKind::Assign { dest, value, .. },
            ..
        }) => {
            state.assign(*dest, value)?;
            return execute(rest, state, paths, budget);
        }
        Node::If {
            cond,
            width,
            lhs,
            rhs,
            then,
            els,
            ..
        } => {
            let test = state.test(*cond, *width, lhs, rhs)?;
            for (body, holds) in [(then, true), (els, false)] {
                let mut state = state.clone();
                state.tests.push(test.clone().holding(holds));
                let nodes = Following {
                    nodes: body,
                    after: Some(&rest),
                };
                execute(nodes, state, paths, budget)?;
            }
            return Some(());
        }
        Node::Stmt(Stmt {
            kind: StmtKind::Ret { value, .. },
            ..
        }) => {
            state.used(value);
            Flow::Return(evaluate(value, &state.values, &mut state.reads)?)
        }
        Node::Stmt(Stmt {
            kind: StmtKind::Br { target, .. },
            ..
        }) => Flow::Goto(*target),
        Node::Continue { .. } => Flow::Continue,
        Node::Break { .. } => Flow::Leave,
        _ => return None,
    };
    paths.push(Path {
        state,
        flow,
        branch: None,
    });
    Some(())
}

/// The paths of one iteration.
fn step(node: &Node, values: &Values) -> Option<Vec<Path>> {
    let again = || Node::Continue { at: None };
    let test = |cond: &Cond, width: &u8, lhs: &Expr, rhs: &Expr, then: Vec<Node>| Node::If {
        width: *width,
        cond: *cond,
        lhs: lhs.clone(),
        rhs: rhs.clone(),
        then,
        els: Vec::new(),
        at: None,
    };
    let nodes = match node {
        // A `continue` goes to the condition.
        Node::DoWhile {
            cond,
            width,
            lhs,
            rhs,
            body,
            ..
        } if !node::continues_out(body) => {
            let mut nodes = body.clone();
            nodes.push(test(cond, width, lhs, rhs, vec![again()]));
            nodes
        }
        Node::While {
            prefix,
            cond,
            width,
            lhs,
            rhs,
            body,
            ..
        } => {
            let mut nodes = prefix.clone();
            let mut body = body.clone();
            body.push(again());
            nodes.push(test(cond, width, lhs, rhs, body));
            nodes
        }
        Node::Forever { body } => {
            let mut nodes = body.clone();
            nodes.push(again());
            nodes
        }
        _ => return None,
    };
    let state = State {
        values: values.clone(),
        ..State::default()
    };
    let mut paths = Vec::new();
    execute(Following::only(&nodes), state, &mut paths, &mut {
        STATEMENTS
    })?;
    Some(paths)
}

/// How a register changes from one iteration to the next.
enum Relation {
    Stable,
    Add(u64),
    /// It holds the byte at an address that goes up by one.
    Load,
}

fn related(value: &Expr, relation: &Relation, offset: Expr) -> Expr {
    match (relation, value) {
        (Relation::Stable, _) => value.clone(),
        (Relation::Load, Expr::Load { addr, .. }) => load(add(*addr.clone(), offset)),
        (Relation::Add(1) | Relation::Load, _) => add(value.clone(), offset),
        (Relation::Add(_), _) => subtract(value.clone(), offset),
    }
}

/// The paths of any iteration, whose number the register `iteration` stands for, from the
/// values before the loop.
fn induction(node: &Node, before: &Values, iteration: RegisterIndex) -> Option<Vec<Path>> {
    let sample = step(node, before)?;
    let next = sample.iter().find(|path| path.flow == Flow::Continue)?;
    let required: BTreeSet<RegisterIndex> = sample
        .iter()
        .flat_map(|path| path.state.required.iter().copied())
        .collect();
    let mut relations = Vec::new();
    let mut symbolic = before.clone();
    for index in required {
        let entry = |values: &Values| {
            values
                .get(&index)
                .cloned()
                .unwrap_or_else(|| (Expr::reg(index, 64), 64))
        };
        let (start, width) = entry(before);
        let (after, _) = entry(&next.state.values);
        let relation = if start == after {
            Relation::Stable
        } else if let Expr::Const(delta @ (1 | u64::MAX), _) =
            subtract(after.clone(), start.clone())
        {
            Relation::Add(delta)
        } else if let (Expr::Load { addr: a, .. }, Expr::Load { addr: b, .. }) = (&start, &after)
            && subtract(*b.clone(), *a.clone()) == Expr::number(1)
        {
            Relation::Load
        } else {
            return None;
        };
        let value = related(&start, &relation, Expr::reg(iteration, 64));
        symbolic.insert(index, (value, width));
        relations.push((index, start, relation));
    }
    let mut paths = step(node, &symbolic)?;
    let following = add(Expr::reg(iteration, 64), Expr::number(1));
    let holds =
        paths
            .iter()
            .filter(|path| path.flow == Flow::Continue)
            .all(|path| {
                relations.iter().all(|(index, start, relation)| {
                    path.state.values.get(index).is_none_or(|(value, _)| {
                        *value == related(start, relation, following.clone())
                    }) && (path.state.values.contains_key(index)
                        || matches!(relation, Relation::Stable))
                })
            });
    // Earlier iterations wrote these, whether this one does or not.
    for path in &mut paths {
        path.state.written.extend(
            relations
                .iter()
                .filter(|(.., relation)| !matches!(relation, Relation::Stable))
                .map(|(index, ..)| *index),
        );
    }
    holds.then_some(paths)
}

/// What the library call works on, and what it compares.
struct Model {
    /// One string, or two that are compared.
    sources: Vec<Expr>,
    /// The byte one string is searched for.
    target: Option<Expr>,
    /// The number of bytes compared at most.
    count: Option<Expr>,
}

/// How the first position that ends the call ends it.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Class {
    /// The first string is less.
    Less,
    /// The strings are equal, or the end of the only one is reached.
    Equal,
    Greater,
    Found,
}

impl Model {
    /// How a position ends the call: `pair` are the bytes of both strings, or the byte of
    /// the string and the one it is searched for.
    fn class(&self, pair: [u64; 2], at_end: bool) -> Option<Class> {
        if self.target.is_some() && pair[0] == pair[1] {
            Some(Class::Found)
        } else if at_end || pair[0] == 0 && (self.sources.len() == 1 || pair[1] == 0) {
            Some(Class::Equal)
        } else if self.sources.len() == 1 || pair[0] == pair[1] {
            None
        } else if pair[0] < pair[1] {
            Some(Class::Less)
        } else {
            Some(Class::Greater)
        }
    }

    /// The bytes that stand for every pair a position can hold.
    fn pairs(&self) -> &'static [[u64; 2]] {
        match (&self.target, self.sources.len()) {
            (Some(Expr::Const(0, _)), _) => &[[0, 0], [1, 0]],
            (Some(Expr::Const(..)), _) => &[[0, 1], [1, 1], [2, 1]],
            (None, 1) => &[[0, 0], [1, 0]],
            _ => &[[0, 0], [0, 1], [1, 0], [1, 1], [1, 2], [2, 1]],
        }
    }

    fn call(&self) -> Expr {
        let (function, further) = match (&self.target, &self.sources[..], &self.count) {
            (Some(target), ..) => (StringFunction::Find, Some(target)),
            (None, [_], _) => (StringFunction::Length, None),
            (.., None) => (StringFunction::Compare, None),
            (.., Some(count)) => (StringFunction::CompareCounted, Some(count)),
        };
        let mut arguments = self.sources.clone();
        arguments.extend(further.cloned());
        Expr::apply(Operation::String(function), arguments)
    }

    /// The bits of what the call returns: a place or a length, or the `int` of a
    /// comparison.
    fn width(&self) -> u8 {
        if self.target.is_some() || self.sources.len() == 1 {
            64
        } else {
            32
        }
    }

    fn name(&self) -> &'static str {
        match (self.sources.len(), &self.target, &self.count) {
            (1, None, _) => "strlen",
            (1, ..) => "strchr",
            (_, _, None) => "strcmp",
            (_, _, Some(_)) => "strncmp",
        }
    }
}

/// One choice of the bytes the code sees: `bytes[k]` stands for those `k` places after
/// `sources`, and `remaining` is the number of bytes `count` leaves.
struct Case<'a> {
    model: &'a Model,
    sources: &'a [Expr],
    bytes: &'a [[u64; 2]],
    remaining: Option<(&'a Expr, u64)>,
}

impl Case<'_> {
    fn position(&self, value: &Expr) -> Option<(usize, usize)> {
        let Expr::Load { addr, .. } = value else {
            return None;
        };
        self.sources.iter().enumerate().find_map(|(side, source)| {
            match subtract(*addr.clone(), source.clone()) {
                Expr::Const(offset, _) if offset < self.bytes.len() as u64 => {
                    Some((side, offset as usize))
                }
                _ => None,
            }
        })
    }

    fn predicate(&self, cond: Cond, lhs: &Expr, rhs: &Expr) -> Option<bool> {
        if matches!(cond, Cond::Mi | Cond::Pl | Cond::Vs | Cond::Vc) {
            return None;
        }
        let holds = |a, b| Some(vlk_ir::ir::semantics::holds(cond, a, b, 64));
        let equality = matches!(cond, Cond::Eq | Cond::Ne);
        let zero = Expr::number(0);
        let target = self.model.target.as_ref();
        match (self.position(lhs), self.position(rhs)) {
            (Some((a, i)), Some((b, j))) => {
                return (i == j).then(|| holds(self.bytes[i][a], self.bytes[i][b]))?;
            }
            (Some((_, i)), None) if target == Some(rhs) => {
                return equality.then(|| holds(self.bytes[i][0], self.bytes[i][1]))?;
            }
            (None, Some((_, i))) if target == Some(lhs) => {
                return equality.then(|| holds(self.bytes[i][1], self.bytes[i][0]))?;
            }
            (Some((side, i)), None) if *rhs == zero => return holds(self.bytes[i][side], 0),
            (None, Some((side, i))) if *lhs == zero => return holds(0, self.bytes[i][side]),
            (None, None) => {}
            _ => return None,
        }
        if let Some((remaining, left)) = self.remaining {
            if equality {
                let difference = subtract(lhs.clone(), rhs.clone());
                for offset in [0, 1] {
                    let expected = subtract(remaining.clone(), Expr::number(offset));
                    if difference == expected || difference == subtract(zero.clone(), expected) {
                        return Some((left == offset) == (cond == Cond::Eq));
                    }
                }
            } else if !matches!(cond, Cond::Lt | Cond::Le | Cond::Gt | Cond::Ge) {
                if *lhs == *remaining && *rhs == zero {
                    return holds(left, 0);
                }
                if *rhs == *remaining && *lhs == zero {
                    return holds(0, left);
                }
                // The count against the number of bytes compared.
                if let Some(count) = &self.model.count {
                    let compared = subtract(count.clone(), remaining.clone());
                    if *lhs == *count && *rhs == compared {
                        return holds(left, 0);
                    }
                    if *rhs == *count && *lhs == compared {
                        return holds(0, left);
                    }
                }
            }
        }
        holds(self.constant(lhs)?, self.constant(rhs)?)
    }

    fn constant(&self, value: &Expr) -> Option<u64> {
        match value {
            Expr::Const(value, _) => Some(*value),
            Expr::Select(select) => {
                let Select {
                    cond,
                    lhs,
                    rhs,
                    then,
                    els,
                    ..
                } = &**select;
                self.constant(if self.predicate(*cond, lhs, rhs)? {
                    then
                } else {
                    els
                })
            }
            Expr::Bin {
                op,
                width,
                lhs,
                rhs,
            } => {
                let lhs = Expr::number(self.constant(lhs)?);
                match Expr::op(*op, *width, lhs, Expr::number(self.constant(rhs)?)) {
                    Expr::Const(value, _) => Some(value),
                    _ => None,
                }
            }
            Expr::SignExtend { value, width } => Some(vlk_ir::ir::semantics::sign_extend(
                self.constant(value)?,
                u32::from(*width) * 8,
            ) as u64),
            // The byte the search or the comparison ends with.
            Expr::Load { .. } => {
                let (side, position) = self.position(value)?;
                (self.bytes[position][side] == 0).then_some(0)
            }
            _ => None,
        }
    }

    fn holds(&self, tests: &[Test]) -> Option<bool> {
        for test in tests {
            if self.predicate(test.cond, &test.lhs, &test.rhs)? != test.holds {
                return Some(false);
            }
        }
        Some(true)
    }

    fn only<'p>(&self, paths: &'p [Path]) -> Option<&'p Path> {
        let mut only = None;
        for path in paths {
            if self.holds(&path.state.tests)? && only.replace(path).is_some() {
                return None;
            }
        }
        only
    }
}

/// How control leaves for one class, and what the registers read afterwards hold.
#[derive(Clone, PartialEq)]
struct Exit {
    flow: Flow,
    values: BTreeMap<RegisterIndex, (Expr, u8)>,
}

type Exits = Vec<(Class, Exit)>;

/// The code to replace and all that is known of it.
struct Search<'a> {
    paths: Vec<Path>,
    /// What holds before the loop, and so before each iteration of the places it has reached.
    known: Vec<Test>,
    live: &'a BTreeSet<RegisterIndex>,
    iteration: RegisterIndex,
}

impl Search<'_> {
    /// The value at an exit at which the call ends `position` places after the string's
    /// `iteration`th: as a constant, or by the number of places the string was followed,
    /// for which `iteration` stands from here on.
    fn value(&self, case: &Case<'_>, value: &Expr, position: u64) -> Option<Expr> {
        if let Some(value) = case.constant(value) {
            return Some(Expr::number(value));
        }
        let passed = Expr::reg(self.iteration, 64);
        let base = subtract(value.clone(), passed.clone());
        if self.free(&base) {
            return Some(subtract(add(base, passed), Expr::number(position)));
        }
        self.free(value).then(|| value.clone())
    }

    fn free(&self, value: &Expr) -> bool {
        !vlk_ir::ir::visit::reads_memory(value)
            && vlk_ir::ir::visit::count_register(value, self.iteration) == 0
    }

    fn exit(&self, case: &Case<'_>, path: &Path, position: u64) -> Option<Exit> {
        let flow = match &path.flow {
            Flow::Return(value) => Flow::Return(self.value(case, value, position)?),
            flow => match &path.branch {
                Some(test) => Flow::Branch(case.predicate(test.cond, &test.lhs, &test.rhs)?),
                None => flow.clone(),
            },
        };
        let values = self
            .live
            .iter()
            .map(|index| {
                let (value, width) = path.state.values.get(index)?;
                let value = path.state.written.contains(index).then_some(value)?;
                Some((*index, (self.value(case, value, position)?, *width)))
            })
            .collect::<Option<_>>()?;
        Some(Exit { flow, values })
    }

    /// The exit of each class, if every iteration does what `model` does.
    fn exits(&self, model: &Model) -> Option<Exits> {
        let iteration = Expr::reg(self.iteration, 64);
        let sources: Vec<Expr> = model
            .sources
            .iter()
            .map(|source| add(source.clone(), iteration.clone()))
            .collect();
        let left = model
            .count
            .as_ref()
            .map(|count| subtract(count.clone(), iteration));
        let counts: &[u64] = if model.count.is_some() {
            &[0, 1, 2, 3]
        } else {
            &[3]
        };
        let bounded = |remaining: u64| model.count.is_some() && remaining == 0;
        let holds = |test: &Test, pair: [u64; 2], remaining: u64| {
            Case {
                model,
                sources: &model.sources,
                bytes: &[pair],
                remaining: model.count.as_ref().map(|count| (count, remaining)),
            }
            .holds(std::slice::from_ref(test))
        };
        let mut known = self.known.clone();
        known.retain(|test| {
            counts.iter().all(|remaining| {
                (model.pairs().iter()).all(|pair| holds(test, *pair, *remaining).is_some())
            })
        });
        'known: loop {
            let mut exits = Exits::new();
            for remaining in counts {
                for pair in model.pairs() {
                    if (known.iter()).any(|test| holds(test, *pair, *remaining) == Some(false)) {
                        continue;
                    }
                    let class = model.class(*pair, bounded(*remaining));
                    for next in model.pairs() {
                        if model.target.is_some() && (pair[1] == 0) != (next[1] == 0) {
                            continue;
                        }
                        let following = remaining.saturating_sub(1);
                        let case = Case {
                            model,
                            sources: &sources,
                            bytes: &[*pair, *next],
                            remaining: left.as_ref().map(|left| (left, *remaining)),
                        };
                        let path = case.only(&self.paths)?;
                        if path.flow == Flow::Continue {
                            if class.is_some() {
                                return None;
                            }
                            // What the next iteration may start without says nothing of
                            // the loop.
                            let kept = known.len();
                            known.retain(|test| holds(test, *next, following) == Some(true));
                            if known.len() < kept {
                                continue 'known;
                            }
                            continue;
                        }
                        let (class, position) = match class {
                            Some(class) => (class, 0),
                            None => (model.class(*next, bounded(following))?, 1),
                        };
                        agree(&mut exits, class, self.exit(&case, path, position)?)?;
                    }
                }
            }
            return Some(exits);
        }
    }

    /// The exit of each class, if the paths compare `bytes` bytes one after the other.
    fn chain(&self, model: &Model, bytes: usize) -> Option<Exits> {
        let mut exits = Exits::new();
        let mut seen = vec![[1, 1]; bytes];
        for position in 0..bytes {
            for pair in model.pairs() {
                seen[position] = *pair;
                let class = match model.class(*pair, false) {
                    Some(class) => class,
                    None if position + 1 == bytes => Class::Equal,
                    None => continue,
                };
                let case = Case {
                    model,
                    sources: &model.sources,
                    bytes: &seen[..=position],
                    remaining: None,
                };
                let path = case.only(&self.paths)?;
                agree(&mut exits, class, self.exit(&case, path, 0)?)?;
            }
            seen[position] = [1, 1];
        }
        Some(exits)
    }

    /// The addresses of the bytes read once `passed` bytes are, each as the first of a run
    /// and the offsets from it.
    fn sources(&self, passed: &Expr) -> Option<Vec<(Expr, BTreeSet<u64>)>> {
        let mut addresses: Vec<&Expr> = Vec::new();
        let mut looked_at: Vec<&Expr> = Vec::new();
        for path in &self.paths {
            addresses.extend(&path.state.reads);
            looked_at.extend(
                path.state
                    .tests
                    .iter()
                    .chain(&path.branch)
                    .flat_map(Test::comparisons)
                    .flatten(),
            );
        }
        for value in looked_at {
            if let Expr::Load { addr, .. } = value {
                addresses.push(addr);
            }
        }
        let mut runs: Vec<(Expr, BTreeSet<u64>)> = Vec::new();
        for address in addresses {
            let start = subtract(address.clone(), passed.clone());
            if !self.free(&start) {
                return None;
            }
            let run = runs.iter_mut().find_map(|(first, offsets)| {
                match subtract(start.clone(), first.clone()) {
                    Expr::Const(offset, _) => Some((offset, offsets)),
                    _ => None,
                }
            });
            match run {
                Some((offset, offsets)) => {
                    offsets.insert(offset);
                }
                None => runs.push((start, BTreeSet::from([0]))),
            }
        }
        // A byte tested before the loop is the first of the string whose next byte the
        // loop reads first.
        let before = self
            .known
            .iter()
            .flat_map(|test| [&test.lhs, &test.rhs])
            .filter_map(|side| match side {
                Expr::Load { addr, .. } => Some(addr),
                _ => None,
            });
        for address in before {
            for (first, offsets) in &mut runs {
                let lowest = offsets.iter().map(|offset| *offset as i64).min()?;
                if subtract(*address.clone(), first.clone()) == Expr::number((lowest - 1) as u64) {
                    offsets.insert((lowest - 1) as u64);
                }
            }
        }
        // Offsets below the first one seen wrap around.
        for (first, offsets) in &mut runs {
            let lowest = offsets.iter().map(|offset| *offset as i64).min()?;
            *first = add(first.clone(), Expr::number(lowest as u64));
            *offsets = offsets
                .iter()
                .map(|offset| offset.wrapping_sub(lowest as u64))
                .collect();
        }
        Some(runs)
    }

    /// The numbers of bytes the tests of the loop may count down from or up to.
    fn counts(&self) -> Vec<Expr> {
        let passed = Expr::reg(self.iteration, 64);
        let mut counts = Vec::new();
        let tests = self.paths.iter().flat_map(|path| &path.state.tests);
        for [lhs, rhs] in tests.flat_map(Test::comparisons) {
            if [lhs, rhs].into_iter().any(vlk_ir::ir::visit::reads_memory) {
                continue;
            }
            for (a, b) in [(lhs, rhs), (rhs, lhs)] {
                let count = add(subtract(a.clone(), b.clone()), passed.clone());
                for count in [count.clone(), add(count, Expr::number(1))] {
                    if self.free(&count)
                        && !matches!(count, Expr::Const(..))
                        && !counts.contains(&count)
                    {
                        counts.push(count);
                    }
                }
            }
        }
        counts
    }

    /// The bytes the loop compares with the one it reads.
    fn targets(&self) -> Vec<Expr> {
        let mut targets = Vec::new();
        let tests = self.paths.iter().flat_map(|path| &path.state.tests);
        for [lhs, rhs] in tests.flat_map(Test::comparisons) {
            for (a, b) in [(lhs, rhs), (rhs, lhs)] {
                if matches!(a, Expr::Load { .. })
                    && *b != Expr::number(0)
                    && byte(b)
                    && self.free(b)
                    && !targets.contains(b)
                {
                    targets.push(b.clone());
                }
            }
        }
        targets
    }

    fn recognized(&self) -> Option<(Model, Exits)> {
        let runs = self.sources(&Expr::reg(self.iteration, 64))?;
        if runs
            .iter()
            .any(|(_, offsets)| offsets.iter().any(|offset| *offset > 1))
        {
            return None;
        }
        let sources: Vec<Expr> = runs.into_iter().map(|(first, _)| first).collect();
        let (targets, counts) = match sources.len() {
            1 => {
                let mut targets: Vec<_> = self.targets().into_iter().map(Some).collect();
                targets.push(None);
                (targets, vec![None])
            }
            2 => {
                let mut counts: Vec<_> = self.counts().into_iter().map(Some).collect();
                counts.push(None);
                (vec![None], counts)
            }
            _ => return None,
        };
        targets.iter().find_map(|target| {
            counts.iter().find_map(|count| {
                let model = Model {
                    sources: sources.clone(),
                    target: target.clone(),
                    count: count.clone(),
                };
                let exits = self.exits(&model)?;
                Some((model, exits))
            })
        })
    }

    fn recognized_chain(&self) -> Option<(Model, Exits)> {
        let runs = self.sources(&Expr::number(0))?;
        let [(first, offsets), (second, others)] = &runs[..] else {
            return None;
        };
        let bytes = offsets.len();
        if !(2..=CHAIN).contains(&bytes)
            || offsets != others
            || !offsets.iter().copied().eq(0..bytes as u64)
        {
            return None;
        }
        let model = Model {
            sources: vec![first.clone(), second.clone()],
            target: None,
            count: Some(Expr::number(bytes as u64)),
        };
        let exits = self.chain(&model, bytes)?;
        Some((model, exits))
    }
}

fn agree(exits: &mut Exits, class: Class, exit: Exit) -> Option<()> {
    match exits.iter().find(|(known, _)| *known == class) {
        Some((_, known)) if *known != exit => None,
        Some(_) => Some(()),
        None => {
            exits.push((class, exit));
            Some(())
        }
    }
}

/// The condition of `call` against zero that holds for the classes `chosen` names.
fn condition(chosen: impl Fn(Class) -> bool, find: bool) -> Option<Cond> {
    if find {
        return match (chosen(Class::Found), chosen(Class::Equal)) {
            (true, false) => Some(Cond::Ne),
            (false, true) => Some(Cond::Eq),
            _ => None,
        };
    }
    match [Class::Less, Class::Equal, Class::Greater].map(chosen) {
        [false, true, false] => Some(Cond::Eq),
        [true, false, true] => Some(Cond::Ne),
        [true, false, false] => Some(Cond::Lt),
        [true, true, false] => Some(Cond::Le),
        [false, false, true] => Some(Cond::Gt),
        [false, true, true] => Some(Cond::Ge),
        _ => None,
    }
}

/// The value that is each of `values` for its class.
fn chosen(model: &Model, values: &[(Class, Expr)], iteration: RegisterIndex) -> Option<Expr> {
    let (_, first) = values.first()?;
    let call = model.call();
    if values.iter().all(|(_, value)| value == first) {
        return Some(match (&model.target, &model.sources[..]) {
            (None, [_]) => substituted(first, iteration, &call),
            _ if vlk_ir::ir::visit::count_register(first, iteration) != 0 => return None,
            _ => first.clone(),
        });
    }
    let of = |class| {
        values
            .iter()
            .find(|(known, _)| *known == class)
            .map(|(_, value)| value)
    };
    // A search gives the place it ends at, or null.
    if model.target.is_some()
        && of(Class::Equal) == Some(&Expr::number(0))
        && of(Class::Found) == Some(&add(model.sources[0].clone(), Expr::reg(iteration, 64)))
    {
        return Some(call);
    }
    if values
        .iter()
        .any(|(_, value)| vlk_ir::ir::visit::count_register(value, iteration) != 0)
    {
        return None;
    }
    let select = |cond: Cond, then: &Expr, els: &Expr| {
        Expr::select(
            cond,
            model.width(),
            call.clone(),
            Expr::number(0),
            then.clone(),
            els.clone(),
        )
    };
    let cond = condition(
        |class| of(class).is_none_or(|value| value == first),
        model.target.is_some(),
    );
    let (_, other) = values.iter().find(|(_, value)| value != first)?;
    if values
        .iter()
        .all(|(_, value)| value == first || value == other)
    {
        return Some(select(cond?, first, other));
    }
    // Only the sign of a comparison is known.
    let (Expr::Const(less, _), Expr::Const(0, _), Expr::Const(greater, _)) =
        (of(Class::Less)?, of(Class::Equal)?, of(Class::Greater)?)
    else {
        return None;
    };
    let sign = |cond| select(cond, &Expr::number(1), &Expr::number(0));
    let order = |first, second| Expr::bin(BinOp::Sub, sign(first), sign(second));
    let minus_one = |value: u64| matches!(value, u64::MAX | 0xffff_ffff);
    if minus_one(*less) && *greater == 1 {
        Some(order(Cond::Gt, Cond::Lt))
    } else if *less == 1 && minus_one(*greater) {
        Some(order(Cond::Lt, Cond::Gt))
    } else {
        None
    }
}

/// `value`, a sum, with `by` in place of a register.
fn substituted(value: &Expr, register: RegisterIndex, by: &Expr) -> Expr {
    let base = subtract(value.clone(), Expr::reg(register, 64));
    if vlk_ir::ir::visit::count_register(&base, register) != 0 {
        return value.clone();
    }
    // The call comes first, as in `strlen(s) + 1`.
    match base {
        Expr::Const(0, _) => by.clone(),
        Expr::Const(offset, _) if (offset as i64) < 0 => {
            Expr::bin(BinOp::Sub, by.clone(), Expr::number(offset.wrapping_neg()))
        }
        base @ Expr::Const(..) => Expr::bin(BinOp::Add, by.clone(), base),
        base => Expr::bin(BinOp::Add, base, by.clone()),
    }
}

/// The statements that do for every class what its exit does. `branches` are the bodies of
/// the `if` the exits decide.
fn replacement(
    model: &Model,
    exits: &Exits,
    iteration: RegisterIndex,
    branches: Option<(Vec<Node>, Vec<Node>)>,
    at: Option<u64>,
) -> Option<Vec<Node>> {
    let (_, any) = exits.first()?;
    let mut assigned: Vec<(RegRef, Expr)> = Vec::new();
    // A search for the end of a string gives the others from the first.
    let mut length: Option<(RegisterIndex, Expr)> = None;
    let from_length = |value: Expr, length: &Option<(RegisterIndex, Expr)>| match length {
        Some((_, passed)) if vlk_ir::ir::visit::reads_register(&value, iteration) => {
            add(subtract(value, Expr::reg(iteration, 64)), passed.clone())
        }
        _ => value,
    };
    for (index, (_, width)) in &any.values {
        let values: Vec<(Class, Expr)> = exits
            .iter()
            .map(|(class, exit)| {
                let (value, _) = exit.values.get(index).filter(|(_, other)| other == width)?;
                Some((*class, from_length(value.clone(), &length)))
            })
            .collect::<Option<_>>()?;
        let value = chosen(model, &values, iteration)?;
        if length.is_none()
            && model.name() == "strlen"
            && vlk_ir::ir::visit::reads_register(&values[0].1, iteration)
        {
            let base = subtract(values[0].1.clone(), Expr::reg(iteration, 64));
            if *width == 64 && !vlk_ir::ir::visit::reads_register(&base, *index) {
                length = Some((*index, subtract(Expr::reg(*index, 64), base)));
            }
        }
        assigned.push((
            RegRef {
                index: *index,
                width: *width,
            },
            value,
        ));
    }
    let mut last = Vec::new();
    let flows: Vec<&Flow> = exits.iter().map(|(_, exit)| &exit.flow).collect();
    if flows.iter().all(|flow| matches!(flow, Flow::Return(_))) {
        let values: Vec<(Class, Expr)> = exits
            .iter()
            .filter_map(|(class, exit)| match &exit.flow {
                Flow::Return(value) => Some((*class, from_length(value.clone(), &length))),
                _ => None,
            })
            .collect();
        last.push(Node::Stmt(Stmt {
            at,
            kind: StmtKind::Ret {
                instruction: None,
                value: chosen(model, &values, iteration)?,
            },
        }));
    } else {
        let body = |flow: &Flow| {
            Some(match (flow, &branches) {
                (Flow::Leave, _) => Vec::new(),
                (Flow::Goto(target), _) => vec![Node::Stmt(Stmt {
                    at,
                    kind: StmtKind::Br { target: *target },
                })],
                (Flow::Return(value), _)
                    if !vlk_ir::ir::visit::reads_register(value, iteration) =>
                {
                    vec![Node::Stmt(Stmt {
                        at,
                        kind: StmtKind::Ret {
                            instruction: None,
                            value: value.clone(),
                        },
                    })]
                }
                (Flow::Branch(true), Some((then, _))) => then.clone(),
                (Flow::Branch(false), Some((_, els))) => els.clone(),
                _ => return None,
            })
        };
        let first = *flows.first()?;
        match flows.iter().find(|flow| **flow != first) {
            None => last = body(first)?,
            Some(other) => {
                if flows.iter().any(|flow| *flow != first && flow != other) {
                    return None;
                }
                // An empty branch is the second one.
                let first = if body(first)?.is_empty() {
                    *other
                } else {
                    first
                };
                let other = flows.iter().find(|flow| **flow != first)?;
                let cond = condition(
                    |class| {
                        exits
                            .iter()
                            .find(|(known, _)| *known == class)
                            .is_none_or(|(_, exit)| exit.flow == *first)
                    },
                    model.target.is_some(),
                )?;
                last.push(Node::If {
                    width: model.width(),
                    cond,
                    lhs: model.call(),
                    rhs: Expr::number(0),
                    then: body(first)?,
                    els: body(other)?,
                    at,
                });
            }
        }
    }
    let tail: Vec<&Expr> = last
        .first()
        .filter(|_| branches.is_none() || !assigned.is_empty())
        .into_iter()
        .flat_map(Node::operands)
        .collect();
    if assigned
        .iter()
        .map(|(_, value)| value)
        .chain(tail.iter().copied())
        .filter(|value| calls_string_function(value))
        .count()
        > 1
    {
        return None;
    }
    let ordered = ordered(assigned, length.map(|(index, _)| index))?;
    // What the last statement reads was meant before the assignments.
    if ordered.iter().any(|(dest, _)| {
        tail.iter().any(|value| {
            calls_string_function(value) && vlk_ir::ir::visit::reads_register(value, dest.index)
        })
    }) {
        return None;
    }
    let mut nodes: Vec<Node> = ordered
        .into_iter()
        .map(|(dest, value)| {
            Node::Stmt(Stmt {
                at,
                kind: StmtKind::Assign { dest, value },
            })
        })
        .collect();
    nodes.extend(last);
    Some(nodes)
}

/// The assignments, which all start from the same values, one after the other: `first`
/// before those that read it, and each other register read before it is written.
fn ordered(
    mut assigned: Vec<(RegRef, Expr)>,
    first: Option<RegisterIndex>,
) -> Option<Vec<(RegRef, Expr)>> {
    let mut ordered = Vec::new();
    if let Some(first) = first
        && let Some(at) = assigned.iter().position(|(dest, _)| dest.index == first)
    {
        ordered.push(assigned.remove(at));
    }
    while !assigned.is_empty() {
        let next = assigned.iter().position(|(dest, _)| {
            assigned.iter().all(|(other, value)| {
                other == dest || !vlk_ir::ir::visit::reads_register(value, dest.index)
            })
        })?;
        ordered.push(assigned.remove(next));
    }
    Some(ordered)
}

struct Rewrite<'a, 'c> {
    ctx: &'a Ctx<'c>,
    /// Some loop or branch of the function reads a `volatile` object.
    volatile: bool,
    iteration: RegisterIndex,
    counts: FxHashMap<RegisterIndex, usize>,
    calls: Vec<InlineFunction>,
    /// Registers the replaced code wrote or read, whose values may have no reader left.
    replaced: FxHashSet<RegisterIndex>,
}

impl Rewrite<'_, '_> {
    fn sequence(&mut self, nodes: &mut Vec<Node>, mut state: State) {
        let mut at = 0;
        while at < nodes.len() {
            if let Some((new, consumed)) = self.replaced(&nodes[at..], &state) {
                let inserted = new.len();
                let guarded = at > 0 && returns_length_of_empty(&nodes[at - 1], &new);
                let start = at - usize::from(guarded);
                nodes.splice(start..at + consumed, new);
                at = start;
                // The bodies of an `if` the loop decided are still to be looked at.
                for node in &mut nodes[at..at + inserted] {
                    for body in node.bodies_mut() {
                        self.sequence(body, State::default());
                    }
                }
                at += inserted;
                state = State::default();
                continue;
            }
            state = self.passed(&mut nodes[at], state);
            at += 1;
        }
    }

    /// What is known after `node`, whose bodies are rewritten.
    fn passed(&mut self, node: &mut Node, mut state: State) -> State {
        match node {
            Node::Stmt(Stmt {
                kind: StmtKind::Assign { dest, value, .. },
                ..
            }) => match state.assign(*dest, value) {
                Some(()) => state,
                None => State::default(),
            },
            Node::If {
                cond,
                width,
                lhs,
                rhs,
                then,
                els,
                ..
            } => {
                let test = state.test(*cond, *width, lhs, rhs);
                let known = |holds| {
                    test.clone().map_or_else(State::default, |test| {
                        let mut state = state.clone();
                        state.tests.extend(test.holding(holds).parts());
                        state
                    })
                };
                let (taken, passed) = (known(true), known(false));
                self.sequence(then, taken.clone());
                self.sequence(els, passed.clone());
                if els.is_empty() && node::ends(then) {
                    passed
                } else if then.is_empty() && node::ends(els) {
                    taken
                } else {
                    State::default()
                }
            }
            _ => {
                for body in node.bodies_mut() {
                    self.sequence(body, State::default());
                }
                State::default()
            }
        }
    }

    /// What replaces the first of `nodes`, and how many of them that takes.
    fn replaced(&mut self, nodes: &[Node], state: &State) -> Option<(Vec<Node>, usize)> {
        let looped = matches!(
            nodes[0],
            Node::While { .. } | Node::DoWhile { .. } | Node::Forever { .. }
        );
        if !looped && !matches!(nodes[0], Node::If { .. }) {
            return None;
        }
        if self.volatile && node::any(&nodes[..1], &|node| reads_volatile(node, self.ctx)) {
            return None;
        }
        let start = state.restarted();
        if !looped {
            let mut paths = Vec::new();
            let before = State {
                values: start.values,
                ..State::default()
            };
            execute(Following::only(nodes), before, &mut paths, &mut {
                STATEMENTS
            })?;
            if paths
                .iter()
                .any(|path| !matches!(path.flow, Flow::Return(_)))
            {
                return None;
            }
            return self.with(paths, start.tests, nodes, nodes.len(), false);
        }
        let iteration = self.iteration;
        let paths = || induction(&nodes[0], &start.values, iteration);
        let rest = &nodes[1..];
        let first = paths()?;
        if let Some(returning) = followed(first, |path, paths| {
            execute(Following::only(rest), path.state, paths, &mut {
                STATEMENTS
            })
        })
        .filter(|paths| {
            paths
                .iter()
                .all(|path| matches!(path.flow, Flow::Continue | Flow::Return(_)))
        }) && let Some(replacement) =
            self.with(returning, start.tests.clone(), nodes, nodes.len(), true)
        {
            return Some(replacement);
        }
        let assignments = rest
            .iter()
            .take_while(|node| {
                matches!(
                    node,
                    Node::Stmt(Stmt {
                        kind: StmtKind::Assign { .. },
                        ..
                    })
                )
            })
            .count();
        if let Some(Node::If {
            cond,
            width,
            lhs,
            rhs,
            ..
        }) = rest.get(assignments)
            && let Some(branching) = followed(paths()?, |mut path, paths| {
                for node in &rest[..assignments] {
                    if let Node::Stmt(Stmt {
                        kind: StmtKind::Assign { dest, value, .. },
                        ..
                    }) = node
                    {
                        path.state.assign(*dest, value)?;
                    }
                }
                path.branch = Some(path.state.test(*cond, *width, lhs, rhs)?);
                paths.push(path);
                Some(())
            })
            && let Some(replacement) =
                self.with(branching, start.tests.clone(), nodes, assignments + 2, true)
        {
            return Some(replacement);
        }
        self.with(paths()?, start.tests, nodes, 1, true)
    }

    fn with(
        &mut self,
        paths: Vec<Path>,
        known: Vec<Test>,
        nodes: &[Node],
        consumed: usize,
        looped: bool,
    ) -> Option<(Vec<Node>, usize)> {
        let branches = match &nodes[consumed - 1] {
            Node::If { then, els, .. }
                if looped && consumed > 1 && paths.iter().any(|path| path.branch.is_some()) =>
            {
                Some((then.clone(), els.clone()))
            }
            _ => None,
        };
        let mut inside = node::read_counts(&nodes[..consumed]);
        let read: Vec<RegisterIndex> = inside.keys().copied().collect();
        if let Some((then, els)) = &branches {
            for (register, count) in node::read_counts(then)
                .into_iter()
                .chain(node::read_counts(els))
            {
                if let Some(inside) = inside.get_mut(&register) {
                    *inside -= count;
                }
            }
        }
        // Nothing is read after a return.
        let returns = paths
            .iter()
            .all(|path| matches!(path.flow, Flow::Continue | Flow::Return(_)));
        let live: BTreeSet<RegisterIndex> = paths
            .iter()
            .filter(|_| !returns)
            .flat_map(|path| path.state.written.iter().copied())
            .filter(|register| {
                self.counts.get(register).copied().unwrap_or(0)
                    > inside.get(register).copied().unwrap_or(0)
            })
            .collect();
        let written: Vec<RegisterIndex> = paths
            .iter()
            .flat_map(|path| path.state.written.iter().copied())
            .collect();
        let search = Search {
            paths,
            known,
            live: &live,
            iteration: self.iteration,
        };
        let (model, exits) = if looped {
            search.recognized()?
        } else {
            search.recognized_chain()?
        };
        if is_current_function(model.name(), self.ctx) {
            return None;
        }
        let new = replacement(&model, &exits, self.iteration, branches, nodes[0].origin())?;
        self.calls.push(InlineFunction {
            function: model.name().to_owned(),
            bytes: match model.count {
                Some(Expr::Const(bytes, _)) => Some(bytes),
                _ => None,
            },
        });
        self.replaced.extend(written);
        self.replaced.extend(read);
        Some((new, consumed))
    }
}

/// Whether `guard` returns for the empty string what `new`, which asks for the length of
/// that string, returns for it as well.
fn returns_length_of_empty(guard: &Node, new: &[Node]) -> bool {
    fn emptied(value: &mut Expr, string: &Expr) -> bool {
        if let Expr::Apply {
            op: Operation::String(StringFunction::Length),
            args,
        } = value
            && subtract(args[0].clone(), string.clone()) == Expr::number(0)
        {
            *value = Expr::number(0);
            return true;
        }
        vlk_ir::ir::visit::children_mut(value)
            .into_iter()
            .any(|child| emptied(child, string))
    }
    let returned = |nodes: &[Node]| match nodes {
        [
            Node::Stmt(Stmt {
                kind: StmtKind::Ret { value, .. },
                ..
            }),
        ] => Some(value.clone()),
        _ => None,
    };
    let Node::If {
        cond: Cond::Eq,
        lhs: Expr::Load { addr, width: 1, .. },
        rhs: Expr::Const(0, _),
        then,
        els,
        ..
    } = guard
    else {
        return false;
    };
    let (Some(empty), Some(mut result)) = (returned(then), returned(new)) else {
        return false;
    };
    els.is_empty() && emptied(&mut result, addr) && sum(result) == sum(empty)
}

/// Whether `node` is a loop or an `if`.
fn branches(node: &Node) -> bool {
    matches!(
        node,
        Node::If { .. } | Node::While { .. } | Node::DoWhile { .. } | Node::Forever { .. }
    )
}

/// Whether a loop or an `if` of `nodes`, at any depth, reads a `volatile` object.
fn branches_read_volatile(nodes: &[Node], ctx: &Ctx<'_>) -> bool {
    nodes.iter().any(|node| {
        if branches(node) {
            node::any(std::slice::from_ref(node), &|node| {
                reads_volatile(node, ctx)
            })
        } else {
            node.bodies().any(|body| branches_read_volatile(body, ctx))
        }
    })
}

fn reads_volatile(node: &Node, ctx: &Ctx<'_>) -> bool {
    node.operands()
        .flat_map(vlk_ir::ir::visit::loads)
        .any(|(address, _)| ctx.is_volatile(address))
}

fn calls_string_function(value: &Expr) -> bool {
    matches!(
        value,
        Expr::Apply {
            op: Operation::String(_),
            ..
        }
    ) || vlk_ir::ir::visit::children(value)
        .into_iter()
        .any(calls_string_function)
}

/// The paths, each that leaves the loop taken on by `follow`.
fn followed(
    paths: Vec<Path>,
    follow: impl Fn(Path, &mut Vec<Path>) -> Option<()>,
) -> Option<Vec<Path>> {
    let mut followed = Vec::new();
    for path in paths {
        if path.flow == Flow::Leave {
            follow(path, &mut followed)?;
        } else {
            followed.push(path);
        }
    }
    Some(followed)
}

/// Replaces every loop of `nodes` that does what a string function does by a call of it, and
/// gives the calls.
pub(super) fn rewrite(
    ir: &FunctionIr,
    nodes: &mut Vec<Node>,
    ctx: &Ctx<'_>,
) -> Vec<InlineFunction> {
    // Addresses are sums modulo 2^64.
    if vlk_arch::arch::pointer_bytes(ctx.isa) != 8 || !node::any(nodes, &branches) {
        return Vec::new();
    }
    let Some(iteration) = vlk_ir::ir::visit::unused_temporaries(ir).first().copied() else {
        return Vec::new();
    };
    let _kept = ctx.memo.keep();
    let mut rewrite = Rewrite {
        ctx,
        volatile: branches_read_volatile(nodes, ctx),
        iteration,
        counts: node::read_counts(nodes),
        calls: Vec::new(),
        replaced: FxHashSet::default(),
    };
    rewrite.sequence(nodes, State::default());
    let Rewrite {
        calls, replaced, ..
    } = rewrite;
    if !calls.is_empty() {
        let counts = node::read_counts(nodes);
        node::for_each_sequence(nodes, &mut |nodes| {
            nodes.retain(|node| {
                !matches!(node, Node::Stmt(Stmt { kind: StmtKind::Assign { dest, value, .. }, .. })
                    if replaced.contains(&dest.index)
                        && !counts.contains_key(&dest.index)
                        && !vlk_ir::ir::visit::faults(value)
                        && !reads_volatile(node, ctx))
            });
        });
    }
    calls
}

#[cfg(test)]
mod tests;
