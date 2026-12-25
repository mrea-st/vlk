//! Variables that hold a value in the x87 80-bit format between them: written
//! together and read together, two are one `long double`.

use rustc_hash::{FxHashMap, FxHashSet};
use vlk_arch::arch::RegisterIndex;

use super::structure::Node;
use vlk_ir::ir::visit::{children, for_each_write};
use vlk_ir::ir::{BinOp, Expr, ExtendedOp, FunctionIr, Operation, Stmt, StmtKind, VARIABLE_BASE};

/// Joins the two assignments of each such pair into one, and returns the variable
/// of the sign and exponent by that of the significand. Several of the latter may
/// go with one of the former, whose last writer then tells which.
/// `returned` gives the variables of the words of a `long double` that a call returns.
pub(super) fn join(
    ir: &FunctionIr,
    nodes: &mut Vec<Node>,
    returned: &dyn Fn(&Stmt) -> Option<[RegisterIndex; 2]>,
) -> FxHashMap<RegisterIndex, RegisterIndex> {
    if vlk_arch::arch::x87_registers(ir.isa).is_empty() {
        return FxHashMap::default();
    }
    gather(nodes);
    let returned = |stmt: &Stmt| {
        returned(stmt).filter(|[low, high]| low != high && *low.min(high) >= VARIABLE_BASE)
    };
    let mut pairs = Pairs::default();
    shown(nodes, &returned, &mut pairs.tops);
    pairs.collect(nodes, &returned);
    let parameters = ir.declaration.params.iter().map(|param| param.index);
    pairs.separate.extend(parameters);
    let mut joined = std::mem::take(&mut pairs.found);
    let wrong = mismatched(ir, &joined, &returned);
    joined.retain(|_, high| !wrong.contains(high));
    // What a pair that is none reads is read as halves.
    loop {
        let mut uses = Uses {
            joined: &joined,
            separate: pairs.separate.clone(),
        };
        uses.nodes(nodes);
        let separate = uses.separate;
        let before = joined.len();
        let apart: FxHashSet<RegisterIndex> = joined
            .iter()
            .filter(|(low, high)| separate.contains(low) || separate.contains(high))
            .map(|(_, high)| *high)
            .collect();
        joined.retain(|_, high| !apart.contains(high));
        if joined.len() == before {
            break;
        }
    }
    if !joined.is_empty() {
        rewrite(nodes, &joined);
    }
    joined
}

/// Brings the assignments of the two halves of a value together where the ones between
/// them neither set what the second reads nor use or set its variable.
fn gather(nodes: &mut [Node]) {
    let assigned = |node: &Node| match node {
        Node::Stmt(Stmt {
            kind: StmtKind::Assign { dest, value, .. },
            ..
        }) => Some((dest.index, value.clone())),
        _ => None,
    };
    for at in 0..nodes.len() {
        for body in nodes[at].bodies_mut() {
            gather(body);
        }
        let Some((first, half)) = assigned(&nodes[at]) else {
            continue;
        };
        if !matches!(half, Expr::Apply { .. } | Expr::Select { .. }) {
            continue;
        }
        let mut set = vec![first];
        let mut read = FxHashSet::default();
        for next in at + 1..nodes.len() {
            let Some((dest, value)) = assigned(&nodes[next]) else {
                break;
            };
            if extended(&half, &value) || extended(&value, &half) {
                if !read.contains(&dest)
                    && !set.contains(&dest)
                    && !set
                        .iter()
                        .any(|register| vlk_ir::ir::visit::reads_register(&value, *register))
                {
                    nodes[at + 1..=next].rotate_right(1);
                }
                break;
            }
            set.push(dest);
            vlk_ir::ir::visit::collect_reads(&value, &mut read);
        }
    }
}

/// The variables two assignments write one after the other as the halves of a
/// value, with those halves. The sign and exponent come second, or first where the
/// halves show themselves as those of one value.
fn written<'a>(first: &'a Stmt, second: &'a Stmt) -> Option<([RegisterIndex; 2], [&'a Expr; 2])> {
    if let (
        Stmt {
            kind: StmtKind::Assign {
                dest, value: top, ..
            },
            ..
        },
        Stmt {
            kind: StmtKind::Assign { value, .. },
            ..
        },
    ) = (first, second)
        && extended(value, top)
        && !vlk_ir::ir::visit::reads_register(value, dest.index)
    {
        return halves(second, first);
    }
    halves(first, second)
        .filter(|([low, _], [_, top])| !vlk_ir::ir::visit::reads_register(top, *low))
}

fn halves<'a>(significand: &'a Stmt, top: &'a Stmt) -> Option<([RegisterIndex; 2], [&'a Expr; 2])> {
    let (
        Stmt {
            kind:
                StmtKind::Assign {
                    dest: low,
                    value: significand,
                    ..
                },
            ..
        },
        Stmt {
            kind:
                StmtKind::Assign {
                    dest: high,
                    value: top,
                    ..
                },
            ..
        },
    ) = (significand, top)
    else {
        return None;
    };
    (low.width == 64
        && high.width == 64
        && low.index != high.index
        && low.index.min(high.index) >= VARIABLE_BASE)
        .then_some(([low.index, high.index], [significand, top]))
}

fn written_at(nodes: &[Node], at: usize) -> Option<([RegisterIndex; 2], [&Expr; 2])> {
    match (nodes.get(at)?, nodes.get(at + 1)?) {
        (Node::Stmt(first), Node::Stmt(second)) => written(first, second),
        _ => None,
    }
}

/// Whether nothing but an extended value has these halves.
fn extended(significand: &Expr, top: &Expr) -> bool {
    match (significand, top) {
        (
            Expr::Apply {
                op: Operation::ExtendSignificand { from, .. },
                args,
            },
            Expr::Apply {
                op: Operation::ExtendTop(other),
                args: same,
            },
        ) => from == other && args == same,
        (
            Expr::Apply {
                op: Operation::Extended(low),
                args,
            },
            Expr::Apply {
                op: Operation::Extended(high),
                args: same,
            },
        ) => {
            args == same
                && match (low, high) {
                    (ExtendedOp::IntegerSignificand, ExtendedOp::IntegerTop) => true,
                    (ExtendedOp::Significand(op), ExtendedOp::Top(other)) => op == other,
                    _ => false,
                }
        }
        (
            Expr::Select { then, els, .. },
            Expr::Select {
                then: top_then,
                els: top_els,
                ..
            },
        ) => extended(then, top_then) && extended(els, top_els),
        (
            _,
            Expr::Bin {
                op: BinOp::Xor | BinOp::And,
                lhs,
                rhs,
                ..
            },
        ) if matches!(rhs.as_ref(), Expr::Const(0x8000 | 0x7fff, _)) => extended(significand, lhs),
        _ => false,
    }
}

/// The variables written as the sign and exponent of what shows itself as an
/// extended value, or read as those of one.
fn shown(nodes: &[Node], returned: Returned<'_>, tops: &mut FxHashSet<RegisterIndex>) {
    for (at, node) in nodes.iter().enumerate() {
        if let Node::Stmt(stmt) = node {
            tops.extend(returned(stmt).map(|[_, high]| high));
        }
        if let Some(([_, high], [significand, top])) = written_at(nodes, at)
            && extended(significand, top)
        {
            tops.insert(high);
        }
        let mut read = Vec::new();
        for operand in node.operands() {
            read_together(operand, &mut read);
        }
        tops.extend(read.into_iter().map(|[_, high]| high));
        for body in node.bodies() {
            shown(body, returned, tops);
        }
    }
}

/// The variables a call leaves the words of a `long double` in.
type Returned<'a> = &'a dyn Fn(&Stmt) -> Option<[RegisterIndex; 2]>;

#[derive(Default)]
struct Pairs {
    /// The variables some value shows to hold a sign and exponent.
    tops: FxHashSet<RegisterIndex>,
    /// The variable of the sign and exponent by the one written before it.
    found: FxHashMap<RegisterIndex, RegisterIndex>,
    separate: FxHashSet<RegisterIndex>,
}

impl Pairs {
    fn joins(&mut self, low: RegisterIndex, high: RegisterIndex) -> bool {
        let joins = self.tops.contains(&high)
            && !self.tops.contains(&low)
            && self.found.get(&low).is_none_or(|other| *other == high);
        if joins {
            self.found.insert(low, high);
        }
        joins
    }

    fn collect(&mut self, nodes: &[Node], returned: Returned<'_>) {
        let mut at = 0;
        while let Some(node) = nodes.get(at) {
            // The next assignment may belong to the one after it.
            let next_shown = written_at(nodes, at + 1)
                .is_some_and(|(_, [significand, top])| extended(significand, top));
            if let Some(([low, high], [significand, top])) = written_at(nodes, at)
                && (!next_shown || extended(significand, top))
                && self.joins(low, high)
            {
                at += 2;
                continue;
            }
            if let Node::Stmt(stmt) = node {
                let words = returned(stmt).filter(|[low, high]| self.joins(*low, *high));
                for_each_write(stmt, |register| {
                    if !words.is_some_and(|words| words.contains(&register)) {
                        self.separate.insert(register);
                    }
                });
            }
            for body in node.bodies() {
                self.collect(body, returned);
            }
            at += 1;
        }
    }
}

/// The variables of the sign and exponent that some read takes with another
/// significand than was last written with them.
fn mismatched(
    ir: &FunctionIr,
    joined: &FxHashMap<RegisterIndex, RegisterIndex>,
    returned: Returned<'_>,
) -> FxHashSet<RegisterIndex> {
    let mut lows: FxHashMap<RegisterIndex, usize> = FxHashMap::default();
    for high in joined.values() {
        *lows.entry(*high).or_default() += 1;
    }
    lows.retain(|_, count| *count > 1);
    let mut wrong = FxHashSet::default();
    if lows.is_empty() {
        return wrong;
    }
    // For each of them the significand written last; none where ways differ.
    type Last = FxHashMap<RegisterIndex, Option<RegisterIndex>>;
    let after = |last: &mut Last, stmts: &[Stmt], wrong: &mut FxHashSet<RegisterIndex>| {
        let mut at = 0;
        while let Some(stmt) = stmts.get(at) {
            let pair = stmts
                .get(at + 1)
                .and_then(|next| written(stmt, next))
                .filter(|([low, high], _)| joined.get(low) == Some(high));
            let length = 1 + usize::from(pair.is_some());
            let mut reads = Vec::new();
            for stmt in &stmts[at..at + length] {
                for operand in stmt.operands() {
                    read_together(operand, &mut reads);
                }
            }
            if let Some((_, [significand, top])) = pair {
                read_as_pair(significand, top, &mut reads);
            }
            for [low, high] in reads {
                if joined.get(&low) == Some(&high)
                    && lows.contains_key(&high)
                    && last.get(&high) != Some(&Some(low))
                {
                    wrong.insert(high);
                }
            }
            let written = pair
                .map(|(words, _)| words)
                .or_else(|| returned(stmt).filter(|[low, high]| joined.get(low) == Some(high)));
            if let Some([low, high]) = written {
                last.insert(high, Some(low));
            }
            at += length;
        }
    };
    let successors = vlk_ir::ir::cfg::Cfg::normal(&ir.code.blocks).successors;
    let mut entries: Vec<Option<Last>> = vec![None; ir.code.blocks.len()];
    let mut work = Vec::new();
    if !ir.code.blocks.is_empty() {
        entries[0] = Some(Last::default());
        work.push(0);
    }
    while let Some(index) = work.pop() {
        let mut last = entries[index].clone().expect("a block reached");
        after(
            &mut last,
            &ir.code.blocks[index].stmts,
            &mut FxHashSet::default(),
        );
        for &next in &successors[index] {
            let joined = match &entries[next] {
                None => last.clone(),
                Some(held) => lows
                    .keys()
                    .filter_map(|high| {
                        let here = held.get(high)?;
                        Some((
                            *high,
                            here.filter(|low| last.get(high) == Some(&Some(*low))),
                        ))
                    })
                    .collect(),
            };
            if entries[next].as_ref() != Some(&joined) {
                entries[next] = Some(joined);
                work.push(next);
            }
        }
    }
    for (block, entry) in ir.code.blocks.iter().zip(entries) {
        if let Some(mut last) = entry {
            after(&mut last, &block.stmts, &mut wrong);
        }
    }
    wrong
}

/// The pairs of variables `expr` reads as the halves of a value.
fn read_together(expr: &Expr, found: &mut Vec<[RegisterIndex; 2]>) {
    if let Some(args) = pairs(expr) {
        for pair in args.as_chunks::<2>().0 {
            read_as_pair(&pair[0], &pair[1], found);
        }
    }
    for child in children(expr) {
        read_together(child, found);
    }
}

fn read_as_pair(significand: &Expr, top: &Expr, found: &mut Vec<[RegisterIndex; 2]>) {
    match (significand, top) {
        (Expr::Reg { index: low, .. }, Expr::Reg { index: high, .. }) => {
            found.push([*low, *high]);
        }
        (
            Expr::Select { then, els, .. },
            Expr::Select {
                then: top_then,
                els: top_els,
                ..
            },
        ) => {
            read_as_pair(then, top_then, found);
            read_as_pair(els, top_els, found);
        }
        (
            _,
            Expr::Bin {
                op: BinOp::Xor | BinOp::And,
                lhs,
                ..
            },
        ) => read_as_pair(significand, lhs, found),
        _ => {}
    }
}

/// The arguments of an operation on extended values, two for each.
fn pairs(expr: &Expr) -> Option<&[Expr]> {
    match expr {
        Expr::Apply {
            op: Operation::RoundExtended(_) | Operation::LongDouble,
            args,
        } => Some(args),
        Expr::Apply {
            op: Operation::Extended(op),
            args,
        } if !matches!(op, ExtendedOp::IntegerSignificand | ExtendedOp::IntegerTop) => Some(args),
        _ => None,
    }
}

struct Uses<'a> {
    joined: &'a FxHashMap<RegisterIndex, RegisterIndex>,
    separate: FxHashSet<RegisterIndex>,
}

impl Uses<'_> {
    fn nodes(&mut self, nodes: &[Node]) {
        let mut at = 0;
        while let Some(node) = nodes.get(at) {
            if let Some(([low, high], [significand, top])) = written_at(nodes, at)
                && self.joined.get(&low) == Some(&high)
            {
                self.pair(significand, top);
                at += 2;
                continue;
            }
            for operand in node.operands() {
                self.expression(operand);
            }
            for body in node.bodies() {
                self.nodes(body);
            }
            at += 1;
        }
    }

    fn expression(&mut self, expr: &Expr) {
        if let Expr::Reg { index, .. } = expr {
            self.separate.insert(*index);
        } else if let Some(args) = pairs(expr) {
            for pair in args.as_chunks::<2>().0 {
                self.pair(&pair[0], &pair[1]);
            }
        } else {
            for child in children(expr) {
                self.expression(child);
            }
        }
    }

    fn pair(&mut self, significand: &Expr, top: &Expr) {
        match (significand, top) {
            (Expr::Reg { index: low, .. }, Expr::Reg { index: high, .. })
                if self.joined.get(low) == Some(high) => {}
            (
                _,
                Expr::Bin {
                    op: BinOp::Xor,
                    lhs,
                    rhs,
                    ..
                },
            ) if matches!(rhs.as_ref(), Expr::Const(0x8000, _)) => self.pair(significand, lhs),
            (
                _,
                Expr::Bin {
                    op: BinOp::And,
                    lhs,
                    rhs,
                    ..
                },
            ) if matches!(rhs.as_ref(), Expr::Const(0x7fff, _)) => self.pair(significand, lhs),
            (
                Expr::Select {
                    cond,
                    width,
                    lhs,
                    rhs,
                    then,
                    els,
                    ..
                },
                Expr::Select {
                    cond: other,
                    width: same_width,
                    lhs: same_lhs,
                    rhs: same_rhs,
                    then: top_then,
                    els: top_els,
                    ..
                },
            ) if cond == other && width == same_width && lhs == same_lhs && rhs == same_rhs => {
                self.expression(lhs);
                self.expression(rhs);
                self.pair(then, top_then);
                self.pair(els, top_els);
            }
            _ => {
                self.expression(significand);
                self.expression(top);
            }
        }
    }
}

fn rewrite(nodes: &mut Vec<Node>, joined: &FxHashMap<RegisterIndex, RegisterIndex>) {
    let mut at = 0;
    while at < nodes.len() {
        let whole = written_at(nodes, at)
            .filter(|([low, high], _)| joined.get(low) == Some(high))
            .map(|([low, _], halves)| (low, halves.map(Expr::clone).to_vec()));
        if let Some((low, halves)) = whole {
            nodes.remove(at + 1);
            if let Node::Stmt(Stmt {
                kind: StmtKind::Assign { dest, value, .. },
                ..
            }) = &mut nodes[at]
            {
                dest.index = low;
                *value = Expr::apply(Operation::LongDouble, halves);
            }
        }
        for body in nodes[at].bodies_mut() {
            rewrite(body, joined);
        }
        at += 1;
    }
}
