//! Every block is emitted once inside the block that dominates it: one a single forward
//! edge reaches at the branch, a join after its dominator's code, and what a loop leaves
//! to after the loop. A back edge to a dominator makes a loop header.

use rustc_hash::{FxHashMap, FxHashSet};

use super::node::{self, NESTING, Node, continues_out};
use vlk_ir::ir::cfg::{Cfg, Dominators, Lists, reverse_postorder};
use vlk_ir::ir::{Block, Cond, Expr, FunctionIr, Stmt, StmtKind};

/// The natural loops, each named by its header.
pub(super) struct Loops {
    /// The header of the innermost loop around each block.
    innermost: Vec<Option<usize>>,
    /// For each header, the header of the loop around its loop.
    outer: Vec<Option<usize>>,
    /// When a walk of the loops from the outermost in enters and leaves each header.
    intervals: Vec<(usize, usize)>,
}

impl Loops {
    /// A loop is what reaches a branch back to its header without passing the header.
    pub(super) fn new(
        by_order: &[usize],
        predecessors: &Lists<usize>,
        dominates: impl Fn(usize, usize) -> bool,
    ) -> Loops {
        let count = predecessors.len();
        let mut innermost = vec![None; count];
        let mut outer = vec![None; count];
        // The outermost loop found so far around each block, or the block itself.
        let mut around: Vec<usize> = (0..count).collect();
        let find = |around: &mut [usize], mut block: usize| {
            while around[block] != block {
                around[block] = around[around[block]];
                block = around[block];
            }
            block
        };
        // A loop inside another has a later header.
        for header in by_order.iter().rev().copied() {
            let latches = predecessors[header].iter().copied();
            let mut pending: Vec<usize> =
                latches.filter(|latch| dominates(header, *latch)).collect();
            if pending.is_empty() {
                continue;
            }
            innermost[header] = Some(header);
            while let Some(block) = pending.pop() {
                let block = find(&mut around, block);
                if block == header {
                    continue;
                }
                let place = if innermost[block].is_none() {
                    &mut innermost
                } else {
                    &mut outer
                };
                place[block] = Some(header);
                around[block] = header;
                pending.extend(predecessors[block].iter().copied());
            }
        }
        let mut inside = vec![Vec::new(); count];
        let mut steps = Vec::new();
        for header in by_order.iter().copied() {
            if innermost[header] != Some(header) {
                continue;
            }
            match outer[header] {
                Some(outer) => inside[outer].push(header),
                None => steps.push((header, false)),
            }
        }
        let mut intervals = vec![(0, 0); count];
        let mut clock = 0;
        while let Some((header, done)) = steps.pop() {
            clock += 1;
            if done {
                intervals[header].1 = clock;
                continue;
            }
            intervals[header].0 = clock;
            steps.push((header, true));
            steps.extend(inside[header].iter().map(|header| (*header, false)));
        }
        Loops {
            innermost,
            outer,
            intervals,
        }
    }

    pub(super) fn around(&self, block: usize) -> Option<usize> {
        self.innermost[block]
    }

    pub(super) fn contains(&self, header: usize, block: usize) -> bool {
        self.innermost[block].is_some_and(|inner| {
            self.intervals[header].0 <= self.intervals[inner].0
                && self.intervals[inner].1 <= self.intervals[header].1
        })
    }

    /// The headers of the loops around `from` that `to` lies outside of, innermost first.
    pub(super) fn left(&self, from: usize, to: usize) -> impl Iterator<Item = usize> {
        std::iter::successors(self.innermost[from], |header| self.outer[*header])
            .take_while(move |header| !self.contains(*header, to))
    }
}

struct Graph<'a> {
    blocks: &'a [Block],
    index: FxHashMap<u64, usize>,
    successors: Lists<usize>,
    predecessors: Lists<usize>,
    /// Reverse-postorder number of each block.
    order: Vec<usize>,
    /// The blocks nothing dominates but the entry: exception handlers and
    /// targets of jumps not followed.
    roots: Vec<usize>,
    /// The dominators below a root before every block in `roots`, where
    /// block `b` is `b + 1`.
    forest: Dominators,
    /// The same from every return back, for what a path always comes to.
    returning: Dominators,
    /// Dominator-tree children, in reverse postorder.
    children: Vec<Vec<usize>>,
    /// Entered by more than one forward edge.
    joins: Vec<bool>,
    loops: Loops,
    /// What the loop of each header leaves to that its blocks dominate.
    leaving: FxHashMap<usize, Vec<usize>>,
    /// Blocks that stand at the branch entering them though they lie outside its
    /// loop, or though another case of the switch enters them too.
    placed: FxHashSet<usize>,
    /// Short ends that several branches share, which stand after everything else.
    aside: FxHashSet<usize>,
    /// Exits of a loop that stand in it, behind the switch that leads to them.
    behind: FxHashSet<usize>,
    /// How many statements stand in the blocks each block dominates.
    sizes: Vec<usize>,
}

/// The graph with a root of its own that leads to `tops`, where block `b` is `b + 1`.
fn below_root(successors: &Lists<usize>, tops: &[usize]) -> Lists<usize> {
    std::iter::once(tops)
        .chain(successors.iter())
        .map(|next| next.iter().map(|block| block + 1))
        .collect()
}

/// The dominators of the graph turned round, below what returns: `b + 1` dominates `a + 1`
/// where every path from `a` that returns comes to `b`.
pub(super) fn returning(
    blocks: &[Block],
    successors: &Lists<usize>,
    predecessors: &Lists<usize>,
) -> Dominators {
    let returns: Vec<usize> = (0..blocks.len())
        .filter(|block| {
            successors[*block].is_empty()
                && !matches!(
                    blocks[*block].stmts.last(),
                    Some(Stmt {
                        kind: StmtKind::Trap(_),
                        ..
                    })
                )
        })
        .collect();
    let returning = below_root(predecessors, &returns);
    Dominators::new(&returning, &returning.reversed())
}

/// The entry, and each block that neither it nor one before reaches; and for each block
/// the first of them that does. A handler does not shape the code it goes on in.
fn tops(cfg: &Cfg) -> (Vec<usize>, Vec<usize>) {
    let mut above = vec![usize::MAX; cfg.len()];
    let mut tops = Vec::new();
    let mut pending = Vec::new();
    // What another block leads to is no top, but in a loop nothing leads into.
    let entered = (0..cfg.len()).filter(|block| !cfg.predecessors[*block].is_empty());
    let first = (0..cfg.len()).filter(|block| cfg.predecessors[*block].is_empty());
    for top in std::iter::once(0).chain(first).chain(entered) {
        if above[top] != usize::MAX {
            continue;
        }
        tops.push(top);
        pending.push(top);
        while let Some(block) = pending.pop() {
            if above[block] == usize::MAX {
                above[block] = top;
                pending.extend(&cfg.successors[block]);
            }
        }
    }
    (tops, above)
}

impl<'a> Graph<'a> {
    fn new(ir: &'a FunctionIr) -> Graph<'a> {
        let blocks = &ir.code.blocks;
        let count = blocks.len();
        let cfg = Cfg::normal(blocks);
        let (tops, above) = tops(&cfg);
        let mut successors = Lists::with_capacity(count);
        // Several edges from one block, as switch values sharing a case, enter
        // their target once.
        for (block, next) in cfg.successors.iter().enumerate() {
            let mut seen = FxHashSet::default();
            let within = next.iter().copied();
            successors.push(
                within.filter(|successor| {
                    above[*successor] == above[block] && seen.insert(*successor)
                }),
            );
        }
        let predecessors = successors.reversed();
        let rooted = below_root(&successors, &tops);
        let by_order: Vec<usize> = reverse_postorder(&rooted)
            .into_iter()
            .filter_map(|block| block.checked_sub(1))
            .collect();
        let mut order = vec![0; count];
        for (number, block) in by_order.iter().enumerate() {
            order[*block] = number;
        }
        let forest = Dominators::new(&rooted, &rooted.reversed());
        let returning = returning(blocks, &successors, &predecessors);
        let mut children = vec![Vec::new(); count];
        for block in &by_order {
            if let Some(parent) = forest.idom[block + 1].and_then(|parent| parent.checked_sub(1)) {
                children[parent].push(*block);
            }
        }
        let mut joins: Vec<bool> = (0..count)
            .map(|block| {
                let forward = |from: &&usize| order[**from] < order[block];
                predecessors[block].iter().filter(forward).count() > 1
            })
            .collect();
        // A branch on flags keeps its jump, so its target needs a place of its own.
        for block in blocks {
            if let Some(Stmt {
                kind: StmtKind::BrifFlags { target, .. },
                ..
            }) = block.stmts.last()
                && let Some(target) = cfg.index.get(target)
            {
                joins[*target] = true;
            }
        }
        // A block nothing reaches that only traps fills the space between functions.
        let padding = |block: usize| {
            predecessors[block].is_empty()
                && blocks[block]
                    .stmts
                    .iter()
                    .all(|stmt| matches!(&stmt.kind, StmtKind::Trap(_)))
        };
        let undominated = |block: &usize| matches!(forest.idom[block + 1], None | Some(0));
        let roots: Vec<usize> = (1..count)
            .filter(|block| undominated(block) && !padding(*block))
            .collect();
        let loops = Loops::new(&by_order, &predecessors, |upper, lower| {
            forest.dominates(upper + 1, lower + 1)
        });
        let mut graph = Graph {
            blocks,
            index: cfg.index,
            successors,
            predecessors,
            order,
            roots,
            forest,
            returning,
            children,
            joins,
            loops,
            leaving: FxHashMap::default(),
            placed: FxHashSet::default(),
            aside: FxHashSet::default(),
            behind: FxHashSet::default(),
            sizes: blocks.iter().map(|block| block.stmts.len()).collect(),
        };
        graph.place(&by_order);
        graph
    }

    fn dominates(&self, upper: usize, lower: usize) -> bool {
        self.forest.dominates(upper + 1, lower + 1)
    }

    fn parent(&self, block: usize) -> Option<usize> {
        self.forest.idom[block + 1].and_then(|parent| parent.checked_sub(1))
    }

    fn is_header(&self, block: usize) -> bool {
        self.loops.innermost[block] == Some(block)
    }

    /// Whether every path from `block` that returns comes to `later`.
    fn comes_to(&self, block: usize, later: usize) -> bool {
        self.returning.reachable(block + 1)
            && self.returning.dominates(later + 1, block + 1)
            && !self.dominates(block, later)
    }

    /// Where every path from `block` that returns comes to first outside the code it dominates.
    fn meets(&self, block: usize) -> Option<usize> {
        if !self.returning.reachable(block + 1) {
            return None;
        }
        std::iter::successors(self.returning.idom[block + 1], |later| {
            self.returning.idom[*later]
        })
        .filter_map(|later| later.checked_sub(1))
        .find(|later| !self.dominates(block, *later))
    }

    /// Where the code that `block` dominates goes on to outside of it, but for what leaves the
    /// loop around it.
    fn onward(&self, block: usize) -> Vec<usize> {
        let mut places = Vec::new();
        let mut pending = vec![block];
        while let Some(inner) = pending.pop() {
            let beyond = |next: &&usize| self.left_loop(block, **next).is_none();
            for next in self.successors[inner].iter().filter(beyond) {
                if !self.dominates(block, *next) {
                    places.push(*next);
                }
            }
            pending.extend(self.children[inner].iter().filter(beyond));
        }
        places
    }

    /// The header of the outermost loop around `from` that `to` lies outside of.
    fn left_loop(&self, from: usize, to: usize) -> Option<usize> {
        self.loops.left(from, to).last()
    }

    /// Decides for each loop and switch which of the places it leads to follows it, where
    /// `break` goes. Any other that one branch enters stands at that branch.
    fn place(&mut self, by_order: &[usize]) {
        for block in by_order.iter().rev() {
            if let Some(parent) = self.parent(*block) {
                self.sizes[parent] += self.sizes[*block];
            }
        }
        let sizes = &self.sizes;
        for block in by_order {
            let left = self
                .parent(*block)
                .and_then(|parent| self.left_loop(parent, *block));
            if let Some(header) = left {
                self.leaving.entry(header).or_default().push(*block);
            }
        }
        let mut targets: FxHashMap<usize, Vec<usize>> = FxHashMap::default();
        for (block, next) in self.successors.iter().enumerate() {
            for target in next {
                for header in self.loops.left(block, *target) {
                    targets.entry(header).or_default().push(*target);
                }
            }
        }
        let mut placed = FxHashSet::default();
        let mut behind = FxHashSet::default();
        // A short end is made again for each way there.
        let aside: FxHashSet<usize> = by_order
            .iter()
            .copied()
            .filter(|end| {
                let start = self.blocks[*end].start;
                let count = self.predecessors[*end].len();
                self.joins[*end]
                    && !self.returning.reachable(*end + 1)
                    && super::exits::leaving_lines(self.blocks, &self.index, start)
                        .is_some_and(|lines| node::repeats_well(lines * (count - 1), count))
            })
            .collect();
        for (header, mut targets) in targets {
            targets.retain(|target| !aside.contains(target));
            let mut own = self.leaving.get(&header).cloned().unwrap_or_default();
            own.retain(|exit| !aside.contains(exit));
            // A block that only jumps on leads out to where it goes.
            let (passing, own): (Vec<usize>, Vec<usize>) = own.into_iter().partition(|exit| {
                matches!(
                    self.blocks[*exit].stmts.as_slice(),
                    [Stmt {
                        kind: StmtKind::Br { .. },
                        ..
                    }]
                ) && !self.joins[*exit]
                    && !self.successors[*exit]
                        .iter()
                        .any(|after| self.dominates(*exit, *after))
            });
            targets.retain(|target| !passing.contains(target));
            targets.extend(
                passing
                    .iter()
                    .flat_map(|exit| &self.successors[*exit])
                    .filter(|target| !self.loops.contains(header, **target)),
            );
            targets.sort_unstable();
            targets.dedup();
            placed.extend(passing);
            let single = |exit: &usize| {
                !self.joins[*exit]
                    && self
                        .parent(*exit)
                        .is_some_and(|parent| self.successors[parent].contains(exit))
            };
            // A loop's own tests are where it starts and where it goes back.
            let tested = |exit: usize| {
                self.predecessors[exit]
                    .iter()
                    .any(|from| *from == header || self.successors[*from].contains(&header))
            };
            // The `break` of a switch leaves the switch alone. Where nothing in the loop follows
            // it, it leads to the exits that stand there.
            let leaves_switch = |exit: &usize| {
                let ways = self.predecessors[*exit]
                    .iter()
                    .filter(|from| self.loops.innermost[**from] == Some(header));
                self.joins[*exit]
                    && ways.count() > 1
                    && self.parent(*exit).is_some_and(|switch| {
                        self.switches(switch)
                            && self.loops.innermost[switch] == Some(header)
                            && !self.children[switch].iter().any(|child| {
                                self.joins[*child] && self.left_loop(switch, *child).is_none()
                            })
                            && self.onward(switch).iter().all(|place| *place == header)
                    })
            };
            let (leave_switch, others): (Vec<usize>, Vec<usize>) =
                own.iter().copied().partition(leaves_switch);
            behind.extend(leave_switch);
            let (single, shared): (Vec<usize>, Vec<usize>) = others.into_iter().partition(single);
            // No `break` in an arm of a switch leaves the loop.
            let in_arm = |exit: &usize| {
                let above = |block: &usize| self.parent(*block).filter(|above| *above != header);
                std::iter::successors(Some(*exit), above).any(|block| {
                    self.parent(block).is_some_and(|above| {
                        self.loops.contains(header, above)
                            && self.switches(above)
                            && self.successors[above].contains(&block)
                    })
                })
            };
            let (armed, single): (Vec<usize>, Vec<usize>) = single.into_iter().partition(in_arm);
            placed.extend(armed);
            let outer: Vec<usize> = targets
                .into_iter()
                .filter(|target| !own.contains(target))
                .collect();
            // What leaves the loop around too stands behind that one.
            let within = |exit: usize| {
                let beyond = self.loops.outer[header].and_then(|outer| self.leaving.get(&outer));
                let beyond = beyond.into_iter().flatten();
                let left = beyond.filter(|beyond| self.dominates(exit, **beyond));
                sizes[exit] - left.map(|beyond| sizes[*beyond]).sum::<usize>()
            };
            if !shared.is_empty() {
                placed.extend(single);
            } else if outer.is_empty() {
                // Exits that go on to the same place leave to there.
                let ahead: Vec<Vec<usize>> = single
                    .iter()
                    .map(|exit| {
                        let mut places: Vec<usize> = self.meets(*exit).into_iter().collect();
                        if node::repeats_well(within(*exit), 1) {
                            places.extend(self.onward(*exit));
                        }
                        places
                    })
                    .collect();
                let meets = |places: &Vec<usize>| {
                    places
                        .iter()
                        .any(|place| ahead.iter().filter(|other| other.contains(place)).count() > 1)
                };
                let follow = single
                    .iter()
                    .zip(&ahead)
                    .filter(|(_, places)| !meets(places))
                    .map(|(exit, _)| *exit)
                    .max_by_key(|exit| (tested(*exit), sizes[*exit], std::cmp::Reverse(*exit)));
                placed.extend(single.into_iter().filter(|exit| Some(*exit) != follow));
            } else {
                // Going on with an outer loop needs no code after this one.
                let before = |target: &usize| self.order[*target] < self.order[header];
                let meet = |block| self.meets(block);
                let after = |exit: usize| {
                    // The code reads better in the loop than as many jumps past it.
                    let ways = |target: usize| {
                        let inside = |from: &&usize| self.loops.contains(header, **from);
                        self.predecessors[target].iter().filter(inside).count()
                    };
                    outer.iter().all(|target| {
                        !before(target)
                            && !self.comes_to(exit, *target)
                            && !node::repeats_well(within(exit), ways(*target))
                            && (meet(exit).is_none() || meet(exit) != meet(*target))
                            && sizes[exit] >= sizes[*target]
                    })
                };
                placed.extend(single.into_iter().filter(|exit| !after(*exit)));
            }
        }
        for block in by_order {
            if !self.switches(*block) {
                continue;
            }
            let joins: Vec<usize> = self.children[*block]
                .iter()
                .copied()
                .filter(|child| self.joins[*child] && !aside.contains(child))
                .collect();
            // Behind the switch, a case would have the ways past it jump. In the switch, one of
            // the ways to it falls through and the others jump.
            let passed = |case: usize| {
                let to = |from, place| {
                    let places = self.onward(from);
                    places.iter().filter(|other| **other == place).count()
                };
                let ways = self.predecessors[case].iter();
                let jumps = ways.filter(|from| *from != block).count().saturating_sub(1);
                self.meets(case)
                    .is_some_and(|place| to(*block, place) > to(case, place) + jumps)
            };
            placed.extend(joins.iter().copied().filter(|case| {
                self.successors[*block].contains(case)
                    && self.left_loop(*block, *case).is_none()
                    && (joins.iter().any(|follow| self.comes_to(*case, *follow)) || passed(*case))
            }));
        }
        self.placed = placed;
        self.aside = aside;
        self.behind = behind;
    }

    fn switches(&self, block: usize) -> bool {
        matches!(
            self.blocks[block].stmts.last(),
            Some(Stmt {
                kind: StmtKind::Switch { .. },
                ..
            })
        )
    }

    /// Whether a branch from `from` holds `target`'s code.
    fn holds(&self, from: usize, target: usize) -> bool {
        self.parent(target) == Some(from)
            && self.order[target] > self.order[from]
            && self.successors[from].contains(&target)
            && (self.placed.contains(&target)
                || (!self.joins[target] && self.left_loop(from, target).is_none()))
    }

    /// Whether the code a branch from `from` to `target` holds, or the jump that stands
    /// for it, goes to `next`.
    fn runs_into(&self, from: usize, target: usize, next: usize) -> bool {
        target == next
            || self.holds(from, target)
                && self.predecessors[next]
                    .iter()
                    .any(|before| self.dominates(target, *before))
    }
}

/// What is still to be emitted, last first.
enum Step {
    /// The code of a block and of those it dominates. `next` is where running off its end leads.
    Block {
        block: usize,
        next: Option<usize>,
    },
    /// The code of `target` at a branch from `from`, or a jump to it.
    Edge {
        from: usize,
        address: u64,
        at: Option<u64>,
        next: Option<usize>,
    },
    Open,
    Node(Node),
    CloseLoop,
    CloseIf {
        at: Option<u64>,
        cond: Cond,
        width: u8,
        lhs: Expr,
        rhs: Expr,
        both: bool,
    },
    CloseSwitch {
        at: Option<u64>,
        width: u8,
        index: Expr,
        values: Vec<Vec<i64>>,
        default: bool,
    },
}

fn sequence(steps: &mut Vec<Step>, blocks: &[usize], end: Option<usize>) {
    for (position, block) in blocks.iter().enumerate() {
        steps.push(Step::Block {
            block: *block,
            next: blocks.get(position + 1).copied().or(end),
        });
    }
}

struct Builder<'a, 'g> {
    graph: &'g Graph<'a>,
    steps: Vec<Step>,
    open: Vec<Vec<Node>>,
    /// Blocks at more than `NESTING` levels, which stand at the end under their labels.
    apart: Vec<usize>,
}

impl Builder<'_, '_> {
    fn push(&mut self, node: Node) {
        self.open.last_mut().expect("an open sequence").push(node);
    }

    fn close(&mut self) -> Vec<Node> {
        self.open.pop().expect("an open sequence")
    }

    fn run(&mut self, block: usize) {
        self.steps.push(Step::Block { block, next: None });
        while let Some(step) = self.steps.pop() {
            match step {
                Step::Block { block, next } => self.block(block, next),
                Step::Edge {
                    from,
                    address,
                    at,
                    next,
                } => match self.graph.index.get(&address) {
                    Some(target) if self.graph.holds(from, *target) => {
                        if self.open.len() > NESTING {
                            self.apart.push(*target);
                            self.jump(address, at);
                        } else {
                            self.steps.push(Step::Block {
                                block: *target,
                                next,
                            });
                        }
                    }
                    _ => self.jump(address, at),
                },
                Step::Open => self.open.push(Vec::new()),
                Step::Node(node) => self.push(node),
                Step::CloseLoop => {
                    let body = self.close();
                    self.push(Node::Forever { body });
                }
                Step::CloseIf {
                    at,
                    cond,
                    width,
                    lhs,
                    rhs,
                    both,
                } => {
                    let els = if both { self.close() } else { Vec::new() };
                    let then = self.close();
                    self.push(Node::If {
                        width,
                        at,
                        cond,
                        lhs,
                        rhs,
                        then,
                        els,
                    });
                }
                Step::CloseSwitch {
                    at,
                    width,
                    index,
                    values,
                    default,
                } => {
                    let default = default.then(|| self.close());
                    let mut bodies = self.open.split_off(self.open.len() - values.len());
                    let arms = values.into_iter().zip(bodies.drain(..)).collect();
                    self.push(Node::Switch {
                        width,
                        at,
                        index,
                        arms,
                        default,
                    });
                }
            }
        }
    }

    fn jump(&mut self, address: u64, at: Option<u64>) {
        self.push(Node::Stmt(Stmt {
            at,
            kind: StmtKind::Br { target: address },
        }));
    }

    fn block(&mut self, block: usize, next: Option<usize>) {
        let graph = self.graph;
        self.push(Node::Label(graph.blocks[block].start));
        let (aside, children): (Vec<usize>, Vec<usize>) = graph.children[block]
            .iter()
            .partition(|child| graph.aside.contains(child));
        self.apart.extend(aside);
        let within: Vec<usize> = children
            .into_iter()
            .filter(|child| {
                (graph.left_loop(block, *child).is_none() || graph.behind.contains(child))
                    && !graph.holds(block, *child)
            })
            .collect();
        let after: Vec<usize> = graph
            .leaving
            .get(&block)
            .into_iter()
            .flatten()
            .copied()
            .filter(|exit| {
                [&graph.placed, &graph.aside, &graph.behind]
                    .iter()
                    .all(|elsewhere| !elsewhere.contains(exit))
            })
            .collect();
        let looped = graph.is_header(block) && self.open.len() <= NESTING;
        let end = if looped {
            Some(block)
        } else {
            after.first().copied().or(next)
        };
        let mut steps = Vec::new();
        steps.extend(looped.then_some(Step::Open));
        self.code(&mut steps, block, within.first().copied().or(end));
        sequence(&mut steps, &within, end);
        steps.extend(looped.then_some(Step::CloseLoop));
        sequence(&mut steps, &after, next);
        self.steps.extend(steps.into_iter().rev());
    }

    /// The statements of a block, and its branches.
    fn code(&self, steps: &mut Vec<Step>, block: usize, next: Option<usize>) {
        let graph = self.graph;
        let stmts = &graph.blocks[block].stmts;
        let following = graph.blocks.get(block + 1).map(|following| following.start);
        let edge = |address: u64, at: Option<u64>, next: Option<usize>| Step::Edge {
            from: block,
            address,
            at,
            next,
        };
        let (last, rest) = match stmts.split_last() {
            Some((last, rest)) => (Some(last), rest),
            None => (None, stmts.as_slice()),
        };
        for stmt in rest {
            match &stmt.kind {
                StmtKind::Brif {
                    cond,
                    width,
                    lhs,
                    rhs,
                    target,
                    ..
                } => steps.extend([
                    Step::Open,
                    edge(*target, stmt.at, None),
                    Step::CloseIf {
                        at: stmt.at,
                        cond: *cond,
                        width: *width,
                        lhs: lhs.clone(),
                        rhs: rhs.clone(),
                        both: false,
                    },
                ]),
                _ => steps.push(Step::Node(Node::Stmt(stmt.clone()))),
            }
        }
        match last {
            Some(Stmt {
                at,
                kind:
                    StmtKind::Brif {
                        cond,
                        width,
                        lhs,
                        rhs,
                        target,
                        ..
                    },
            }) => {
                let Some(following) = following else {
                    steps.extend([
                        Step::Open,
                        edge(*target, *at, next),
                        Step::CloseIf {
                            at: *at,
                            cond: *cond,
                            width: *width,
                            lhs: lhs.clone(),
                            rhs: rhs.clone(),
                            both: false,
                        },
                    ]);
                    return;
                };
                if following == *target {
                    steps.push(edge(following, None, next));
                    return;
                }
                let side = |address: &u64| {
                    let target = graph.index.get(address).copied();
                    let joins = target
                        .zip(next)
                        .is_some_and(|(target, next)| graph.runs_into(block, target, next));
                    let size = match target {
                        Some(target) if graph.holds(block, target) => graph.sizes[target],
                        _ => 1,
                    };
                    (joins, size)
                };
                let (taken, other) = (side(target), side(&following));
                let both = taken.0 && other.0;
                // A side that leaves stands under the test, and the other goes on after it.
                let taken_first = both || (taken.0, taken.1) <= (other.0, other.1);
                let (cond, first, second) = if taken_first {
                    (*cond, edge(*target, *at, next), edge(following, None, next))
                } else {
                    (
                        cond.invert(),
                        edge(following, None, next),
                        edge(*target, *at, next),
                    )
                };
                let close = Step::CloseIf {
                    at: *at,
                    cond,
                    width: *width,
                    lhs: lhs.clone(),
                    rhs: rhs.clone(),
                    both,
                };
                if both {
                    steps.extend([Step::Open, first, Step::Open, second, close]);
                } else {
                    steps.extend([Step::Open, first, close, second]);
                }
            }
            Some(Stmt {
                at,
                kind: StmtKind::Br { target },
            }) => steps.push(edge(*target, *at, next)),
            Some(Stmt {
                at,
                kind:
                    StmtKind::Switch {
                        width,
                        index,
                        cases,
                        default,
                        open,
                        ..
                    },
            }) => {
                let mut values: Vec<Vec<i64>> = Vec::new();
                let mut targets: Vec<u64> = Vec::new();
                let mut arms: FxHashMap<u64, usize> = FxHashMap::default();
                for (value, target) in cases {
                    if Some(*target) == *default {
                        continue;
                    }
                    let arm = *arms.entry(*target).or_insert_with(|| {
                        values.push(Vec::new());
                        targets.push(*target);
                        values.len() - 1
                    });
                    values[arm].push(*value);
                }
                for target in targets.into_iter().chain(*default) {
                    // A case never falls into the next.
                    steps.extend([
                        Step::Open,
                        edge(target, None, next),
                        Step::Node(Node::Break { at: None }),
                    ]);
                }
                // The table may have more cases than are known.
                let unknown = *open && default.is_none();
                if unknown {
                    steps.extend([Step::Open, Step::Node(Node::Stmt(Stmt::trap()))]);
                }
                steps.push(Step::CloseSwitch {
                    at: *at,
                    width: *width,
                    index: index.clone(),
                    values,
                    default: default.is_some() || unknown,
                });
            }
            // A branch on flags the lifter could not tie to a compare stays a statement.
            other => {
                steps.extend(other.cloned().map(|stmt| Step::Node(Node::Stmt(stmt))));
                if vlk_ir::ir::cfg::runs_on(other) {
                    steps.extend(following.map(|following| edge(following, None, next)));
                }
            }
        }
    }
}

/// The function structured by its dominator tree, and the starts of the code its entry
/// does not reach, whose labels name where it starts.
fn laid_out(ir: &FunctionIr) -> (Vec<Node>, FxHashSet<u64>) {
    if ir.code.blocks.is_empty() {
        return (Vec::new(), FxHashSet::default());
    }
    let graph = Graph::new(ir);
    let mut builder = Builder {
        graph: &graph,
        steps: Vec::new(),
        open: vec![Vec::new()],
        apart: Vec::new(),
    };
    builder.run(0);
    for root in &graph.roots {
        builder.run(*root);
    }
    while let Some(block) = builder.apart.pop() {
        builder.run(block);
    }
    let mut nodes = builder.close();
    let entries = graph
        .roots
        .iter()
        .map(|root| ir.code.blocks[*root].start)
        .collect();
    super::exits::resolve(&mut nodes);
    (nodes, entries)
}

/// The tree with the fewest jumps and with each loop as the kind it is.
pub(super) fn structure(ir: &FunctionIr) -> (Vec<Node>, FxHashSet<u64>) {
    let (mut nodes, entries) = laid_out(ir);
    super::cleanup::prune_plain_labels(&mut nodes, &entries);
    super::cleanup::fold_forward_exits(&mut nodes, &entries);
    super::cleanup::prune_plain_labels(&mut nodes, &entries);
    shape(&mut nodes);
    (nodes, entries)
}

/// Turns `for (;;)` loops into `while` and `do while` where their tests sit
/// at the top or the bottom, and empty `then` branches into inverted tests.
fn shape(nodes: &mut Vec<Node>) {
    for body in nodes.iter_mut().flat_map(Node::bodies_mut) {
        shape(body);
    }
    super::cleanup::prune_unreachable(nodes);
    super::cleanup::flatten_exits(nodes);
    for node in nodes.iter_mut() {
        super::cleanup::invert_empty(node);
        if let Node::Forever { body } = node {
            // Coming back to the top is what the end of the body does anyway.
            while matches!(body.last(), Some(Node::Continue { .. })) {
                body.pop();
            }
            *node = looped(std::mem::take(body));
        }
    }
}

/// The loop with `body`: `do while` where its end tests whether to go on and nothing else
/// continues, which would skip the test, and `while` where statements that only compute
/// come before a first test that leaves.
fn looped(mut body: Vec<Node>) -> Node {
    let breaks = |nodes: &[Node]| matches!(nodes, [Node::Break { .. }]);
    if let Some((Node::If { then, els, .. }, before)) = body.split_last()
        && breaks(then)
        && els.is_empty()
        && !continues_out(before)
    {
        let Some(Node::If {
            at,
            cond,
            width,
            lhs,
            rhs,
            ..
        }) = body.pop()
        else {
            unreachable!("matched above");
        };
        return Node::DoWhile {
            width,
            at,
            cond: cond.invert(),
            lhs,
            rhs,
            body,
        };
    }
    let first = body.iter().position(|node| {
        !matches!(
            node,
            Node::Stmt(
                Stmt {
                    kind: StmtKind::Assign { .. },
                    ..
                } | Stmt {
                    kind: StmtKind::Store { .. },
                    ..
                }
            )
        )
    });
    if let Some(first) = first
        && let Node::If { then, .. } = &body[first]
        && breaks(then)
    {
        let mut stays = body.split_off(first);
        let Node::If {
            at,
            cond,
            width,
            lhs,
            rhs,
            els,
            ..
        } = stays.remove(0)
        else {
            unreachable!("matched above");
        };
        stays.splice(0..0, els);
        return Node::While {
            width,
            at,
            prefix: body,
            cond: cond.invert(),
            lhs,
            rhs,
            body: stays,
        };
    }
    Node::Forever { body }
}

#[cfg(test)]
mod tests;
