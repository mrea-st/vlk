//! The values a function computes from integers, as a graph in which equal computations
//! are one node.

use rustc_hash::FxHashMap;

use vlk_ir::ir::semantics::{mask, scalar};
use vlk_ir::ir::{BinOp, Cond};

pub(super) type Id = usize;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(super) enum Node {
    /// A value of at most `bits` bits that the graph does not look into.
    Leaf {
        name: usize,
        bits: u32,
    },
    Const(u64),
    /// The low bits.
    Low(Id, u32),
    /// The low bits, sign-extended to 64.
    Signed(Id, u32),
    /// An operation, a signed one at the width.
    Bin(BinOp, u32, Id, Id),
    Select {
        cond: Cond,
        width: u32,
        compared: [Id; 2],
        chosen: [Id; 2],
    },
}

#[derive(Clone, Copy)]
struct Facts {
    /// The value is below two to this power.
    bits: u32,
    /// The nearest value that decides this one alone.
    source: Option<Id>,
    depth: u32,
    /// Whether a quotient of a value that decides this one alone may have been computed on
    /// the way here: something was rounded, and something was scaled or depends on a sign.
    rounds: bool,
    scales: bool,
}

#[derive(Default)]
pub(super) struct Graph {
    nodes: Vec<Node>,
    facts: Vec<Facts>,
    ids: FxHashMap<Node, Id>,
    leaves: usize,
    /// The leaves of which an extension of the low bits is known: how many bits are extended,
    /// to how many, and the extension.
    assumed: FxHashMap<Id, (u32, u32, Id)>,
}

impl Graph {
    pub fn len(&self) -> usize {
        self.nodes.len()
    }

    pub fn node(&self, id: Id) -> Node {
        self.nodes[id]
    }

    pub fn find(&self, node: Node) -> Option<Id> {
        self.ids.get(&node).copied()
    }

    pub fn bits(&self, id: Id) -> u32 {
        self.facts[id].bits
    }

    pub fn source(&self, id: Id) -> Option<Id> {
        self.facts[id].source
    }

    /// Whether the value may be a quotient or a remainder computed without dividing.
    pub fn may_divide(&self, id: Id) -> bool {
        self.facts[id].rounds
            && self.facts[id].scales
            && matches!(
                self.nodes[id],
                Node::Low(..)
                    | Node::Signed(..)
                    | Node::Select { .. }
                    | Node::Bin(
                        BinOp::Add
                            | BinOp::Sub
                            | BinOp::MulHigh
                            | BinOp::MulHighS
                            | BinOp::And
                            | BinOp::Xor
                            | BinOp::Shr
                            | BinOp::Sar,
                        ..
                    )
            )
    }

    pub fn leaf(&mut self, bits: u32) -> Id {
        self.leaves += 1;
        let leaf = self.intern(Node::Leaf {
            name: self.leaves,
            bits: bits.min(64),
        });
        // The dividend may be no more than these.
        for part in [32, 16, 8] {
            self.low(leaf, part);
        }
        leaf
    }

    /// Has the low `width` bits of the leaf `id` be those of `extended`, which extends the
    /// low `bits` bits of it.
    pub fn assume(&mut self, id: Id, bits: u32, width: u32, extended: Id) {
        self.assumed.insert(id, (bits, width, extended));
    }

    /// The value whose low `bits` bits are known to be those of `id`, or `id`.
    pub fn assumed(&self, id: Id, bits: u32) -> Id {
        match self.assumed.get(&id) {
            Some((from, width, extended)) if (from + 1..=*width).contains(&bits) => *extended,
            _ => id,
        }
    }

    pub fn constant(&mut self, value: u64) -> Id {
        self.intern(Node::Const(value))
    }

    pub fn known(&self, id: Id) -> Option<u64> {
        match self.nodes[id] {
            Node::Const(value) => Some(value),
            _ => None,
        }
    }

    pub fn low(&mut self, id: Id, bits: u32) -> Id {
        if bits == 0 {
            return self.constant(0);
        }
        let id = self.assumed(id, bits);
        if self.bits(id) <= bits {
            return id;
        }
        match self.nodes[id] {
            Node::Const(value) => self.constant(value & mask(bits)),
            Node::Low(inner, _) => self.low(inner, bits),
            Node::Signed(inner, from) if from >= bits => self.low(inner, bits),
            // What is shifted out of the part does not count.
            Node::Bin(BinOp::Shl, _, inner, amount)
                if let Some(kept) = self.kept(amount, bits)
                    && self.bits(inner) > kept =>
            {
                let inner = self.low(inner, kept);
                let shifted = self.bin(BinOp::Shl, 64, inner, amount);
                self.low(shifted, bits)
            }
            _ => self.intern(Node::Low(id, bits)),
        }
    }

    pub fn signed(&mut self, id: Id, bits: u32) -> Id {
        let id = self.low(id, bits);
        if bits >= 64 || self.bits(id) < bits {
            return id;
        }
        if let Some(value) = self.known(id) {
            return self.constant(vlk_ir::ir::semantics::sign_extend(value, bits) as u64);
        }
        self.intern(Node::Signed(id, bits))
    }

    pub fn bin(&mut self, op: BinOp, width: u32, a: Id, b: Id) -> Id {
        let width = width.min(64);
        if let (Some(a), Some(b)) = (self.known(a), self.known(b))
            && let Some(value) = scalar(op, a, b, width)
        {
            return self.constant(value);
        }
        let commutes = matches!(
            op,
            BinOp::Add
                | BinOp::Mul
                | BinOp::MulHigh
                | BinOp::MulHighS
                | BinOp::And
                | BinOp::Or
                | BinOp::Xor
        );
        let (a, b) = if commutes && self.known(a).is_some() {
            (b, a)
        } else {
            (a, b)
        };
        match op {
            BinOp::And => {
                if let Some(value) = self.known(b)
                    && value & value.wrapping_add(1) == 0
                {
                    return self.low(a, value.count_ones());
                }
            }
            BinOp::Shl => {
                if let Some(kept) = self.kept(b, 64) {
                    let a = self.low(a, kept);
                    return self.intern(Node::Bin(op, 64, a, b));
                }
            }
            // The operations that depend on a width read no more than it.
            BinOp::Sar | BinOp::DivS | BinOp::ModS => {
                let a = self.low(a, width);
                return self.intern(Node::Bin(op, width, a, b));
            }
            _ => {}
        }
        self.intern(Node::Bin(op, 64, a, b))
    }

    /// The width of an integer that a shift left leaves in the low `bits` bits, where it
    /// leaves a whole one.
    fn kept(&self, amount: Id, bits: u32) -> Option<u32> {
        let kept = bits.checked_sub((self.known(amount)? & 63) as u32)?;
        matches!(kept, 8 | 16 | 32).then_some(kept)
    }

    pub fn select(&mut self, cond: Cond, width: u32, compared: [Id; 2], chosen: [Id; 2]) -> Id {
        let width = width.min(64);
        let compared = compared.map(|id| self.low(id, width));
        self.intern(Node::Select {
            cond,
            width,
            compared,
            chosen,
        })
    }

    fn intern(&mut self, node: Node) -> Id {
        if let Some(&id) = self.ids.get(&node) {
            return id;
        }
        let facts = self.derive(node);
        let id = self.nodes.len();
        self.nodes.push(node);
        self.facts.push(facts);
        self.ids.insert(node, id);
        id
    }

    fn derive(&self, node: Node) -> Facts {
        let bits = |id: Id| self.facts[id].bits;
        let (operands, count) = match node {
            Node::Leaf { .. } | Node::Const(_) => ([0; 4], 0),
            Node::Low(a, _) | Node::Signed(a, _) => ([a, 0, 0, 0], 1),
            Node::Bin(_, _, a, b) => ([a, b, 0, 0], 2),
            Node::Select {
                compared: [a, b],
                chosen: [c, d],
                ..
            } => ([a, b, c, d], 4),
        };
        let operands = &operands[..count];
        let known = |id: Id| self.known(id);
        let (rounds, scales) = match node {
            Node::Bin(op, _, a, b) => match op {
                BinOp::MulHigh | BinOp::MulHighS | BinOp::DivU | BinOp::DivS => (true, true),
                BinOp::Sar => (true, true),
                // The highest bit is a sign.
                BinOp::Shr => (
                    true,
                    known(b).is_some_and(|amount| amount.checked_add(1) == Some(bits(a).into())),
                ),
                BinOp::And => (true, false),
                BinOp::Mul => (
                    false,
                    known(b).is_some_and(|factor| !factor.is_power_of_two()),
                ),
                _ => (false, false),
            },
            // Every write of a 32-bit register cuts to 32 bits; another width is a mask.
            Node::Low(_, width) => (width != 32, false),
            Node::Select { .. } => (false, true),
            _ => (false, false),
        };
        // The values an operand depends on alone are a chain; where the chains of all
        // operands meet is the nearest value deciding this one.
        let mut source = None;
        for (position, operand) in operands
            .iter()
            .filter(|operand| known(**operand).is_none())
            .enumerate()
        {
            source = if position == 0 {
                Some(*operand)
            } else {
                source.and_then(|source| self.meet(source, *operand))
            };
            if source.is_none() {
                break;
            }
        }
        // `x + 2 * x` scales, and `x + (x >> 28 & 7)` rounds up by the sign.
        let scales = scales
            || matches!(node, Node::Bin(BinOp::Add | BinOp::Sub, _, a, b)
                if known(a).is_none() && known(b).is_none() && source.is_some());
        Facts {
            bits: match node {
                Node::Leaf { bits, .. } => bits,
                Node::Const(value) => 64 - value.leading_zeros(),
                Node::Low(_, width) => width,
                Node::Signed(..) => 64,
                Node::Select {
                    chosen: [then, els],
                    ..
                } => bits(then).max(bits(els)),
                Node::Bin(op, width, a, b) => match op {
                    BinOp::Add => (bits(a).max(bits(b)) + 1).min(64),
                    BinOp::Mul => (bits(a) + bits(b)).min(64),
                    BinOp::MulHigh => (bits(a) + bits(b)).saturating_sub(64),
                    BinOp::And => bits(a).min(bits(b)),
                    BinOp::Or | BinOp::Xor => bits(a).max(bits(b)),
                    BinOp::Shr => {
                        bits(a).saturating_sub(known(b).map_or(0, |amount| (amount & 63) as u32))
                    }
                    BinOp::DivU => bits(a),
                    BinOp::ModU => bits(a).min(bits(b)),
                    BinOp::Sar | BinOp::DivS | BinOp::ModS => width,
                    BinOp::Shl => {
                        let amount = known(b).map_or(64, |amount| (amount & 63) as u32);
                        (bits(a) + amount).min(64)
                    }
                    BinOp::Sub | BinOp::MulHighS => 64,
                },
            },
            source,
            depth: source.map_or(0, |source| self.facts[source].depth + 1),
            // A dividend is no further down than a value that no other decides alone.
            rounds: source.is_some()
                && (rounds || operands.iter().any(|id| self.facts[*id].rounds)),
            scales: source.is_some()
                && (scales || operands.iter().any(|id| self.facts[*id].scales)),
        }
    }

    fn meet(&self, mut a: Id, mut b: Id) -> Option<Id> {
        while a != b {
            if self.facts[a].depth >= self.facts[b].depth {
                a = self.facts[a].source?;
            } else {
                b = self.facts[b].source?;
            }
        }
        Some(a)
    }
}
