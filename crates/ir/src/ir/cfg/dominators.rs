//! Dominators and dominance frontiers over a graph of blocks entered at block
//! 0, by the iterative algorithm on reverse postorder.

/// The immediate dominator of each block the entry reaches, and the tree
/// they form.
#[derive(Clone, Debug)]
pub struct Dominators {
    /// `None` for the entry and for blocks the entry does not reach.
    pub idom: Vec<Option<usize>>,
    children: Vec<Vec<usize>>,
    /// When a walk of the tree enters and leaves each block it reaches.
    intervals: Vec<Option<(u32, u32)>>,
}

impl Dominators {
    pub fn new(successors: &[Vec<usize>], predecessors: &[Vec<usize>]) -> Dominators {
        let idom = immediate_dominators(successors, predecessors);
        let mut children = vec![Vec::new(); idom.len()];
        for (block, parent) in idom.iter().enumerate() {
            if let Some(parent) = parent {
                children[*parent].push(block);
            }
        }
        let mut intervals = vec![None; idom.len()];
        if !idom.is_empty() {
            let mut clock = 0u32;
            let mut enter = vec![0u32; idom.len()];
            let mut stack = vec![(0usize, 0usize)];
            while let Some((block, next)) = stack.last_mut() {
                if let Some(child) = children[*block].get(*next).copied() {
                    *next += 1;
                    clock += 1;
                    enter[child] = clock;
                    stack.push((child, 0));
                } else {
                    clock += 1;
                    intervals[*block] = Some((enter[*block], clock));
                    stack.pop();
                }
            }
        }
        Dominators {
            idom,
            children,
            intervals,
        }
    }

    /// Whether the entry reaches the block.
    pub fn reachable(&self, block: usize) -> bool {
        self.intervals[block].is_some()
    }

    /// Whether every path from the entry to `lower` passes `upper`; a block
    /// dominates itself.
    pub fn dominates(&self, upper: usize, lower: usize) -> bool {
        upper == lower
            || matches!(
                (self.intervals[upper], self.intervals[lower]),
                (Some((enter, exit)), Some((inner_enter, inner_exit)))
                    if enter <= inner_enter && inner_exit <= exit
            )
    }

    /// The blocks the block immediately dominates, in block order.
    pub fn children(&self, block: usize) -> &[usize] {
        &self.children[block]
    }

    /// The dominance frontier of each block the entry reaches.
    pub fn frontiers(&self, predecessors: &[Vec<usize>]) -> Vec<Vec<usize>> {
        let mut frontier = vec![Vec::new(); predecessors.len()];
        for (block, from) in predecessors.iter().enumerate() {
            if !self.reachable(block) {
                continue;
            }
            let reaching: Vec<usize> = from
                .iter()
                .copied()
                .filter(|predecessor| self.reachable(*predecessor))
                .collect();
            // The call into the function enters the entry block too.
            if reaching.len() + usize::from(block == 0) < 2 {
                continue;
            }
            for predecessor in reaching {
                let mut runner = predecessor;
                while Some(runner) != self.idom[block] {
                    // Blocks are taken in order, so one already in the frontier was the last added.
                    if frontier[runner].last() != Some(&block) {
                        frontier[runner].push(block);
                    }
                    match self.idom[runner] {
                        Some(up) => runner = up,
                        None => break,
                    }
                }
            }
        }
        frontier
    }
}

/// The blocks the entry reaches, each before those it leads to but where the
/// edge closes a loop.
pub(super) fn reverse_postorder(successors: &[Vec<usize>]) -> Vec<usize> {
    let mut order = Vec::with_capacity(successors.len());
    let mut visited = vec![false; successors.len()];
    // An explicit stack, so deep graphs do not overflow.
    let mut stack = Vec::new();
    if let Some(entry) = visited.first_mut() {
        *entry = true;
        stack.push((0usize, 0usize));
    }
    while let Some((block, next)) = stack.last_mut() {
        if let Some(successor) = successors[*block].get(*next).copied() {
            *next += 1;
            if !visited[successor] {
                visited[successor] = true;
                stack.push((successor, 0));
            }
        } else {
            order.push(*block);
            stack.pop();
        }
    }
    order.reverse();
    order
}

fn immediate_dominators(
    successors: &[Vec<usize>],
    predecessors: &[Vec<usize>],
) -> Vec<Option<usize>> {
    let count = successors.len();
    if count == 0 {
        return Vec::new();
    }
    let order = reverse_postorder(successors);
    let mut position = vec![usize::MAX; count];
    for (index, block) in order.iter().enumerate() {
        position[*block] = index;
    }
    let mut idom: Vec<Option<usize>> = vec![None; count];
    idom[0] = Some(0);
    let intersect = |idom: &[Option<usize>], mut a: usize, mut b: usize| {
        while a != b {
            while position[a] > position[b] {
                a = idom[a].expect("processed");
            }
            while position[b] > position[a] {
                b = idom[b].expect("processed");
            }
        }
        a
    };
    loop {
        let mut changed = false;
        let blocks_after_entry = order.iter().copied().skip(1);
        for block in blocks_after_entry {
            let mut new = None;
            for predecessor in &predecessors[block] {
                if idom[*predecessor].is_none() {
                    continue;
                }
                new = Some(match new {
                    None => *predecessor,
                    Some(current) => intersect(&idom, *predecessor, current),
                });
            }
            if new.is_some() && idom[block] != new {
                idom[block] = new;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    idom[0] = None;
    idom
}

#[cfg(test)]
mod tests;
