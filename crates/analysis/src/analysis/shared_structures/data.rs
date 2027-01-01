//! The structures that are data themselves: which bytes at known addresses are one datum, by
//! the evidence of the code, and what is in it.
//!
//! Only what shows bytes to be one datum joins them: the width of an access, the elements an
//! index moves between, the length a function is given and the structure a pointer to the
//! datum points to. Where two of these contradict each other, the structure is not believed.

use std::cell::LazyCell;
use std::collections::{BTreeMap, BTreeSet};
use std::ops::Range;
use std::rc::Rc;

use vlk_types::types::CType;

use super::super::data_accesses::{Access, DataAccesses, Form};
use super::super::structures::{Indexed, Layout, Shown, place_members, settle};
use super::{Class, Evidence, Flow, Node, Summary, facts};

#[cfg(test)]
mod tests;

/// A datum that is a structure, or an array of them.
pub(super) struct Datum {
    pub(super) start: u64,
    /// How many bytes from there are known to be part of it.
    pub(super) size: u64,
    pub(super) class: usize,
    pub(super) is_array: bool,
}

/// Bytes that are part of one datum.
#[derive(Clone)]
struct Span {
    bytes: Range<u64>,
    /// The structure they are.
    class: Option<usize>,
    /// How far apart the elements are of which this is the first.
    step: Option<u64>,
}

impl Span {
    fn new(start: u64, size: u64) -> Self {
        Self {
            bytes: start..start.saturating_add(size),
            class: None,
            step: None,
        }
    }

    /// Whether one of the two begins in the other and ends after it.
    fn crosses(&self, other: &Self) -> bool {
        let (first, second) = if self.bytes.start < other.bytes.start {
            (&self.bytes, &other.bytes)
        } else {
            (&other.bytes, &self.bytes)
        };
        first.start < second.start && second.start < first.end && first.end < second.end
    }
}

const LARGEST_ELEMENT: u64 = 1 << 16;

/// The first element of each array that is accessed by an index: elements as far apart, less
/// than one element from each other, are parts of one.
fn elements(accesses: &[Access], classes: &[Span]) -> Vec<Span> {
    let indexed = accesses.iter().filter(|access| {
        access.array.is_some()
            && (1..=LARGEST_ELEMENT).contains(&access.step)
            && access.bytes() <= access.step
    });
    let indexed = indexed.map(|access| (access.step, access.address));
    let classes = classes
        .iter()
        .filter_map(|span| Some((span.step?, span.bytes.start)));
    let mut places: Vec<(u64, u64)> = indexed.chain(classes).collect();
    places.sort_unstable();
    let mut found: Vec<Span> = Vec::new();
    for (step, start) in places {
        let joins = found
            .last()
            .is_some_and(|last| last.step == Some(step) && last.bytes.contains(&start));
        if !joins {
            found.push(Span {
                step: Some(step),
                ..Span::new(start, step)
            });
        }
    }
    found
}

/// Where the pointers of each node go on to.
struct Forward {
    /// By the node they come from, with whether that enters a function called.
    edges: Vec<(usize, usize, bool)>,
}

/// What the code a pointer goes on to shows of what it points to.
struct Reached {
    layout: Option<Layout>,
    size: Option<u64>,
    end: u64,
}

impl Forward {
    fn of(flow: &Flow<'_>) -> Self {
        let within = flow.edges.iter().map(|(to, from)| (*from, *to, false));
        let calls = flow.calls.iter().map(|(a, b, argument)| {
            if *argument {
                (*a, *b, true)
            } else {
                (*b, *a, false)
            }
        });
        let mut edges: Vec<_> = within.chain(calls).collect();
        edges.sort_unstable();
        edges.dedup();
        Self { edges }
    }

    /// What a pointer in `start` shows, up to where that is all of `whole` bytes. What a
    /// function called with it returns goes to all its callers and is left out.
    fn reached(
        &self,
        start: usize,
        whole: u64,
        flow: &Flow<'_>,
        summaries: &[&Summary],
        pointer: u8,
    ) -> Reached {
        let mut reached = Reached {
            layout: Some(Layout::default()),
            size: None,
            end: 0,
        };
        let mut seen = BTreeSet::from([(start, false)]);
        let mut waiting = vec![(start, false)];
        while let Some((node, entered)) = waiting.pop() {
            if entered && matches!(flow.nodes[node], Node::Return(_)) {
                continue;
            }
            reached.add(node, flow, summaries, pointer);
            if reached.end >= whole {
                break;
            }
            let first = self.edges.partition_point(|(from, ..)| *from < node);
            let edges = self.edges[first..].iter();
            for (_, to, enters) in edges.take_while(|(from, ..)| *from == node) {
                let next = (*to, entered || *enters);
                if seen.insert(next) {
                    waiting.push(next);
                }
            }
        }
        reached
    }
}

impl Reached {
    fn add(&mut self, node: usize, flow: &Flow<'_>, summaries: &[&Summary], pointer: u8) {
        let (layout, size) = if let Some(seed) = flow.seeds[node] {
            (seed.layout.as_ref(), seed.size)
        } else if let Some(facts) = facts(flow.nodes[node], summaries) {
            let layout = match &facts.anywhere {
                Evidence::Layout { layout, .. } => Some(layout),
                _ => None,
            };
            (layout, facts.size)
        } else {
            (None, None)
        };
        self.size = self.size.max(size);
        self.end = self.end.max(size.unwrap_or(0));
        if let Some(layout) = layout {
            self.end = self.end.max(layout.end(pointer));
            self.layout =
                (self.layout.take()).and_then(|known| known.merged(layout, None, pointer));
        }
    }

    /// The structure that is, and how many bytes long.
    fn structure(self, pointer: u8) -> Option<(Class, u64)> {
        let layout = self.layout.filter(|layout| {
            is_structure(layout, self.size, pointer) && layout.placed(self.size, pointer)
        })?;
        Some((Class::of(layout, self.size), self.end))
    }
}

/// Whether a layout shows more than the one place at its start, which may be anything's.
fn is_structure(layout: &Layout, size: Option<u64>, pointer: u8) -> bool {
    let fields = layout.fields.iter().map(|(offset, _)| *offset);
    let first = fields
        .chain(layout.arrays.iter().map(|array| array.offset))
        .min();
    layout.members(pointer) > 1
        || first.is_some_and(|first| first != 0)
        || first.is_some() && size.is_some_and(|size| size > layout.end(pointer))
}

/// The one value a layout has at its start, and whether it is the first of an array of them.
fn value(layout: &Layout, size: Option<u64>, pointer: u8) -> Option<(Form, bool)> {
    let (ty, step) = match (&layout.fields[..], &layout.arrays[..]) {
        ([(0, ty)], []) => (ty, size),
        ([], [array]) if array.offset == 0 => match &array.fields[..] {
            [(0, ty)] => (ty, Some(array.stride)),
            _ => return None,
        },
        _ => return None,
    };
    let width = ty
        .size(pointer)
        .filter(|width| matches!(width, 1 | 2 | 4 | 8))?;
    let is_array = match step {
        None => false,
        Some(step) if step == u64::from(width) => true,
        Some(_) => return None,
    };
    Some((Form::of(width, ty.precision()), is_array))
}

/// What the pointers to data show of it.
#[derive(Default)]
struct Pointed {
    structures: Vec<Span>,
    /// Where they point to one value, or to an array of them.
    values: Vec<Access>,
}

/// The structures and values that pointers to data point to.
fn pointed(
    classes: &mut Vec<Class>,
    flow: &Flow<'_>,
    summaries: &[&Summary],
    accesses: &[Access],
    pointer: u8,
) -> Pointed {
    let forward = LazyCell::new(|| Forward::of(flow));
    let mut found = Pointed::default();
    // Those of which less is known of a datum than of others.
    let mut parts: Vec<Class> = Vec::new();
    let known = classes.len();
    let texts = summaries.iter().flat_map(|summary| &summary.texts);
    let texts: BTreeSet<u64> = texts.copied().collect();
    for (at, class) in classes.iter_mut().enumerate() {
        let end = class.layout.end(pointer);
        let value = value(&class.layout, class.size, pointer);
        if value.is_none() && !is_structure(&class.layout, class.size, pointer) {
            continue;
        }
        for node in &class.nodes {
            let (start, step) = match flow.nodes[*node] {
                Node::Address(start) => (start, None),
                Node::Computed(function, number) => {
                    match summaries[function as usize].data.elements(number) {
                        Some((start, step)) => (start, Some(step)),
                        None => continue,
                    }
                }
                _ => continue,
            };
            let from = accesses.partition_point(|access| access.address < start);
            let there = &accesses[from..];
            if let Some((form, is_array)) = value {
                // Code that passes only the address on leaves what is there to others.
                let is_read = there
                    .iter()
                    .take_while(|access| access.address == start)
                    .any(|access| access.bytes() != 0);
                // Another way to read what an index moves in by less than such a value.
                let is_finer = |access: &Access| {
                    access.array.is_some()
                        && access.step == access.bytes()
                        && access.step < form.width().into()
                };
                let mut at_start = there.iter().take_while(|access| access.address == start);
                if is_array && at_start.any(is_finer) {
                    continue;
                }
                if step.is_none() && (is_array || !is_read && form.width() == 1) {
                    found.values.push(Access {
                        address: start,
                        form,
                        array: is_array.then_some(0),
                        step: if is_array { form.width().into() } else { 0 },
                        fills: false,
                    });
                }
                continue;
            }
            // Text given to code that reads some places of it is no structure.
            if texts.contains(&start) {
                continue;
            }
            let size = match (class.size, step) {
                (size, None) => size.unwrap_or(0).max(end),
                (Some(size), Some(step)) if step.is_multiple_of(size) => size,
                (None, Some(step))
                    if end <= step
                        && step <= LARGEST_ELEMENT
                        && class.layout.placed(Some(step), pointer) =>
                {
                    class.size = Some(step);
                    step
                }
                _ => continue,
            };
            let mut span = Span {
                class: Some(at),
                step: step.map(|_| size),
                ..Span::new(start, size)
            };
            let rest = there.partition_point(|access| access.address == start);
            let end = there.partition_point(|access| span.bytes.contains(&access.address));
            // Other pointers of the class may lead to something larger that begins alike, so
            // that what else is accessed there may be other data.
            if step.is_none() && rest < end {
                let reached = forward.reached(*node, size, flow, summaries, pointer);
                let fits = |access: &Access| {
                    let offset = access.address - start;
                    class.layout.has(offset, access.bytes(), pointer)
                };
                if reached.end < size {
                    if let Some((part, bytes)) = reached.structure(pointer) {
                        span.bytes.end = start.saturating_add(bytes);
                        span.class = Some(known + parts.len());
                        parts.push(part);
                    } else if !there[rest..end].iter().all(fits) {
                        continue;
                    }
                }
            }
            found.structures.push(span);
        }
    }
    classes.extend(parts);
    found
}

/// The members that `accesses`, each at its distance from the start of an element of `size`
/// bytes, show of it.
fn members(accesses: &[(u64, &Access)], size: u64) -> Option<Layout> {
    let mut fields: BTreeMap<(u64, u8), Shown> = BTreeMap::new();
    let mut indexed = Vec::new();
    for (offset, access) in accesses {
        let Ok(width @ 1..=8) = u8::try_from(access.bytes()) else {
            continue;
        };
        let shown = match access.form {
            Form::Float(precision) if precision.bits() == width * 8 => Shown::Float,
            _ => Shown::Unsigned,
        };
        if access.array.is_some() && access.step != size {
            indexed.push(Indexed {
                constant: *offset,
                width,
                stride: access.step,
                shown,
            });
        } else {
            let known = fields.entry((*offset, width)).or_default();
            *known = shown.max(*known);
        }
    }
    let arrays = place_members(&indexed, &mut fields);
    let fields = settle(&fields)?;
    Some(Layout {
        fields,
        arrays,
        ..Layout::default()
    })
}

/// Those of the program that are structures, in order, and where each datum starts of which
/// more is known than that it is filled. The classes learn what the accesses to the data show
/// of them, and those no pointer leads to are added.
pub(super) fn structured(
    classes: &mut Vec<Class>,
    flow: &Flow<'_>,
    summaries: &[&Summary],
    data: &mut DataAccesses,
) -> (Vec<Datum>, Vec<u64>) {
    let pointer = data.pointer;
    let accesses = &data.accesses;
    let Pointed {
        mut structures,
        values,
    } = pointed(classes, flow, summaries, accesses, pointer);
    structures.sort_by_key(|span| (span.bytes.start, std::cmp::Reverse(span.bytes.end)));
    let known = accesses
        .iter()
        .filter(|access| access.bytes() != 0)
        .map(|access| Span::new(access.address, access.bytes()));
    let given = data
        .given
        .iter()
        .map(|(start, bytes)| Span::new(*start, *bytes));
    let mut spans: Vec<Span> = known
        .chain(given)
        .chain(elements(accesses, &structures))
        .collect();
    spans.sort_by_key(|span| (span.bytes.start, std::cmp::Reverse(span.bytes.end)));
    let longest = |spans: &[Span]| {
        let lengths = spans.iter().map(|span| span.bytes.end - span.bytes.start);
        lengths.max().unwrap_or(0)
    };
    let (longest_known, longest_structure) = (longest(&spans), longest(&structures));
    let near = |spans: &'_ [Span], longest: u64, span: &Span| {
        let first = spans
            .partition_point(|other| other.bytes.start.saturating_add(longest) <= span.bytes.start);
        let last = spans.partition_point(|other| other.bytes.start < span.bytes.end);
        spans[first..last.max(first)]
            .iter()
            .any(|other| other.crosses(span))
    };
    // An index inside it that moves between values narrower than the member it is in is one of
    // other data.
    let holds_other_values = |span: &Span| {
        let layout = &classes[span.class.expect("the span of a structure")].layout;
        let from = accesses.partition_point(|access| access.address < span.bytes.start);
        let to = accesses.partition_point(|access| access.address < span.bytes.end);
        let mut inside = accesses[from..to.max(from)].iter();
        inside.any(|access| {
            let offset = access.address - span.bytes.start;
            access.array.is_some()
                && access.step == access.bytes()
                && layout.fields.iter().any(|(start, ty)| {
                    let width = ty.size(pointer).map_or(0, u64::from);
                    width > access.step && (*start..start + width).contains(&offset)
                })
        })
    };
    let believed: Vec<Span> = structures
        .iter()
        .filter(|span| {
            !near(&spans, longest_known, span)
                && !near(&structures, longest_structure, span)
                && !holds_other_values(span)
        })
        .cloned()
        .collect();
    spans.extend(believed);
    spans.sort_by_key(|span| (span.bytes.start, std::cmp::Reverse(span.bytes.end)));

    let mut found = Vec::new();
    let mut starts = Vec::new();
    let mut rest = spans.as_slice();
    while let Some(first) = rest.first() {
        let mut bytes = first.bytes.clone();
        let mut count = 1;
        while let Some(next) = rest.get(count)
            && next.bytes.start < bytes.end
        {
            bytes.end = bytes.end.max(next.bytes.end);
            count += 1;
        }
        let (own, others) = rest.split_at(count);
        rest = others;
        let from = accesses.partition_point(|access| access.address < bytes.start);
        let to = accesses.partition_point(|access| access.address < bytes.end);
        let accesses = &accesses[from..to];
        if !accesses.iter().all(|access| access.fills) {
            starts.push(bytes.start);
        }
        found.extend(datum(classes, own, bytes, accesses, pointer));
    }
    data.point(values.into_iter());
    (found, starts)
}

/// What `spans`, which hold all of `bytes`, make of them, where that is a structure.
fn datum(
    classes: &mut Vec<Class>,
    spans: &[Span],
    bytes: Range<u64>,
    accesses: &[Access],
    pointer: u8,
) -> Option<Datum> {
    let start = bytes.start;
    let at_start = || spans.iter().filter(|span| span.bytes.start == start);
    let structure = at_start()
        .filter(|span| span.class.is_some())
        .max_by_key(|span| (span.step.is_some(), span.bytes.end));
    // An index that moves between values of one width shows an array of them, which code
    // that reads the first few on their own does not tell from a structure.
    let values = accesses.iter().find(|access| {
        access.address == start && access.array.is_some() && access.step == access.bytes()
    });
    let structure = structure.filter(|span| {
        let layout = &classes[span.class.expect("the span of a structure")].layout;
        values.is_none_or(|access| !layout.is_array_of(access.step, pointer))
    });
    let step = at_start().filter_map(|span| span.step).max();
    let size = bytes.end - start;
    let placed = |element: u64| -> Vec<(u64, &Access)> {
        accesses
            .iter()
            .map(|access| (access.address - start, access))
            .filter(|(offset, access)| offset + access.bytes() <= element && access.bytes() != 0)
            .collect()
    };
    let datum = |class: usize, is_array: bool| Datum {
        start,
        size,
        class,
        is_array,
    };
    if let Some(span) = structure {
        let class = span.class.expect("the span of a structure");
        let element = span.bytes.end - span.bytes.start;
        let known = &mut classes[class];
        for one in placed(element) {
            if let Some(shown) = members(&[one], element)
                && let Some(merged) = known.layout.merged(&shown, known.size, pointer)
            {
                known.layout = Rc::new(merged);
            }
        }
        return Some(datum(class, span.step.is_some()));
    }
    let (element, is_array) = match step {
        Some(step) => (step, true),
        None => (size, false),
    };
    let within = placed(element);
    let layout = members(&within, element)?;
    if !layout.placed(Some(element), pointer) {
        return None;
    }
    let members = layout.members(pointer);
    // One value alone is what is there, or fills each element.
    let starts = layout.fields.first().is_none_or(|(offset, _)| *offset == 0);
    let fills = starts && layout.end(pointer) == element;
    if members == 0 || members == 1 && (!is_array || fills) {
        return None;
    }
    // Values of one width that an index moves between are an array of them, whatever else moves
    // in rows.
    if values.is_some_and(|access| layout.is_array_of(access.step, pointer)) {
        return None;
    }
    let class = classes.len();
    classes.push(Class::of(layout, Some(element)));
    Some(datum(class, is_array))
}

impl Datum {
    pub(super) fn ty(&self, name: &str) -> CType {
        let structure = CType::Named(format!("struct {name}"));
        if self.is_array {
            CType::Array(Box::new(structure))
        } else {
            structure
        }
    }
}
