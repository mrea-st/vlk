use super::globals::View;
use super::{CType, Ctx, Expr, Node, Stmt, StmtKind, expr, naming};
use rustc_hash::{FxHashMap, FxHashSet};
use std::sync::Arc;
use vlk_arch::arch::RegisterIndex;
use vlk_ir::ir::cfg::Liveness;
use vlk_ir::ir::{BinOp, VARIABLE_BASE};

struct Transfer {
    consumed: usize,
    text: String,
    function: Option<super::InlineFunction>,
}

fn memory_function(function: &str, bytes: u64) -> super::InlineFunction {
    super::InlineFunction {
        function: function.to_owned(),
        bytes: Some(bytes),
    }
}

pub(super) fn single_use_loads(
    ir: &vlk_ir::ir::FunctionIr,
    liveness: impl FnOnce() -> Arc<Liveness>,
) -> FxHashSet<(RegisterIndex, Expr)> {
    let loads = |stmt: &Stmt| {
        matches!(&stmt.kind, StmtKind::Assign {
            dest, value: Expr::Load { width: 8, .. },
            ..
        } if dest.width == 64 && (dest.index >= VARIABLE_BASE || vlk_arch::arch::vector_half(ir.isa, dest.index).is_some()))
    };
    let unsigned = |stmt: &Stmt| {
        loads(stmt)
            && matches!(
                &stmt.kind,
                StmtKind::Assign {
                    value: Expr::Load { signed: false, .. },
                    ..
                }
            )
    };
    if !ir.code.blocks.iter().any(|block| {
        let mut pairs = block.stmts.windows(2);
        pairs.any(|pair| pair.iter().all(unsigned))
    }) {
        return FxHashSet::default();
    }
    let mut eligible = FxHashMap::default();
    let liveness = liveness();
    for (index, block) in ir.code.blocks.iter().enumerate() {
        if !block.stmts.iter().any(loads) {
            continue;
        }
        let mut counts: FxHashMap<_, usize> = liveness
            .at_end(index)
            .registers()
            .map(|register| (register, 2))
            .collect();
        // Where each register is next written.
        let mut written = FxHashMap::default();
        for (position, stmt) in block.stmts.iter().enumerate().rev() {
            if let StmtKind::Assign { dest, value, .. } = &stmt.kind
                && loads(stmt)
            {
                let end = written.get(&dest.index).copied();
                let end = end.unwrap_or(block.stmts.len() - 1);
                let once = !vlk_ir::ir::cfg::opaque(block)
                    && counts.get(&dest.index) == Some(&1)
                    && !liveness.unwound(index, position + 1..end + 1, dest.index);
                // Identical loads can occur in separate blocks. Every such
                // definition must qualify because structured output has no
                // original statement addresses.
                eligible
                    .entry((dest.index, value.clone()))
                    .and_modify(|allowed| *allowed &= once)
                    .or_insert(once);
            }
            let (writes, reads) = vlk_ir::ir::visit::statement_registers(stmt);
            for register in writes {
                counts.remove(&register);
                written.insert(register, position);
            }
            for register in reads {
                let count = counts.entry(register).or_default();
                *count = count.saturating_add(1).min(2);
            }
        }
    }
    eligible
        .into_iter()
        .filter_map(|(key, allowed)| allowed.then_some(key))
        .collect()
}

// Only pure address arithmetic can be evaluated after the other loads.
fn is_pure_address(value: &Expr, ctx: &Ctx<'_>) -> bool {
    if ctx
        .place(value)
        .is_some_and(|place| place.variable.is_some() || place.address.is_some())
    {
        return false;
    }
    match value {
        Expr::Reg { index, width: 64 } => *index != vlk_arch::arch::stack_pointer(ctx.isa),
        Expr::Const(..) => value
            .place()
            .is_none_or(|place| !ctx.symbols.data.contains_key(&place) && !ctx.is_data(place, 1)),
        Expr::Bin {
            op: BinOp::Add | BinOp::Sub | BinOp::Mul,
            lhs,
            rhs,
            ..
        } => is_pure_address(lhs, ctx) && is_pure_address(rhs, ctx),
        _ => false,
    }
}

fn is_transfer_address(value: &Expr, bytes: u64, ctx: &Ctx<'_>) -> bool {
    // A copy of bytes reads and writes in steps of its own.
    if ctx.is_volatile(value) {
        return false;
    }
    // Adjacency in the image does not prove that named globals form one C object.
    if matches!(value, Expr::Const(address, _)
        if ctx.globals.containing(*address).is_some() || ctx.globals.target(*address).is_some())
    {
        return false;
    }
    if let Some((_, remaining)) = ctx.place(value).and_then(|place| place.transfer.as_ref()) {
        return *remaining >= bytes;
    }
    if let Expr::Const(value, _) = value {
        return ctx.is_data(*value, bytes);
    }
    is_pure_address(value, ctx)
}

/// Whether all `bytes` from the address `value` are known to be one object, where that is known
/// of data at all.
fn is_one_object(value: &Expr, bytes: u64, ctx: &Ctx<'_>) -> bool {
    let (Expr::Const(start, _), Some(extents)) = (value, &ctx.ir.types.data_extents) else {
        return true;
    };
    let end = start.saturating_add(bytes);
    data_address(value, bytes, ctx).is_some()
        || extents.iter().any(|(from, to)| from <= start && end <= *to)
            && !(start + 1..end).any(|address| ctx.globals.is_named(address))
}

/// The address `value` in an object of data that holds all `bytes` from there.
fn data_address(value: &Expr, bytes: u64, ctx: &Ctx<'_>) -> Option<String> {
    if ctx.is_volatile(value) {
        return None;
    }
    // A structure is declared no longer than its members are known.
    if let Some((start, offset, structure)) = naming::data_structure(value, ctx)
        && !ctx.globals.is_array(start)
        && let Some(known) = (ctx.ir.types.structures.iter()).find(|known| known.name == structure)
    {
        let pointer = vlk_arch::arch::pointer_bytes(ctx.isa);
        let ends = known.fields.iter().map(|(at, ty)| match ty {
            CType::Array(_) => u64::MAX,
            _ => at + ty.size(pointer).map_or(0, u64::from),
        });
        if offset + bytes > known.size.or_else(|| ends.max())? {
            return None;
        }
    }
    ctx.globals.bytes_at(value.place()?, bytes)
}

fn is_copy_address(value: &Expr, bytes: u64, ctx: &Ctx<'_>) -> bool {
    is_transfer_address(value, bytes, ctx) || data_address(value, bytes, ctx).is_some()
}

pub(super) fn copy_address(value: &Expr, bytes: u64, view: View, ctx: &Ctx<'_>) -> Option<String> {
    if !is_transfer_address(value, bytes, ctx) {
        return None;
    }
    if let Some((pointer, _)) = ctx.place(value).and_then(|place| place.transfer.as_ref()) {
        return Some(pointer.clone());
    }
    // A member's address reaches that member only, so a wider range starts
    // at bytes from the structure's pointer.
    if naming::member_pointer(value, ctx).is_some_and(|(_, width)| width < bytes) {
        return expr::member_bytes(value, ctx);
    }
    if let Expr::Const(address, _) = value {
        if bytes > view.width() {
            return Some(ctx.globals.array_pointer(*address, view, bytes));
        }
        return naming::global_pointer(value, view, ctx);
    }
    let address = expr::pointer_operand(value, ctx);
    Some(if address.is_pointer() {
        naming::whole(address.text)
    } else {
        format!("(void *){}", address.within(12, false).text)
    })
}

fn address_terms(value: &Expr) -> Option<(Vec<&Expr>, i64)> {
    let mut terms = Vec::new();
    vlk_ir::ir::visit::sum_terms(value, false, &mut terms);
    let mut base = Vec::new();
    let mut offset = 0i64;
    for (term, negative) in terms {
        if let Expr::Const(value, _) = term {
            offset = if negative {
                offset.checked_sub(*value as i64)?
            } else {
                offset.checked_add(*value as i64)?
            };
        } else if negative {
            return None;
        } else {
            base.push(term);
        }
    }
    Some((base, offset))
}

fn follows(first: &Expr, next: &Expr, bytes: u64) -> bool {
    let (Some((base, start)), Some((next_base, next_start))) =
        (address_terms(first), address_terms(next))
    else {
        return false;
    };
    let Ok(bytes) = i64::try_from(bytes) else {
        return false;
    };
    base == next_base && start.checked_add(bytes) == Some(next_start)
}

fn disjoint(source: &Expr, destination: &Expr, bytes: u64) -> bool {
    let (Some((source, start)), Some((destination, end))) =
        (address_terms(source), address_terms(destination))
    else {
        return false;
    };
    source == destination
        && start
            .checked_sub(end)
            .is_some_and(|distance| distance.unsigned_abs() >= bytes)
}

fn whole_elements(source: &Expr, destination: &Expr, bytes: u64, ctx: &Ctx<'_>) -> bool {
    match (
        naming::element_index(source, ctx),
        naming::element_index(destination, ctx),
    ) {
        (Some((source, size, _)), Some((destination, other_size, _))) => {
            source == destination && size == bytes && other_size == bytes
        }
        _ => source == destination,
    }
}

fn record_value(value: &Expr, pointer: &str, bytes: u64, ctx: &Ctx<'_>) -> String {
    if let Some((base, size, index)) = naming::element_index(value, ctx)
        && size == bytes
    {
        return format!("{base}[{}]", super::render_expr(&index, ctx));
    }
    match naming::object(pointer) {
        Some(object) => object.to_owned(),
        None => format!("*({pointer})"),
    }
}

fn copyable_record_type(
    source: &Expr,
    destination: &Expr,
    bytes: u64,
    ctx: &Ctx<'_>,
) -> Option<String> {
    let source = naming::pointer_target(source, ctx)?;
    let destination = naming::pointer_target(destination, ctx)?;
    let name = source.structure()?;
    if destination.structure() != Some(name) {
        return None;
    }
    if ctx
        .arrays
        .get(name)
        .is_none_or(|layout| layout.size != bytes)
    {
        return None;
    }
    let mut fields: Vec<_> = ctx
        .members
        .values()
        .filter(|field| field.structure == name)
        .collect();
    fields.sort_by_key(|field| field.offset);
    let mut end = 0;
    for field in fields {
        // Structure assignment need not copy padding. Restrict this form to
        // records entirely covered by integer members.
        let CType::Int { bytes: width, .. } = field.ty else {
            return None;
        };
        if !matches!(width, 1 | 2 | 4 | 8)
            || field.offset < 0
            || field.offset as u64 != end
            || field.width != u64::from(width)
            || !end.is_multiple_of(u64::from(width))
        {
            return None;
        }
        end = end.checked_add(field.width)?;
    }
    (end == bytes).then(|| format!("struct {name}"))
}

/// Repeated byte stores and complete scalar copies. A byte temporary preserves
/// every byte, including padding, when a copy needs to snapshot overlapping ranges.
pub(super) fn render(nodes: &[Node], ctx: &Ctx<'_>) -> Option<(usize, String)> {
    let transfer = fill(nodes, ctx)
        .or_else(|| string_copy(nodes, ctx))
        .or_else(|| copy(nodes, ctx))?;
    if let Some(function) = transfer.function {
        if super::string_functions::is_current_function(&function.function, ctx) {
            return None;
        }
        ctx.inline_functions.borrow_mut().push(function);
    }
    Some((transfer.consumed, transfer.text))
}

struct FillRange<'a> {
    start: &'a Expr,
    bytes: u64,
}

fn string_copy(nodes: &[Node], ctx: &Ctx<'_>) -> Option<Transfer> {
    let mut start = None;
    let mut bytes = 0;
    let mut stored = std::collections::BTreeMap::new();
    let mut count = 0;
    let mut candidate = None;
    for node in nodes.iter().take(32) {
        let Node::Stmt(Stmt {
            kind:
                StmtKind::Store {
                    addr,
                    value: Expr::Const(value, _),
                    width,
                    ..
                },
            ..
        }) = node
        else {
            break;
        };
        if !matches!(width, 1 | 2 | 4 | 8) || !is_transfer_address(addr, u64::from(*width), ctx) {
            break;
        }
        let Some((_, offset)) = address_terms(addr) else {
            break;
        };
        let next = match start {
            Some(first) => filled_range(first, addr, bytes, *width),
            None => Some(FillRange {
                start: addr,
                bytes: u64::from(*width),
            }),
        };
        let Some(next) = next else { break };
        for part in 0..*width {
            let offset = offset.checked_add(i64::from(part))?;
            // The byte of the value that lies at this address.
            let place = if ctx.ir.big_endian {
                *width - 1 - part
            } else {
                part
            };
            stored.insert(offset, (value >> (u32::from(place) * 8)) as u8);
        }
        start = Some(next.start);
        bytes = next.bytes;
        count += 1;
        if count < 2
            || bytes < 4
            || stored.len() as u64 != bytes
            || stored.last_key_value().map(|(_, byte)| *byte) != Some(0)
        {
            continue;
        }
        if stored
            .values()
            .take(stored.len() - 1)
            .any(|byte| !(0x20..0x7f).contains(byte) && *byte != b'\t')
        {
            continue;
        }
        let mut literal = String::new();
        for byte in stored.values().take(stored.len() - 1) {
            match byte {
                b'"' => literal.push_str("\\\""),
                b'\\' => literal.push_str("\\\\"),
                b'?' => literal.push_str("\\?"),
                b'\t' => literal.push_str("\\t"),
                byte => literal.push(char::from(*byte)),
            }
        }
        if !is_one_object(next.start, bytes, ctx) {
            continue;
        }
        let Some(destination) = copy_address(next.start, bytes, View::Unsigned(1), ctx) else {
            continue;
        };
        candidate = Some(Transfer {
            consumed: count,
            text: format!("__builtin_strcpy((char *)({destination}), \"{literal}\");"),
            function: Some(memory_function("strcpy", bytes)),
        });
    }
    candidate
}

fn filled_range<'a>(
    first: &'a Expr,
    next: &'a Expr,
    bytes: u64,
    width: u8,
) -> Option<FillRange<'a>> {
    let (Some((base, start)), Some((next_base, next_start))) =
        (address_terms(first), address_terms(next))
    else {
        return None;
    };
    if base != next_base {
        return None;
    }
    let bytes = i64::try_from(bytes).ok()?;
    let (Some(end), Some(next_end)) = (
        start.checked_add(bytes),
        next_start.checked_add(i64::from(width)),
    ) else {
        return None;
    };
    if next_start > end || next_end < start {
        return None;
    }
    let bytes = end.max(next_end).checked_sub(start.min(next_start))?;
    Some(FillRange {
        start: if next_start < start { next } else { first },
        bytes: bytes as u64,
    })
}

/// Whether another datum starts where the `bytes` from `first` and the store to `next` meet.
fn ends_datum(first: &Expr, next: &Expr, bytes: u64, ctx: &Ctx<'_>) -> bool {
    let (Some(first), Some(next)) = (first.place(), next.place()) else {
        return false;
    };
    let later = if next < first { first } else { next };
    let meet = next < first || next == first.wrapping_add(bytes);
    meet && (ctx.ir.types.data_starts.contains(&later) || ctx.globals.is_named(later))
}

fn fill(nodes: &[Node], ctx: &Ctx<'_>) -> Option<Transfer> {
    let Some(Node::Stmt(Stmt {
        kind: StmtKind::Store {
            width: first_width, ..
        },
        ..
    })) = nodes.first()
    else {
        return None;
    };
    let mut start = None;
    let mut byte = None;
    let mut bytes = 0u64;
    let mut count = 0;
    for node in nodes {
        let Node::Stmt(Stmt {
            kind:
                StmtKind::Store {
                    addr,
                    value: Expr::Const(value, _),
                    width,
                    ..
                },
            ..
        }) = node
        else {
            break;
        };
        if !matches!(width, 1 | 2 | 4 | 8) || !is_transfer_address(addr, u64::from(*width), ctx) {
            break;
        }
        let pattern = value & 0xff;
        if (0..*width).any(|part| (value >> (u32::from(part) * 8)) & 0xff != pattern)
            || byte.is_some_and(|byte| byte != pattern)
        {
            break;
        }
        let next = match start {
            Some(first) => filled_range(first, addr, bytes, *width),
            None => Some(FillRange {
                start: addr,
                bytes: u64::from(*width),
            }),
        };
        let Some(next) = next else {
            break;
        };
        if let Some(first) = start
            && ends_datum(first, addr, bytes, ctx)
        {
            break;
        }
        start = Some(next.start);
        byte = Some(pattern);
        bytes = next.bytes;
        count += 1;
    }
    if count < 2 {
        return None;
    }
    let (Some(start), Some(byte)) = (start, byte) else {
        return None;
    };
    if !is_one_object(start, bytes, ctx) {
        return None;
    }
    let destination = copy_address(start, bytes, View::Unsigned(*first_width), ctx)?;
    let text = format!("__builtin_memset({destination}, 0x{byte:x}, {bytes});");
    Some(Transfer {
        consumed: count,
        text,
        function: Some(memory_function("memset", bytes)),
    })
}

/// The words a copy reads, each once, before the first it writes: in registers, and the last
/// one in the first store itself.
fn copied_words<'a>(nodes: &'a [Node], ctx: &Ctx<'_>) -> Vec<(Option<RegisterIndex>, &'a Expr)> {
    let mut words: Vec<(Option<RegisterIndex>, &Expr)> = Vec::new();
    for node in nodes {
        match node {
            Node::Stmt(Stmt {
                kind:
                    StmtKind::Assign {
                        dest,
                        value:
                            value @ Expr::Load {
                                addr,
                                width: 8,
                                signed: false,
                            },
                        ..
                    },
                ..
            }) if eligible_load(dest, value, ctx)
                && is_copy_address(addr, 8, ctx)
                && words.iter().all(|(word, _)| *word != Some(dest.index)) =>
            {
                words.push((Some(dest.index), addr));
            }
            Node::Stmt(Stmt {
                kind:
                    StmtKind::Store {
                        value:
                            Expr::Load {
                                addr,
                                width: 8,
                                signed: false,
                            },
                        width: 8,
                        ..
                    },
                ..
            }) if is_copy_address(addr, 8, ctx) => {
                words.push((None, addr));
                break;
            }
            _ => break,
        }
    }
    words
}

/// Words read from one range and written to another, in any order as long as every one is
/// read before the first is written and keeps its place.
fn copy(nodes: &[Node], ctx: &Ctx<'_>) -> Option<Transfer> {
    let mut words = copied_words(nodes, ctx);
    let stored: FxHashSet<RegisterIndex> = nodes[words.len()..]
        .iter()
        .skip_while(
            |node| matches!(node, Node::Stmt(stmt) if matches!(stmt.kind, StmtKind::Assign { .. })),
        )
        .map_while(|node| match node {
            Node::Stmt(Stmt {
                kind: StmtKind::Store { value, .. },
                ..
            }) => Some(value),
            _ => None,
        })
        .filter_map(|value| match value {
            Expr::Reg { index, .. } => Some(*index),
            _ => None,
        })
        .collect();
    // What is read next to the words for another use runs between them and the stores.
    if let Some(end) = words
        .iter()
        .position(|(word, _)| word.is_some_and(|word| !stored.contains(&word)))
    {
        words.truncate(end);
    }
    let direct = words.iter().filter(|(word, _)| word.is_none()).count();
    let mut between = Vec::new();
    if direct == 0 {
        for node in &nodes[words.len()..] {
            let Node::Stmt(
                stmt @ Stmt {
                    kind: StmtKind::Assign { value, dest, .. },
                    ..
                },
            ) = node
            else {
                break;
            };
            if words.iter().any(|(word, _)| {
                word.is_some_and(|word| {
                    word == dest.index || vlk_ir::ir::visit::reads_register(value, word)
                })
            }) {
                return None;
            }
            between.push(stmt);
        }
    }
    if words.len() < 2 {
        return None;
    }
    let first_store = words.len() - direct + between.len();
    let mut stores = Vec::new();
    for (part, node) in nodes
        .get(first_store..first_store + words.len())?
        .iter()
        .enumerate()
    {
        let Node::Stmt(Stmt {
            kind:
                StmtKind::Store {
                    addr,
                    value,
                    width: 8,
                    ..
                },
            ..
        }) = node
        else {
            return None;
        };
        let read = match value {
            Expr::Reg { index, width: 64 } => Some(*index),
            Expr::Load { .. } if part == 0 && direct != 0 => None,
            _ => return None,
        };
        let word = words.iter().position(|(word, _)| *word == read)?;
        if stores.iter().any(|(other, _)| *other == word) || !is_copy_address(addr, 8, ctx) {
            return None;
        }
        stores.push((word, addr));
    }
    let places = words
        .iter()
        .map(|(_, source)| address_terms(source))
        .collect::<Option<Vec<_>>>()?;
    let (base, lowest) = places.iter().min_by_key(|(_, offset)| *offset)?;
    let mut distances = Vec::new();
    for (other, offset) in &places {
        if other != base {
            return None;
        }
        distances.push(u64::try_from(offset.checked_sub(*lowest)?).ok()?);
    }
    let mut sorted = distances.clone();
    sorted.sort_unstable();
    if !sorted
        .iter()
        .enumerate()
        .all(|(part, distance)| *distance == part as u64 * 8)
    {
        return None;
    }
    let start = distances.iter().position(|distance| *distance == 0)?;
    let source = words[start].1;
    let (_, destination) = stores.iter().find(|(word, _)| *word == start)?;
    if !stores
        .iter()
        .all(|(word, addr)| follows(destination, addr, distances[*word]))
    {
        return None;
    }
    // Recovering storage should not introduce a longer snapshot block.
    if words.len() == 2
        && !between.is_empty()
        && (!is_pure_address(source, ctx) || !is_pure_address(destination, ctx))
    {
        return None;
    }
    let addresses = || {
        words
            .iter()
            .map(|(_, addr)| *addr)
            .chain(stores.iter().map(|(_, addr)| *addr))
    };
    if words.iter().any(|(word, _)| {
        word.is_some_and(|word| {
            addresses().any(|addr| vlk_ir::ir::visit::reads_register(addr, word))
        })
    }) {
        return None;
    }
    print_copy(
        source,
        destination,
        words.len() as u64 * 8,
        first_store + words.len(),
        &between,
        ctx,
    )
}

/// A structure assignment where both are one record, else a call, through a temporary
/// when statements run between the reads and writes.
fn print_copy(
    source: &Expr,
    destination: &Expr,
    bytes: u64,
    consumed: usize,
    intervening_statements: &[&Stmt],
    ctx: &Ctx<'_>,
) -> Option<Transfer> {
    if ![source, destination]
        .iter()
        .all(|address| is_one_object(address, bytes, ctx))
    {
        return None;
    }
    let record = copyable_record_type(source, destination, bytes, ctx);
    let part = |address| data_address(address, bytes, ctx);
    // Statements for each member name them, and the bytes of several name none.
    let beyond_member = |address| {
        if part(address).is_some() {
            return false;
        }
        let member = naming::member_pointer(address, ctx).or_else(|| {
            let starts_element = naming::element_index(address, ctx).is_some();
            naming::array_field(address, ctx).filter(|_| !starts_element)
        });
        member.is_some_and(|(_, width)| width < bytes)
    };
    if record.is_none() && [source, destination].into_iter().any(beyond_member) {
        return None;
    }
    let direct =
        disjoint(source, destination, bytes) || whole_elements(source, destination, bytes, ctx);
    let source_value = source;
    let destination_value = destination;
    let address =
        |value| part(value).or_else(|| copy_address(value, bytes, View::Unsigned(1), ctx));
    let source = address(source)?;
    let destination = address(destination)?;
    if !intervening_statements.is_empty() {
        if super::string_functions::is_current_function("memcpy", ctx) {
            return None;
        }
        let statements = intervening_statements
            .iter()
            .map(|stmt| super::render_stmt(stmt, ctx).text())
            .collect::<String>()
            .trim_end()
            .replace('\n', "\n    ");
        let expressions = format!("{source} {destination} {statements}");
        let mut reserved: rustc_hash::FxHashSet<String> = expressions
            .split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
            .map(str::to_owned)
            .collect();
        let temporary = super::vacant_name("transfer", &mut reserved);
        return Some(Transfer {
            consumed,
            text: format!(
                "{{\n    unsigned char {temporary}[{bytes}];\n    __builtin_memcpy({temporary}, {source}, {bytes});\n    {statements}\n    __builtin_memcpy({destination}, {temporary}, {bytes});\n}}"
            ),
            function: None,
        });
    }
    if let Some(ty) = record {
        let source = record_value(source_value, &source, bytes, ctx);
        let destination = record_value(destination_value, &destination, bytes, ctx);
        return Some(Transfer {
            consumed,
            text: if direct {
                format!("{destination} = {source};")
            } else {
                format!("{destination} = (({ty}[1]){{{source}}})[0];")
            },
            function: None,
        });
    }
    Some(Transfer {
        consumed,
        text: format!("__builtin_memmove({destination}, {source}, {bytes});"),
        function: Some(memory_function("memmove", bytes)),
    })
}

fn eligible_load(dest: &vlk_ir::ir::RegRef, value: &Expr, ctx: &Ctx<'_>) -> bool {
    dest.width == 64
        && (dest.index >= VARIABLE_BASE
            || vlk_arch::arch::vector_half(ctx.isa, dest.index).is_some())
        && (ctx.read_once.contains(&dest.index)
            || ctx.transfer_values.contains(&(dest.index, value.clone())))
}

#[cfg(test)]
mod tests;
