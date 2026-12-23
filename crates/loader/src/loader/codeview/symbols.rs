use super::{
    CodeViewData, Procedure, Symbol,
    frame_data::{self, FrameBase},
    locations,
    machine::{Base, Machine},
    records::{Reader, leaf, records, symbol},
    types::{Types, source, valid_identifier},
};
use crate::loader::Image;
use crate::loader::aggregates::is_aggregate;
use crate::loader::discover::read_word;
use crate::loader::dwarf::FunctionTypes;
use crate::loader::qualifiers::assignable;
use vlk_types::types::DebugLocal;
use vlk_types::types::calls::{FunctionSource, TypeSource};
use vlk_types::types::{AbiIssue, CType};

#[derive(Debug)]
struct Variable {
    name: String,
    ty: u32,
    parameter: bool,
    location: Option<(Base, i64)>,
    ranges: usize,
    register: Option<u16>,
}

impl Variable {
    fn invalidate(&mut self) {
        self.ranges += 1;
        self.location = None;
        self.register = None;
    }
}

#[derive(Debug)]
struct PendingProcedure {
    addr: u64,
    size: u64,
    name: String,
    ty: u32,
    frame_size: Option<u32>,
    flags: u32,
    variables: Vec<Variable>,
    depth: usize,
    current: Option<usize>,
    inlined: Option<usize>,
}

pub fn read(data: &mut CodeViewData, bytes: &[u8], sections: &[(u64, u64)], ids: bool) {
    let machine = data.types.machine;
    let mut pending: Option<PendingProcedure> = None;
    let mut budget = bytes.len() / 4;
    for (kind, bytes) in records(bytes) {
        let mut reader = Reader(bytes);
        if !matches!(kind, symbol::DEFRANGE..=symbol::DEFRANGE_REGISTER_REL)
            && let Some(function) = pending.as_mut()
        {
            function.current = None;
        }
        match kind {
            symbol::LDATA32 | symbol::GDATA32 | symbol::PUB32 => {
                data.symbols.extend(named(reader, sections, kind));
            }
            symbol::LPROC32 | symbol::GPROC32 | symbol::LPROC32_ID | symbol::GPROC32_ID => {
                if let Some(function) = pending.take() {
                    finish(data, function, &mut budget);
                }
                pending = procedure_start(data, reader, sections, kind, ids);
            }
            symbol::END | symbol::INLINESITE_END | symbol::PROC_ID_END => {
                let Some(function) = pending.as_mut() else {
                    continue;
                };
                if function.depth > 0 {
                    if function.inlined == Some(function.depth) {
                        function.inlined = None;
                    }
                    function.depth -= 1;
                } else if let Some(function) = pending.take() {
                    finish(data, function, &mut budget);
                }
            }
            symbol::BLOCK32 | symbol::INLINESITE | symbol::INLINESITE2 => {
                if let Some(function) = pending.as_mut() {
                    function.depth = function.depth.saturating_add(1);
                    if kind != symbol::BLOCK32 && function.inlined.is_none() {
                        function.inlined = Some(function.depth);
                    }
                }
            }
            symbol::FRAMEPROC => {
                let Some(function) = pending.as_mut() else {
                    continue;
                };
                if let Some(flags) = read_word(bytes, 22) {
                    function.frame_size = reader.u32();
                    function.flags = flags;
                }
            }
            symbol::LOCAL => {
                let Some(function) = pending.as_mut() else {
                    continue;
                };
                if function.inlined.is_some() {
                    continue;
                }
                let (Some(ty), Some(flags), Some(text)) =
                    (reader.u32(), reader.u16(), reader.name())
                else {
                    continue;
                };
                function.variables.push(Variable {
                    name: text,
                    ty,
                    parameter: flags & 1 != 0 && function.depth == 0,
                    location: None,
                    ranges: if flags & !3 == 0 { 0 } else { 2 },
                    register: None,
                });
                function.current = Some(function.variables.len() - 1);
            }
            symbol::DEFRANGE_REGISTER => {
                if let Some(function) = pending.as_mut() {
                    register_location(function, reader, sections, machine);
                }
            }
            symbol::DEFRANGE_FRAMEPOINTER_REL | symbol::DEFRANGE_FRAMEPOINTER_REL_FULL_SCOPE => {
                if let Some(function) = pending.as_mut() {
                    frame_location(function, reader, sections, kind, machine);
                }
            }
            symbol::DEFRANGE_REGISTER_REL => {
                if let Some(function) = pending.as_mut() {
                    based_location(function, reader, sections, machine);
                }
            }
            symbol::REGREL32 | symbol::BPREL32 => {
                let Some(function) = pending.as_mut() else {
                    continue;
                };
                let (Some(offset), Some(ty)) = (reader.u32(), reader.u32()) else {
                    continue;
                };
                let base = if kind == symbol::REGREL32 {
                    let Some(register) = reader.u16() else {
                        continue;
                    };
                    machine.base(register)
                } else {
                    Some(Base::Frame)
                };
                let Some(text) = reader.name() else {
                    continue;
                };
                function.variables.push(Variable {
                    name: text,
                    ty,
                    parameter: false,
                    location: base.map(|base| (base, i64::from(offset as i32))),
                    ranges: 1,
                    register: None,
                });
            }
            symbol::DEFRANGE..=symbol::DEFRANGE_FRAMEPOINTER_REL_FULL_SCOPE => {
                if let Some(function) = pending.as_mut()
                    && let Some(variable) = function
                        .current
                        .and_then(|index| function.variables.get_mut(index))
                {
                    variable.invalidate();
                }
            }
            _ => {}
        }
    }
    if let Some(function) = pending {
        finish(data, function, &mut budget);
    }
}

/// The data or the public symbol of a record. A string without a name of its
/// own has one the compiler made from its text.
fn named(mut reader: Reader<'_>, sections: &[(u64, u64)], kind: u16) -> Option<Symbol> {
    let first = reader.u32()?;
    let (offset, segment, name) = (reader.u32()?, reader.u16()?, reader.name()?);
    if name.is_empty() || name.starts_with("??_C@") {
        return None;
    }
    let (base, length) = section(sections, segment)?;
    if u64::from(offset) >= length {
        return None;
    }
    let public = kind == symbol::PUB32;
    Some(Symbol {
        address: base.checked_add(offset.into())?,
        name,
        function: public && first & 2 != 0,
        ty: (!public).then_some(first),
    })
}

/// The address and size of the section a symbol counts from one.
fn section(sections: &[(u64, u64)], segment: u16) -> Option<(u64, u64)> {
    let index = usize::from(segment).checked_sub(1)?;
    sections.get(index).copied()
}

/// The procedure a procedure symbol opens, placed by the section it names.
/// `None` when the record is cut short or lies outside its section. An
/// identifier symbol names its type through the identifier records.
fn procedure_start(
    data: &CodeViewData,
    mut reader: Reader<'_>,
    sections: &[(u64, u64)],
    kind: u16,
    ids: bool,
) -> Option<PendingProcedure> {
    if reader.take(12).is_none() {
        return None;
    }
    let size = reader.u32()?;
    if reader.take(8).is_none() {
        return None;
    }
    let (Some(mut ty), Some(offset), Some(segment)) = (reader.u32(), reader.u32(), reader.u16())
    else {
        return None;
    };
    if reader.take(1).is_none() {
        return None;
    }
    let text = reader.name()?;
    let (base, length) = section(sections, segment)?;
    if u64::from(offset).saturating_add(u64::from(size)) > length || size == 0 {
        return None;
    }
    let addr = base.checked_add(u64::from(offset))?;
    if matches!(kind, symbol::LPROC32_ID | symbol::GPROC32_ID) {
        let types = if ids { &data.ids } else { &data.types };
        ty = match types.record(ty) {
            Some((leaf::FUNC_ID | leaf::MFUNC_ID, mut record)) => {
                if record.u32().is_some() {
                    record.u32().unwrap_or(u32::MAX)
                } else {
                    u32::MAX
                }
            }
            _ => u32::MAX,
        };
    }
    Some(PendingProcedure {
        addr,
        size: u64::from(size),
        name: text,
        ty,
        frame_size: None,
        flags: 0,
        variables: Vec::new(),
        depth: 0,
        current: None,
        inlined: None,
    })
}

fn register_location(
    function: &mut PendingProcedure,
    mut reader: Reader<'_>,
    sections: &[(u64, u64)],
    machine: Machine,
) {
    let Some(variable) = function
        .current
        .and_then(|index| function.variables.get_mut(index))
    else {
        return;
    };
    variable.invalidate();
    let (Some(register), Some(attributes), Some(start), Some(segment), Some(length)) = (
        reader.u16(),
        reader.u16(),
        reader.u32(),
        reader.u16(),
        reader.u16(),
    ) else {
        return;
    };
    if attributes != 0 || !reader.0.is_empty() || variable.ranges != 1 {
        return;
    }
    let Some((base, _)) = section(sections, segment) else {
        return;
    };
    if base.checked_add(u64::from(start)) != Some(function.addr)
        || u64::from(length) < function.size
    {
        return;
    }
    variable.register = machine.register(register);
}

/// Whether the range that `reader` has left is one without gaps from the prologue of the
/// function at `address` to the end of its `size` bytes: a short lifetime cannot name a
/// slot for the entire function.
fn covers(mut reader: Reader<'_>, sections: &[(u64, u64)], address: u64, size: u64) -> bool {
    let (Some(start), Some(segment), Some(length)) = (reader.u32(), reader.u16(), reader.u16())
    else {
        return false;
    };
    let start = section(sections, segment).and_then(|(base, _)| base.checked_add(start.into()));
    reader.0.is_empty()
        && start.is_some_and(|start| {
            start >= address
                && start <= address.saturating_add(128)
                && start.saturating_add(length.into()) >= address.saturating_add(size)
        })
}

/// A place counted from a register that the record names.
fn based_location(
    function: &mut PendingProcedure,
    mut reader: Reader<'_>,
    sections: &[(u64, u64)],
    machine: Machine,
) {
    let (address, size) = (function.addr, function.size);
    let Some(variable) = function
        .current
        .and_then(|index| function.variables.get_mut(index))
    else {
        return;
    };
    variable.invalidate();
    // Flags tell that the place is of a part of the variable.
    let (Some(register), Some(0), Some(offset)) = (reader.u16(), reader.u16(), reader.u32()) else {
        return;
    };
    if variable.ranges == 1 && covers(reader, sections, address, size) {
        let base = machine.base(register);
        variable.location = base.map(|base| (base, i64::from(offset as i32)));
    }
}

fn frame_location(
    function: &mut PendingProcedure,
    mut reader: Reader<'_>,
    sections: &[(u64, u64)],
    kind: u16,
    machine: Machine,
) {
    let flags = function.flags;
    let (address, size) = (function.addr, function.size);
    let Some(variable) = function
        .current
        .and_then(|index| function.variables.get_mut(index))
    else {
        return;
    };
    variable.invalidate();
    let Some(offset) = reader.u32().map(|n| i64::from(n as i32)) else {
        return;
    };
    let base = machine.encoded_base(flags >> if variable.parameter { 16 } else { 14 } & 3);
    if variable.ranges == 1
        && (kind == symbol::DEFRANGE_FRAMEPOINTER_REL_FULL_SCOPE
            || covers(reader, sections, address, size))
    {
        variable.location = base.map(|base| (base, offset));
    }
}

fn finish(data: &mut CodeViewData, function: PendingProcedure, budget: &mut usize) {
    let types = &data.types;
    let signature = types
        .procedure(function.ty)
        .filter(|(_, args, ..)| {
            if *budget == 0 || args.len() > *budget {
                return false;
            }
            *budget -= args.len();
            true
        })
        .map(|(ret, args, variadic, convention)| {
            let parameters: Vec<_> = function
                .variables
                .iter()
                .filter(|var| var.parameter)
                .collect();
            FunctionTypes {
                locals: Vec::new(),
                registers: function
                    .variables
                    .iter()
                    .filter(|var| valid_identifier(&var.name))
                    .filter_map(|var| var.register.map(|reg| (reg, var.name.clone())))
                    .collect(),
                param_function_results: Vec::new(),
                params: args
                    .iter()
                    .enumerate()
                    .map(|(i, ty)| {
                        (
                            parameters
                                .get(i)
                                .filter(|var| {
                                    parameters.len() == args.len()
                                        && of_value(types, var.ty) == of_value(types, *ty)
                                        && valid_identifier(&var.name)
                                })
                                .map(|var| var.name.clone()),
                            of_value(types, *ty),
                        )
                    })
                    .collect(),
                ret: of_value(types, ret),
                ret_aggregate_size: aggregate_size(types, ret),
                param_aggregate_sizes: args.iter().map(|ty| aggregate_size(types, *ty)).collect(),
                variadic,
                param_layouts: args
                    .iter()
                    .map(|ty| {
                        types
                            .layout_with_budget(*ty, 16, budget)
                            .ok_or(AbiIssue::UnknownLayout)
                    })
                    .collect(),
                ret_layout: if ret == 3 {
                    Ok(None)
                } else {
                    types
                        .layout_with_budget(ret, 16, budget)
                        .map(Some)
                        .ok_or(AbiIssue::UnknownLayout)
                },
                abi: Ok(vlk_types::types::Abi::new(
                    convention,
                    vlk_base::target::Format::Pe,
                )),
                source: FunctionSource {
                    function: TypeSource {
                        unit: super::SOURCE,
                        die: data.procedures.len(),
                    },
                    parameters: args.iter().map(|ty| Some(source(*ty))).collect(),
                    result: (ret != 3).then(|| source(ret)),
                },
            }
        });
    data.procedures.push(Procedure {
        addr: function.addr,
        size: function.size,
        name: function.name,
        signature,
        frame: function.frame_size.map(locations::Frame::of_size),
        variables: function
            .variables
            .into_iter()
            .filter_map(|var| {
                if !valid_identifier(&var.name) {
                    return None;
                }
                var.location
                    .map(|(base, offset)| (var.name, var.ty, base, offset))
            })
            .collect(),
    });
}

/// The type of what a function takes or returns, which its qualifiers say
/// nothing of.
fn of_value(types: &Types, index: u32) -> Option<CType> {
    types.spelling(index, 16).map(|ty| ty.unqualified())
}

fn aggregate_size(types: &Types, index: u32) -> Option<u64> {
    match types.spelling(index, 16) {
        Some(CType::Named(text)) if is_aggregate(&text) => {
            types.layout(index, 16).map(|layout| layout.size)
        }
        _ => None,
    }
}

pub(super) fn locals(data: &CodeViewData, image: &Image, procedure: &Procedure) -> Vec<DebugLocal> {
    let frame = procedure.frame.as_ref();
    let code = |longest: u64| image.read_vaddr(procedure.addr, procedure.size.min(longest));
    let end = procedure.addr.saturating_add(procedure.size);
    let recorded =
        frame_data::of_body(&data.frame_data, procedure.addr..end).and_then(|frame| frame.base);
    let (sp, bp) = match data.types.machine {
        Machine::X86 => (
            match recorded {
                Some(FrameBase::AboveEsp(taken)) => Some(-taken),
                _ => None,
            },
            code(16).and_then(locations::ebp),
        ),
        _ => (
            frame.map(|frame| frame.sp),
            frame.and_then(|frame| frame.base_pointer(code(frame.prologue.into())?)),
        ),
    };
    procedure
        .variables
        .iter()
        .filter_map(|(name, ty, base, offset)| {
            let base = match base {
                Base::Stack => sp,
                Base::Frame => bp,
                Base::FrameData => match recorded? {
                    FrameBase::AboveEsp(_) => Some(0),
                    FrameBase::AboveEbp(above) => bp.and_then(|bp| bp.checked_add(above)),
                },
            };
            let slot = base.and_then(|base| base.checked_add(*offset))?;
            let (Some(ty), Some(layout)) = (
                data.types.spelling(*ty, 16).map(assignable),
                data.types.layout(*ty, 16),
            ) else {
                return None;
            };
            Some(DebugLocal {
                name: name.clone(),
                ty,
                slot,
                size: layout.size,
            })
        })
        .collect()
}
