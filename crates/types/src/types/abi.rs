use super::{Abi, AbiIssue, Convention, Precision, ValueAbi};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TypeLayout {
    pub size: u64,
    pub alignment: Option<u64>,
    pub kind: LayoutKind,
    pub trivial: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LayoutKind {
    Integer,
    Boolean,
    Pointer,
    Float(Precision),
    /// The C type `long double` where it is neither `double`: 80 bits of x87,
    /// 128 bits, or a pair of doubles.
    LongDouble,
    /// The 16 bytes of a vector register.
    Vector,
    Array {
        element: Box<TypeLayout>,
        count: u64,
    },
    Struct(Vec<LayoutField>),
    Union(Vec<LayoutField>),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LayoutField {
    pub bit_offset: u64,
    pub bit_size: Option<u64>,
    pub defined: bool,
    pub layout: TypeLayout,
}

impl LayoutKind {
    /// How the target passes the 128-bit format of IEEE 754; none where nothing places it.
    #[must_use]
    pub fn quad(isa: vlk_base::target::Isa) -> Option<Self> {
        use vlk_base::target::Isa;
        match isa {
            Isa::RiscV64 | Isa::AArch64 => Some(Self::LongDouble),
            Isa::PowerPc64 => Some(Self::Vector),
            _ => None,
        }
    }
}

impl TypeLayout {
    /// Whether the value is an array, structure or union.
    #[must_use]
    pub fn is_composite(&self) -> bool {
        matches!(
            self.kind,
            LayoutKind::Array { .. } | LayoutKind::Struct(_) | LayoutKind::Union(_)
        )
    }
}

/// The layout with the alignment filled in where it is not given: an
/// array takes its element's, a structure or union the largest of its
/// fields', or 1 where its size or the place of a field shows that it is packed. Fails
/// where a scalar has none or an alignment is not valid.
pub fn canonical(layout: &TypeLayout) -> Result<TypeLayout, AbiIssue> {
    fn resolve(layout: &TypeLayout, depth: u8, budget: &mut usize) -> Result<TypeLayout, AbiIssue> {
        spend(budget)?;
        if depth >= 64 {
            return Err(AbiIssue::UnknownLayout);
        }
        let mut resolved = layout.clone();
        resolved.kind = match &layout.kind {
            LayoutKind::Array { element, count } => {
                let resolved = resolve(element, depth + 1, budget)?;
                LayoutKind::Array {
                    element: Box::new(resolved),
                    count: *count,
                }
            }
            LayoutKind::Struct(fields) | LayoutKind::Union(fields) => {
                let fields: Result<Vec<_>, _> = fields
                    .iter()
                    .map(|field| {
                        let mut field = field.clone();
                        field.layout = resolve(&field.layout, depth + 1, budget)?;
                        Ok(field)
                    })
                    .collect();
                if matches!(layout.kind, LayoutKind::Struct(_)) {
                    let fields = fields?;
                    LayoutKind::Struct(fields)
                } else {
                    let fields = fields?;
                    LayoutKind::Union(fields)
                }
            }
            kind => kind.clone(),
        };
        if resolved.alignment.is_none() {
            let natural = members_alignment(&resolved.kind)?;
            let packed = !resolved.size.is_multiple_of(natural) || misplaced(&resolved.kind);
            resolved.alignment = Some(if packed { 1 } else { natural });
        }
        valid_alignment(&resolved)?;
        Ok(resolved)
    }
    resolve(layout, 0, &mut 65536)
}

/// The largest alignment of the members or the element.
fn members_alignment(kind: &LayoutKind) -> Result<u64, AbiIssue> {
    let alignment = match kind {
        LayoutKind::Array { element, .. } => element.alignment,
        LayoutKind::Struct(fields) | LayoutKind::Union(fields) => fields
            .iter()
            .map(|field| field.layout.alignment)
            .collect::<Option<Vec<_>>>()
            .and_then(|alignments| alignments.into_iter().max()),
        _ => None,
    };
    alignment.ok_or(AbiIssue::UnknownLayout)
}

/// Whether a member other than a bit-field lies at no multiple of its alignment.
fn misplaced(kind: &LayoutKind) -> bool {
    let (LayoutKind::Struct(fields) | LayoutKind::Union(fields)) = kind else {
        return false;
    };
    fields.iter().any(|field| {
        let bits = (field.layout.alignment).and_then(|alignment| alignment.checked_mul(8));
        field.bit_size.is_none() && bits.is_some_and(|bits| !field.bit_offset.is_multiple_of(bits))
    })
}

/// Every layout the given one may stand for: where an alignment is not
/// known, one layout for each power of two that divides the size.
pub fn alternatives(layout: &TypeLayout) -> Result<Vec<TypeLayout>, AbiIssue> {
    expanded(layout, false)
}

/// The layouts the given one stands for: where an alignment is not known, the one the
/// members give, if they and the size fit it, as debug information states another
/// alignment, and else every alternative.
pub fn candidates(layout: &TypeLayout) -> Result<Vec<TypeLayout>, AbiIssue> {
    expanded(layout, true)
}

fn expanded(layout: &TypeLayout, natural: bool) -> Result<Vec<TypeLayout>, AbiIssue> {
    fn expand(
        layout: &TypeLayout,
        natural: bool,
        depth: u8,
        budget: &mut usize,
    ) -> Result<Vec<TypeLayout>, AbiIssue> {
        spend(budget)?;
        if depth >= 64 || layout.size == 0 || layout.size.checked_mul(8).is_none() {
            return Err(AbiIssue::UnknownLayout);
        }
        let mut layouts = vec![layout.clone()];
        match &layout.kind {
            LayoutKind::Array { element, count } => {
                layouts = expand(element, natural, depth + 1, budget)?
                    .into_iter()
                    .map(|element| {
                        let mut alternative = layout.clone();
                        alternative.kind = LayoutKind::Array {
                            element: Box::new(element),
                            count: *count,
                        };
                        alternative
                    })
                    .collect();
            }
            LayoutKind::Struct(fields) | LayoutKind::Union(fields) => {
                for (index, field) in fields.iter().enumerate() {
                    let variants = expand(&field.layout, natural, depth + 1, budget)?;
                    let mut combined = Vec::new();
                    for previous in &layouts {
                        for variant in &variants {
                            spend(budget)?;
                            if combined.len() == 256 {
                                return Err(AbiIssue::UnknownLayout);
                            }
                            let mut alternative = previous.clone();
                            let (LayoutKind::Struct(fields) | LayoutKind::Union(fields)) =
                                &mut alternative.kind
                            else {
                                unreachable!()
                            };
                            fields[index].layout = variant.clone();
                            combined.push(alternative);
                        }
                    }
                    layouts = combined;
                }
            }
            _ if layout.alignment.is_none() => return Err(AbiIssue::UnknownLayout),
            _ => {}
        }
        let mut resolved = Vec::new();
        for layout in layouts {
            let alignments = match layout.alignment {
                Some(alignment) => vec![alignment],
                None => {
                    let members = members_alignment(&layout.kind)?;
                    if natural && fits_members(&layout, members) {
                        vec![members]
                    } else {
                        (0..=layout.size.trailing_zeros())
                            .map(|power| 1 << power)
                            .collect()
                    }
                }
            };
            for &alignment in &alignments {
                spend(budget)?;
                if resolved.len() == 256 {
                    return Err(AbiIssue::UnknownLayout);
                }
                let mut alternative = layout.clone();
                alternative.alignment = Some(alignment);
                valid_alignment(&alternative)?;
                resolved.push(alternative);
            }
        }
        Ok(resolved)
    }
    expand(layout, natural, 0, &mut 65536)
}

/// Whether the members of `layout` lie at multiples of their alignments and its size is
/// what they take, rounded up to `alignment`.
fn fits_members(layout: &TypeLayout, alignment: u64) -> bool {
    let (LayoutKind::Struct(fields) | LayoutKind::Union(fields)) = &layout.kind else {
        return true;
    };
    let bits = |bytes: u64| bytes.checked_mul(8);
    let ends = fields.iter().map(|field| {
        let width = field.bit_size.or_else(|| bits(field.layout.size))?;
        let aligned = field.bit_size.is_some()
            || field
                .bit_offset
                .is_multiple_of(bits(field.layout.alignment?)?);
        aligned.then_some(field.bit_offset.checked_add(width)?)
    });
    let ends = ends.collect::<Option<Vec<_>>>().unwrap_or_default();
    ends.into_iter().max().is_some_and(|end| {
        bits(alignment).and_then(|bits| end.checked_next_multiple_of(bits)) == bits(layout.size)
    })
}

fn spend(budget: &mut usize) -> Result<(), AbiIssue> {
    *budget = budget.checked_sub(1).ok_or(AbiIssue::UnknownLayout)?;
    Ok(())
}

fn valid_alignment(layout: &TypeLayout) -> Result<(), AbiIssue> {
    let alignment = layout.alignment.ok_or(AbiIssue::UnknownLayout)?;
    if layout.size == 0
        || layout.size.checked_mul(8).is_none()
        || !alignment.is_power_of_two()
        || !layout.size.is_multiple_of(alignment)
    {
        return Err(AbiIssue::UnknownLayout);
    }
    Ok(())
}

/// Checks that a value of the `generated` layout is passed as one of the
/// `original` layout is, whatever alignments the original leaves open:
/// the same size and place, with every bit the original defines defined.
pub fn compatible(abi: Abi, original: &TypeLayout, generated: &TypeLayout) -> Result<(), AbiIssue> {
    let places = |layout: &TypeLayout| {
        let signature = abi.place(std::slice::from_ref(layout), None, None)?;
        let result = abi.place(&[], None, Some(layout))?.result;
        Ok::<_, AbiIssue>((signature.arguments, result))
    };
    let (arguments, result) = places(&canonical(generated)?)?;
    let covered = |value: &ValueAbi, original: &ValueAbi| {
        value.aggregate == original.aggregate
            && value.size == original.size
            && value.passing == original.passing
            && original.defined_bits.iter().all(|&(offset, count)| {
                let index = value
                    .defined_bits
                    .partition_point(|&(start, bits)| start + bits <= offset);
                value
                    .defined_bits
                    .get(index)
                    .is_some_and(|&(start, bits)| start <= offset && start + bits >= offset + count)
            })
    };
    for original in candidates(original)? {
        let (original_arguments, original_result) = places(&original)?;
        let same = arguments
            .iter()
            .chain(&result)
            .zip(original_arguments.iter().chain(&original_result))
            .all(|(value, original)| covered(value, original));
        if !same {
            return Err(AbiIssue::IncompatibleDefinition);
        }
    }
    Ok(())
}

/// The convention of a platform's functions, where vlk places the values
/// of its declarations.
pub fn convention(
    isa: vlk_base::target::Isa,
    format: vlk_base::target::Format,
) -> Result<Convention, AbiIssue> {
    use vlk_base::target::{Format, Isa};
    match (isa, format) {
        (Isa::X86_64, Format::Elf | Format::Raw | Format::Pe | Format::Coff | Format::MachO)
        | (Isa::AArch64, Format::MachO)
        | (
            Isa::AArch64
            | Isa::Arm32
            | Isa::RiscV32
            | Isa::RiscV64
            | Isa::PowerPc
            | Isa::PowerPc64
            | Isa::Mips32
            | Isa::Mips64,
            Format::Elf | Format::Raw,
        ) => Ok(Convention::of(isa, format, false)),
        _ => Err(AbiIssue::UnsupportedProfile),
    }
}

/// Sorts ranges of `(offset, length)` and joins those that touch or
/// overlap.
pub fn merge_ranges(ranges: &mut Vec<(u64, u64)>) {
    ranges.sort_unstable();
    let mut merged: Vec<(u64, u64)> = Vec::new();
    for &(offset, bits) in ranges.iter() {
        if let Some((previous, count)) = merged.last_mut()
            && offset <= previous.saturating_add(*count)
        {
            *count = previous
                .saturating_add(*count)
                .max(offset.saturating_add(bits))
                - *previous;
        } else {
            merged.push((offset, bits));
        }
    }
    *ranges = merged;
}

#[cfg(test)]
mod tests;
