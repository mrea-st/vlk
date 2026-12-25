//! Where a call passes its arguments and where a function returns its
//! result: the one description of each calling convention, from the types'
//! layouts. The rules are those of the processor-specific ABI documents.

use vlk_arch::arch::RegisterIndex;
use vlk_base::target::{FloatAbi, Format};

use super::abi::{LayoutKind, TypeLayout, candidates, canonical, merge_ranges};
use super::{
    AbiIssue, AbiLocation, AbiPiece, Convention, Passing, Precision, RegisterClass, SignatureAbi,
    ValueAbi,
};

/// A calling convention as the code of one image follows it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Abi {
    pub convention: Convention,
    pub format: Format,
    pub floats: FloatAbi,
    pub big_endian: bool,
    /// Whether `fastcall` on i386 counts every argument against its registers:
    /// one too wide for them uses them up, and the address of a result takes
    /// the first. Compilers disagree on it.
    pub wide_uses_registers: bool,
    /// Whether `long double` is an IEEE quad under ELF v2, not a pair of doubles.
    pub quad_long_double: bool,
}

/// A scalar of a value, at its offset in bits.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Leaf {
    offset: u64,
    bits: u64,
    kind: LeafKind,
    /// A field of the outermost structure itself.
    outer: bool,
    /// Within a union, whose other members may share its bytes.
    shared: bool,
    /// Within an array of more than one element.
    repeated: bool,
    bit_field: bool,
    pointer: bool,
}

impl Leaf {
    /// Whether it is a vector that only a register wider than 16 bytes holds.
    fn wide(&self) -> bool {
        self.kind == LeafKind::Vector && self.bits > 128
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum LeafKind {
    Integer,
    Float(Precision),
    LongDouble,
    Vector,
}

/// What the rules ask of a value's type.
struct Shape {
    size: u64,
    alignment: u64,
    /// The alignment its members give it, an `aligned` attribute on the
    /// whole aside.
    natural: u64,
    /// The alignment of the most aligned scalar in it.
    scalars: u64,
    composite: bool,
    union: bool,
    leaves: Vec<Leaf>,
    defined: Vec<(u64, u64)>,
    unaligned: bool,
    /// It and each member at every depth have the size of a register or two, or of part
    /// of one.
    register_sized: bool,
    /// Integers alone, each but the bit-fields at its start, and no array.
    integer_like: bool,
}

const MOST_NODES: usize = 65536;
const MOST_DEPTH: u8 = 64;

impl Shape {
    fn of(layout: &TypeLayout) -> Result<Self, AbiIssue> {
        let alignment = layout.alignment.ok_or(AbiIssue::UnknownLayout)?;
        let composite = layout.is_composite();
        let mut shape = Self {
            size: layout.size,
            alignment,
            natural: match &layout.kind {
                LayoutKind::Array { element, .. } => element.alignment.unwrap_or(1),
                LayoutKind::Struct(fields) | LayoutKind::Union(fields) => fields
                    .iter()
                    .filter_map(|field| field.layout.alignment)
                    .max()
                    .unwrap_or(1),
                _ => alignment,
            },
            scalars: 1,
            composite,
            union: matches!(layout.kind, LayoutKind::Union(_)),
            leaves: Vec::new(),
            defined: Vec::new(),
            unaligned: false,
            register_sized: true,
            integer_like: true,
        };
        let place = Leaf {
            offset: 0,
            bits: 0,
            kind: LeafKind::Integer,
            outer: true,
            shared: false,
            repeated: false,
            bit_field: false,
            pointer: false,
        };
        shape.collect(layout, place, 0, &mut { MOST_NODES })?;
        merge_ranges(&mut shape.defined);
        Ok(shape)
    }

    fn collect(
        &mut self,
        layout: &TypeLayout,
        at: Leaf,
        depth: u8,
        budget: &mut usize,
    ) -> Result<(), AbiIssue> {
        *budget = budget.checked_sub(1).ok_or(AbiIssue::UnknownLayout)?;
        if !layout.trivial {
            return Err(AbiIssue::NonTrivial);
        }
        let alignment = layout.alignment.ok_or(AbiIssue::UnknownLayout)?;
        let bits = layout.size.checked_mul(8).ok_or(AbiIssue::UnknownLayout)?;
        if depth >= MOST_DEPTH
            || layout.size == 0
            || !alignment.is_power_of_two()
            || !layout.size.is_multiple_of(alignment)
            || at.offset.checked_add(bits).is_none()
        {
            return Err(AbiIssue::UnknownLayout);
        }
        self.unaligned |= !at.offset.is_multiple_of(alignment.saturating_mul(8));
        self.register_sized &= matches!(layout.size, 1 | 2 | 4 | 8);
        let kind = match &layout.kind {
            LayoutKind::Array { element, count } => {
                if *count == 0 || element.size.checked_mul(*count) != Some(layout.size) {
                    return Err(AbiIssue::UnknownLayout);
                }
                self.integer_like = false;
                for index in 0..*count {
                    let at = Leaf {
                        offset: at.offset + index * element.size * 8,
                        outer: false,
                        repeated: at.repeated || *count > 1,
                        ..at
                    };
                    self.collect(element, at, depth + 1, budget)?;
                }
                return Ok(());
            }
            LayoutKind::Struct(fields) | LayoutKind::Union(fields) => {
                if fields.is_empty() {
                    return Err(AbiIssue::UnsupportedType);
                }
                let union = matches!(layout.kind, LayoutKind::Union(_));
                let mut end = 0;
                for field in fields {
                    let width = match field.bit_size {
                        Some(width) => width,
                        None => field
                            .layout
                            .size
                            .checked_mul(8)
                            .ok_or(AbiIssue::UnknownLayout)?,
                    };
                    let field_end = field
                        .bit_offset
                        .checked_add(width)
                        .ok_or(AbiIssue::UnknownLayout)?;
                    if field_end > bits
                        || (!union && field.bit_offset < end)
                        || (union && field.bit_offset != 0)
                    {
                        return Err(AbiIssue::UnknownLayout);
                    }
                    end = field_end;
                    let at = Leaf {
                        offset: at.offset + field.bit_offset,
                        outer: depth == 0,
                        shared: at.shared || union,
                        ..at
                    };
                    let known = self.defined.len();
                    if field.bit_size.is_some() {
                        self.bit_field(&field.layout, width, at)?;
                    } else {
                        self.integer_like &= field.bit_offset == 0;
                        self.collect(&field.layout, at, depth + 1, budget)?;
                    }
                    if !field.defined {
                        self.defined.truncate(known);
                    }
                }
                return Ok(());
            }
            LayoutKind::Float(precision) if bits == u64::from(precision.bits()) => {
                LeafKind::Float(*precision)
            }
            LayoutKind::LongDouble if matches!(layout.size, 12 | 16) => LeafKind::LongDouble,
            LayoutKind::Vector if matches!(layout.size, 16 | 32 | 64) => LeafKind::Vector,
            LayoutKind::Pointer if matches!(layout.size, 4 | 8) => LeafKind::Integer,
            LayoutKind::Boolean if layout.size == 1 => LeafKind::Integer,
            LayoutKind::Integer if matches!(layout.size, 1 | 2 | 4 | 8 | 16) => LeafKind::Integer,
            _ => return Err(AbiIssue::UnsupportedType),
        };
        let defined = if layout.kind == LayoutKind::Boolean {
            1
        } else {
            bits
        };
        self.integer_like &= kind == LeafKind::Integer;
        self.defined.push((at.offset, defined));
        self.leaves.push(Leaf {
            bits,
            kind,
            pointer: layout.kind == LayoutKind::Pointer,
            ..at
        });
        self.scalars = self.scalars.max(alignment);
        Ok(())
    }

    fn bit_field(&mut self, layout: &TypeLayout, width: u64, at: Leaf) -> Result<(), AbiIssue> {
        if !layout.trivial {
            return Err(AbiIssue::NonTrivial);
        }
        if !matches!(layout.kind, LayoutKind::Integer | LayoutKind::Boolean)
            || !matches!(layout.size, 1 | 2 | 4 | 8 | 16)
            || width > layout.size * 8
            || layout.kind == LayoutKind::Boolean && width > 1
        {
            return Err(AbiIssue::UnsupportedType);
        }
        self.scalars = self.scalars.max(layout.alignment.unwrap_or(1));
        if width != 0 {
            self.defined.push((at.offset, width));
            self.leaves.push(Leaf {
                bits: width,
                kind: LeafKind::Integer,
                bit_field: true,
                ..at
            });
        }
        Ok(())
    }

    fn scalar(&self) -> Option<LeafKind> {
        (!self.composite).then(|| self.leaves[0].kind)
    }

    /// The kind and the number of the members of an aggregate made of up to
    /// `most` floats of one format and nothing else, or of one float.
    fn homogeneous(&self, most: usize) -> Option<(LeafKind, u64)> {
        let Leaf { kind, bits, .. } = *self.leaves.first()?;
        if kind == LeafKind::Integer {
            return None;
        }
        let mut offsets: Vec<u64> = self
            .leaves
            .iter()
            .map(|leaf| (leaf.kind == kind).then_some(leaf.offset))
            .collect::<Option<_>>()?;
        offsets.sort_unstable();
        offsets.dedup();
        let count = offsets.len() as u64;
        (offsets.len() <= most
            && count * bits == self.size * 8
            && (0..count)
                .zip(&offsets)
                .all(|(at, offset)| at * bits == *offset))
        .then_some((kind, count))
    }

    /// The precision of the only member of a structure that is a float.
    fn lone_float(&self) -> Option<Precision> {
        match self.leaves.as_slice() {
            [
                Leaf {
                    kind: LeafKind::Float(precision),
                    shared: false,
                    bits,
                    ..
                },
            ] if self.composite && *bits == self.size * 8 => Some(*precision),
            _ => None,
        }
    }

    /// Whether it is a vector of more than 16 bytes, or a structure or union of nothing else.
    fn is_wide_vector(&self) -> bool {
        let vector = |leaf: &Leaf| leaf.kind == LeafKind::Vector && leaf.offset == 0;
        self.leaves.iter().all(vector)
            && (self.leaves.iter()).any(|leaf| leaf.wide() && leaf.bits == self.size * 8)
    }

    fn holds_vector(&self) -> bool {
        self.leaves.iter().any(|leaf| leaf.kind == LeafKind::Vector)
    }

    /// [`Shape::homogeneous`] of up to four floats no wider than `floats` passes. A vector
    /// takes the registers of two doubles.
    fn homogeneous_floats(&self, floats: FloatAbi) -> Option<(Precision, u64)> {
        match self.homogeneous(4)? {
            (LeafKind::Float(precision), count) => floats
                .in_registers(u64::from(precision.bits() / 8))
                .then_some((precision, count)),
            (LeafKind::Vector, count) => floats
                .in_registers(8)
                .then_some((Precision::Double, 2 * count)),
            _ => None,
        }
    }
}

/// The registers and the stack bytes the arguments so far have taken.
#[derive(Debug, Clone, PartialEq, Eq)]
struct Cursor {
    integer: usize,
    float: usize,
    /// Registers that hold vectors and no scalar floats.
    vector: usize,
    /// Bytes from where the stack arguments begin.
    stack: u64,
    /// The ARM singles s0 to s15 that are free, one bit each.
    singles: u16,
    /// Whether every argument so far was a float, as o32 asks.
    leading: bool,
}

impl Default for Cursor {
    fn default() -> Self {
        Self {
            integer: 0,
            float: 0,
            vector: 0,
            stack: 0,
            singles: u16::MAX,
            leading: true,
        }
    }
}

/// How a call passes one argument, as far as the callee's declaration goes.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Role {
    /// Named by the declaration, not one of the `...`.
    named: bool,
    /// The callee takes `...` after its named arguments.
    variadic: bool,
}

fn register(
    index: RegisterIndex,
    low: u8,
    object_offset: u64,
    bytes: u64,
    class: RegisterClass,
) -> AbiPiece {
    AbiPiece {
        location: AbiLocation::Register(index),
        low,
        copy: None,
        object_offset,
        bytes,
        class: Some(class),
    }
}

fn direct(piece: AbiPiece) -> Passing {
    Passing::Direct(vec![piece])
}

impl Abi {
    /// The convention without what only some instruction sets have.
    #[must_use]
    pub fn new(convention: Convention, format: Format) -> Self {
        Self {
            convention,
            format,
            floats: FloatAbi::Double,
            big_endian: false,
            wide_uses_registers: false,
            quad_long_double: false,
        }
    }

    /// The layout of a `long double` of more than eight bytes.
    #[must_use]
    pub fn long_double(self) -> LayoutKind {
        if self.convention == Convention::Elfv2 && self.quad_long_double {
            LayoutKind::Vector
        } else {
            LayoutKind::LongDouble
        }
    }

    /// Where each argument and the result go. `named` is the number of
    /// arguments before the `...` of a variadic callee.
    ///
    /// The first bytes of a value are those at its lowest address, whatever
    /// the byte order: of a 64-bit integer in two registers the first holds
    /// the low word on a little-endian target and the high word on another.
    pub fn place(
        self,
        arguments: &[TypeLayout],
        named: Option<usize>,
        result: Option<&TypeLayout>,
    ) -> Result<SignatureAbi, AbiIssue> {
        let mut cursor = Cursor::default();
        let result = match result {
            Some(layout) => {
                let start = cursor.clone();
                Some(self.settled(layout, &mut cursor, |shape, cursor| {
                    *cursor = start.clone();
                    self.result(shape, named.is_some(), cursor)
                })?)
            }
            None => None,
        };
        let arguments = arguments
            .iter()
            .enumerate()
            .map(|(index, layout)| {
                let role = Role {
                    named: named.is_none_or(|named| index < named),
                    variadic: named.is_some(),
                };
                self.settled(layout, &mut cursor, |shape, cursor| {
                    self.argument(shape, role, cursor)
                })
            })
            .collect::<Result<Vec<_>, _>>()?;
        Ok(SignatureAbi {
            convention: self.convention,
            arguments,
            result,
        })
    }

    /// The place `find` gives a value of every layout that `layout`
    /// stands for, with the alignment its members give it; an error where the
    /// places differ.
    fn settled(
        self,
        layout: &TypeLayout,
        cursor: &mut Cursor,
        find: impl Fn(&Shape, &mut Cursor) -> Result<Passing, AbiIssue>,
    ) -> Result<ValueAbi, AbiIssue> {
        let place = |layout: &TypeLayout, mut cursor: Cursor| {
            let shape = Shape::of(layout)?;
            let passing = find(&shape, &mut cursor)?;
            let value = ValueAbi {
                aggregate: shape.composite,
                size: shape.size,
                alignment: shape.alignment,
                defined_bits: shape.defined,
                passing,
            };
            value.validate()?;
            Ok::<_, AbiIssue>((value, cursor))
        };
        if layout.alignment.is_some() && !layout.is_composite() {
            let (value, after) = place(layout, cursor.clone())?;
            *cursor = after;
            return Ok(value);
        }
        let (value, after) = place(&canonical(layout)?, cursor.clone())?;
        for layout in candidates(layout)? {
            let (other, end) = place(&layout, cursor.clone())?;
            if value.passing != other.passing
                || value.defined_bits != other.defined_bits
                || after != end
            {
                return Err(AbiIssue::UnknownLayout);
            }
        }
        *cursor = after;
        Ok(value)
    }

    /// The bytes an i386 callee takes off the stack as it returns, past the
    /// return address.
    #[must_use]
    pub fn removed(self, signature: &SignatureAbi) -> u64 {
        let in_memory = matches!(
            signature.result.as_ref().map(|result| &result.passing),
            Some(Passing::Indirect { .. })
        );
        match self.convention {
            Convention::Stdcall | Convention::Fastcall | Convention::Thiscall => {
                signature.stack_bytes()
            }
            // The System V supplement has the callee remove the address of
            // the result; Windows does not.
            Convention::Cdecl if in_memory && !self.windows() => 4,
            _ => 0,
        }
    }

    fn windows(self) -> bool {
        matches!(self.format, Format::Pe | Format::Coff)
            || self.convention == Convention::WindowsArm64
    }

    fn apple(self) -> bool {
        self.convention == Convention::AppleArm64
    }

    fn apcs(self) -> bool {
        self.convention.apcs(self.floats)
    }

    /// Whether it is Apple's ABI for 32-bit ARM code of the watch.
    fn watch(self) -> bool {
        self.convention == Convention::AppleArm32 && !self.apcs()
    }

    /// The bytes of a general register and of a stack slot.
    fn word(self) -> u64 {
        self.convention.stack_slot_bytes() as u64
    }

    fn float_fits(self, precision: Precision) -> bool {
        self.floats.in_registers(u64::from(precision.bits() / 8))
    }

    /// Whether a value, or its last part, narrower than a register or a slot
    /// begins where the register or the slot does on a big-endian target. A
    /// scalar ends where that ends, and so does a structure of less than a
    /// doubleword under ELF v2.
    fn begins_at_start(self, shape: &Shape) -> bool {
        shape.composite && !(self.convention == Convention::Elfv2 && shape.size < 8)
    }

    /// Takes `size` bytes of the stack at `alignment`, in whole slots.
    /// A scalar narrower than its slot lies in the slot's low part.
    fn on_stack(
        self,
        cursor: &mut Cursor,
        shape: &Shape,
        from: u64,
        alignment: u64,
    ) -> Result<AbiPiece, AbiIssue> {
        let word = self.word();
        let begin = self
            .convention
            .stack_arguments()
            .ok_or(AbiIssue::UnsupportedType)?;
        let overflow = AbiIssue::UnknownLayout;
        let start = cursor
            .stack
            .checked_next_multiple_of(alignment.max(1))
            .ok_or(overflow)?;
        let bytes = shape.size - from;
        cursor.stack = start
            .checked_add(bytes.checked_next_multiple_of(word).ok_or(overflow)?)
            .ok_or(overflow)?;
        // The n64 ABI right-justifies integers alone.
        let at_start = self.begins_at_start(shape)
            || self.convention == Convention::N64
                && matches!(shape.scalar(), Some(LeafKind::Float(_)));
        let shift = if self.big_endian && !at_start && bytes < word {
            word - bytes
        } else {
            0
        };
        Ok(AbiPiece {
            location: AbiLocation::Stack(
                i64::try_from(start + shift)
                    .ok()
                    .and_then(|offset| offset.checked_add(begin))
                    .ok_or(overflow)?,
            ),
            low: 0,
            copy: None,
            object_offset: from,
            bytes,
            class: None,
        })
    }

    /// The bytes of `shape` from `from` that one general register holds.
    fn in_general(self, index: RegisterIndex, shape: &Shape, from: u64) -> AbiPiece {
        let bytes = (shape.size - from).min(self.word());
        let low = if self.big_endian && self.begins_at_start(shape) {
            self.word() - bytes
        } else {
            0
        };
        register(index, low as u8, from, bytes, RegisterClass::Integer)
    }

    /// Consecutive general registers for the whole value, from the next one.
    fn all_general(
        self,
        shape: &Shape,
        registers: &[RegisterIndex],
        first: usize,
    ) -> Option<Vec<AbiPiece>> {
        let words = usize::try_from(shape.size.div_ceil(self.word())).ok()?;
        let taken = registers.get(first..first.checked_add(words)?)?;
        Some(
            taken
                .iter()
                .zip(0..)
                .map(|(index, word): (&RegisterIndex, u64)| {
                    self.in_general(*index, shape, word * self.word())
                })
                .collect(),
        )
    }

    /// The next general register, or stack slot, for the address of a value.
    fn pointer(self, cursor: &mut Cursor) -> Result<AbiLocation, AbiIssue> {
        let registers = self.convention.arguments();
        if let Some(index) = registers.get(cursor.integer) {
            cursor.integer += 1;
            return Ok(AbiLocation::Register(*index));
        }
        let address = Shape {
            size: self.word(),
            alignment: self.word(),
            natural: self.word(),
            scalars: self.word(),
            composite: false,
            union: false,
            leaves: Vec::new(),
            defined: Vec::new(),
            unaligned: false,
            register_sized: true,
            integer_like: true,
        };
        Ok(self.on_stack(cursor, &address, 0, self.word())?.location)
    }

    fn by_reference(self, cursor: &mut Cursor) -> Result<Passing, AbiIssue> {
        Ok(Passing::Indirect {
            pointer: self.pointer(cursor)?,
            returned_pointer: None,
        })
    }

    /// Whether `shape` holds a vector that nothing here places. 32-bit `PowerPC` has registers
    /// for one only in code built for them, and otherwise compilers disagree. WebAssembly
    /// has a type of its own for one, and Go has none. Only x86-64 has registers wider than
    /// 16 bytes.
    fn unplaced_vector(self, shape: &Shape) -> bool {
        let x86_64 = matches!(self.convention, Convention::SysV | Convention::Win64);
        if !x86_64 && shape.leaves.iter().any(Leaf::wide) {
            return true;
        }
        match self.convention {
            Convention::PowerPc => shape.scalar() == Some(LeafKind::Vector),
            Convention::Wasm
            | Convention::GoAmd64
            | Convention::GoArm64
            | Convention::GoAbi0
            | Convention::GoAbi0Arm64 => shape.holds_vector(),
            _ => false,
        }
    }

    fn argument(self, shape: &Shape, role: Role, cursor: &mut Cursor) -> Result<Passing, AbiIssue> {
        if self.unplaced_vector(shape) {
            return Err(AbiIssue::UnsupportedType);
        }
        match self.convention {
            Convention::SysV => self.system_v(shape, cursor),
            Convention::Win64 => self.win64(shape, role, cursor),
            Convention::Aapcs64 | Convention::AppleArm64 | Convention::WindowsArm64 => {
                self.aapcs64(shape, role, cursor)
            }
            Convention::Aapcs32 | Convention::AppleArm32 => self.aapcs32(shape, role, cursor),
            Convention::Lp64 | Convention::Ilp32 => self.riscv(shape, role, cursor),
            Convention::O32 => self.o32(shape, role, cursor),
            Convention::N64 => self.n64(shape, role, cursor),
            Convention::PowerPc => self.powerpc(shape, cursor),
            Convention::Elfv2 => self.elfv2(shape, role, cursor),
            Convention::Cdecl
            | Convention::Stdcall
            | Convention::Fastcall
            | Convention::Thiscall
            | Convention::Regparm => self.i386(shape, role, cursor),
            Convention::GoAmd64
            | Convention::GoArm64
            | Convention::GoAbi0
            | Convention::GoAbi0Arm64 => self.go(shape, cursor),
            Convention::Wasm => self.wasm(shape, role, cursor),
            Convention::SyscallX86
            | Convention::SyscallI386
            | Convention::SyscallArm
            | Convention::SyscallMips
            | Convention::SyscallMips64
            | Convention::SyscallRiscv
            | Convention::SyscallPowerPc
            | Convention::SyscallPowerPc64 => self.syscall(shape, cursor),
            Convention::GoWriteBarrier | Convention::GoWriteBarrierArm64 => {
                Err(AbiIssue::UnsupportedProfile)
            }
        }
    }

    /// The place of the result, and in `cursor` what the address of a result
    /// in memory takes of the arguments' places.
    fn result(
        self,
        shape: &Shape,
        variadic: bool,
        cursor: &mut Cursor,
    ) -> Result<Passing, AbiIssue> {
        if self.unplaced_vector(shape) {
            return Err(AbiIssue::UnsupportedType);
        }
        let integers = self.convention.integer_results();
        let general = |most: usize| {
            self.all_general(shape, integers, 0)
                .filter(|pieces| pieces.len() <= most)
                .map(Passing::Direct)
        };
        let scalar = shape.scalar();
        let found = match self.convention {
            Convention::SysV => self.system_v_result(shape)?,
            Convention::Win64 => match scalar {
                Some(LeafKind::Float(_)) => Some(direct(self.float_piece(18, 0, 0, shape.size))),
                Some(LeafKind::Integer) if shape.size == 16 => {
                    Some(Passing::Direct(self.vector(18, 0)))
                }
                Some(LeafKind::Vector) => Some(Passing::Direct(self.wide_vector(18, shape))),
                _ if matches!(shape.size, 1 | 2 | 4 | 8) => general(1),
                _ => None,
            },
            Convention::Aapcs64 | Convention::AppleArm64 | Convention::WindowsArm64 => {
                match shape.homogeneous(4) {
                    Some((kind, count)) => Some(Passing::Direct(self.members(
                        kind,
                        count,
                        &self.convention.float_arguments()[..4],
                    ))),
                    None => general(2),
                }
            }
            Convention::Aapcs32 | Convention::AppleArm32 => {
                // A variadic function follows the base standard.
                let homogeneous = shape.homogeneous_floats(self.floats).filter(|_| !variadic);
                if let Some((precision, count)) = homogeneous {
                    let first = Cursor::default().singles(count, precision, 1);
                    first.map(|first| Passing::Direct(self.vfp(first, count, precision)))
                } else if scalar == Some(LeafKind::Vector) || shape.composite && self.watch() {
                    // r0 to r3, which pass the first argument too.
                    self.all_general(shape, self.convention.arguments(), 0)
                        .map(Passing::Direct)
                } else if shape.composite && (shape.size > 4 || self.apcs() && !shape.integer_like)
                {
                    None
                } else {
                    general(2)
                }
            }
            Convention::Lp64 | Convention::Ilp32 => {
                let role = Role {
                    named: true,
                    variadic: false,
                };
                // As the first argument, which has the same registers.
                Some(self.riscv(shape, role, &mut Cursor::default())?)
                    .filter(|passing| matches!(passing, Passing::Direct(_)))
            }
            Convention::O32 => match scalar {
                Some(LeafKind::Float(precision)) if self.float_fits(precision) => {
                    Some(direct(self.float_piece(34, 0, 0, shape.size)))
                }
                Some(_) => general(2),
                None => None,
            },
            Convention::N64 => self.n64_result(shape).or_else(|| general(2)),
            Convention::PowerPc => match scalar {
                Some(LeafKind::Float(precision)) if self.float_fits(precision) => {
                    Some(direct(self.float_piece(37, 0, 0, shape.size)))
                }
                Some(LeafKind::LongDouble) => Some(Passing::Direct(self.pair_of_doubles(37))),
                Some(_) => general(2),
                None => None,
            },
            Convention::Elfv2 => match (shape.homogeneous(8), self.in_doublewords(shape)) {
                (Some((LeafKind::Vector, count)), _) => Some(Passing::Direct(self.members(
                    LeafKind::Vector,
                    count,
                    self.convention.vector_arguments(),
                ))),
                (_, Some((precision, count))) => Some(Passing::Direct(self.members(
                    LeafKind::Float(precision),
                    count,
                    &self.convention.float_arguments()[..8],
                ))),
                _ => general(2),
            },
            Convention::Cdecl
            | Convention::Stdcall
            | Convention::Fastcall
            | Convention::Thiscall
            | Convention::Regparm => self.i386_result(shape),
            Convention::Wasm => match self.wasm_scalar(shape) {
                Some(leaf) if leaf.bits <= 64 => {
                    Some(direct(register(0, 0, 0, leaf.bits / 8, class_of(leaf))))
                }
                _ => None,
            },
            _ => return Err(AbiIssue::UnsupportedProfile),
        };
        if let Some(passing) = found {
            return Ok(passing);
        }
        let pointer = match self.convention.indirect_result() {
            Some(index) => AbiLocation::Register(index),
            None if self.convention == Convention::Thiscall
                || self.convention == Convention::Fastcall && !self.wide_uses_registers =>
            {
                // The registers are for the arguments.
                cursor.integer = self.convention.arguments().len();
                let pointer = self.pointer(cursor)?;
                cursor.integer = 0;
                pointer
            }
            None => {
                // The address is an argument, and no float.
                cursor.leading = false;
                self.pointer(cursor)?
            }
        };
        Ok(Passing::Indirect {
            pointer,
            returned_pointer: match self.convention {
                Convention::SysV
                | Convention::Win64
                | Convention::O32
                | Convention::N64
                | Convention::Cdecl
                | Convention::Stdcall
                | Convention::Fastcall
                | Convention::Thiscall
                | Convention::Regparm => Some(0),
                _ => None,
            },
        })
    }

    fn float_piece(
        self,
        index: RegisterIndex,
        low: u8,
        object_offset: u64,
        bytes: u64,
    ) -> AbiPiece {
        register(index, low, object_offset, bytes, RegisterClass::Simd)
    }

    /// A 16-byte value in the two halves of a vector register.
    fn vector(self, slot: RegisterIndex, object_offset: u64) -> Vec<AbiPiece> {
        // The first bytes are the high half on a big-endian target. PowerPC numbers the
        // doublewords from the high one.
        let (first, second) = if self.big_endian != (self.convention == Convention::Elfv2) {
            (slot + 1, slot)
        } else {
            (slot, slot + 1)
        };
        vec![
            self.float_piece(first, 0, object_offset, 8),
            self.float_piece(second, 0, object_offset + 8, 8),
        ]
    }

    /// The whole of `shape`, a vector, in the lowest bytes of an x86-64 vector register.
    fn wide_vector(self, slot: RegisterIndex, shape: &Shape) -> Vec<AbiPiece> {
        vlk_arch::arch::vector_slots(vlk_base::target::Isa::X86_64, slot, shape.size)
            .into_iter()
            .zip((0..).step_by(8))
            .map(|(slot, offset)| self.float_piece(slot, 0, offset, 8))
            .collect()
    }

    /// `PowerPC`'s `long double`, the sum of two doubles, the larger first.
    fn pair_of_doubles(self, first: RegisterIndex) -> Vec<AbiPiece> {
        vec![
            self.float_piece(first, 0, 0, 8),
            self.float_piece(first + 1, 0, 8, 8),
        ]
    }

    /// One register for each of the `count` floats of an aggregate.
    fn members(self, kind: LeafKind, count: u64, registers: &[RegisterIndex]) -> Vec<AbiPiece> {
        (0..count)
            .zip(registers)
            .flat_map(|(member, index)| match kind {
                LeafKind::Float(precision) => {
                    let bytes = u64::from(precision.bits() / 8);
                    vec![self.float_piece(*index, 0, member * bytes, bytes)]
                }
                _ => self.vector(*index, member * 16),
            })
            .collect()
    }

    /// The floats ELF v2 passes a homogeneous aggregate as, of which a
    /// `long double` has two.
    fn in_doublewords(self, shape: &Shape) -> Option<(Precision, u64)> {
        match shape.homogeneous(8)? {
            (LeafKind::Float(precision), count) if self.float_fits(precision) => {
                Some((precision, count))
            }
            (LeafKind::LongDouble, count @ ..=4) => Some((Precision::Double, 2 * count)),
            _ => None,
        }
    }

    fn system_v(self, shape: &Shape, cursor: &mut Cursor) -> Result<Passing, AbiIssue> {
        let integers = self.convention.arguments();
        let floats = self.convention.float_arguments();
        if shape.is_wide_vector()
            && let Some(slot) = floats.get(cursor.float)
        {
            cursor.float += 1;
            return Ok(Passing::Direct(self.wide_vector(*slot, shape)));
        }
        if let Some(classes) = eightbytes(shape) {
            let count = |class| classes.iter().filter(|each| **each == Some(class)).count();
            let (general, vector) = (count(Eightbyte::Integer), count(Eightbyte::Sse));
            if count(Eightbyte::X87) == 0
                && cursor.integer + general <= integers.len()
                && cursor.float + vector <= floats.len()
            {
                let pieces = classed(shape, &classes, |class| {
                    if class == RegisterClass::Integer {
                        cursor.integer += 1;
                        integers[cursor.integer - 1]
                    } else {
                        cursor.float += 1;
                        floats[cursor.float - 1]
                    }
                });
                return Ok(Passing::Direct(pieces));
            }
        }
        self.on_stack(cursor, shape, 0, shape.alignment.max(8))
            .map(direct)
    }

    fn system_v_result(self, shape: &Shape) -> Result<Option<Passing>, AbiIssue> {
        if shape.is_wide_vector() {
            return Ok(Some(Passing::Direct(self.wide_vector(18, shape))));
        }
        let Some(classes) = eightbytes(shape) else {
            return Ok(None);
        };
        if classes[0] == Some(Eightbyte::X87) {
            return Ok(Some(Passing::Direct(x87(RegisterClass::X87))));
        }
        let (mut integers, mut floats) = ([0, 2].into_iter(), [18, 20].into_iter());
        let pieces = classed(shape, &classes, |class| {
            if class == RegisterClass::Integer {
                integers.next()
            } else {
                floats.next()
            }
            .expect("two eightbytes")
        });
        Ok(Some(Passing::Direct(pieces)))
    }

    fn win64(self, shape: &Shape, role: Role, cursor: &mut Cursor) -> Result<Passing, AbiIssue> {
        let position = cursor.integer;
        if !matches!(shape.size, 1 | 2 | 4 | 8) {
            return self.by_reference(cursor);
        }
        let Some(general) = self.convention.arguments().get(position) else {
            return self.on_stack(cursor, shape, 0, 8).map(direct);
        };
        cursor.integer += 1;
        let float = matches!(shape.scalar(), Some(LeafKind::Float(_)));
        let mut piece = self.in_general(*general, shape, 0);
        if float {
            piece = self.float_piece(
                self.convention.float_arguments()[position],
                0,
                0,
                shape.size,
            );
            piece.copy = (!role.named).then_some((AbiLocation::Register(*general), 0));
        }
        Ok(direct(piece))
    }

    fn aapcs64(self, shape: &Shape, role: Role, cursor: &mut Cursor) -> Result<Passing, AbiIssue> {
        let integers = self.convention.arguments();
        let floats = self.convention.float_arguments();
        // Windows passes every argument of a variadic call as an integer.
        let vectors = !(self.windows() && role.variadic);
        let homogeneous = shape.homogeneous(4).filter(|_| vectors);
        if homogeneous.is_none() && shape.composite && shape.size > 16 {
            if self.apple() && !role.named {
                cursor.integer = integers.len();
            }
            return self.by_reference(cursor);
        }
        // The standard asks for the alignment the members give; Windows and
        // Apple for the type's own.
        let alignment = if shape.composite && !self.windows() && !self.apple() {
            shape.natural
        } else {
            shape.alignment
        }
        .clamp(8, 16);
        if self.apple() && !role.named {
            return self.on_stack(cursor, shape, 0, alignment).map(direct);
        }
        if let Some((kind, count)) = homogeneous {
            let taken = usize::try_from(count).map_err(|_| AbiIssue::UnknownLayout)?;
            if let Some(registers) = floats.get(cursor.float..cursor.float + taken) {
                cursor.float += taken;
                return Ok(Passing::Direct(self.members(kind, count, registers)));
            }
            cursor.float = floats.len();
        } else {
            // Apple's ABI lets a value aligned to 16 bytes start in any register.
            let first = if alignment == 16 && !self.apple() {
                cursor.integer.next_multiple_of(2)
            } else {
                cursor.integer
            };
            if let Some(pieces) = self.all_general(shape, integers, first) {
                cursor.integer = first + pieces.len();
                return Ok(Passing::Direct(pieces));
            }
            if self.windows()
                && role.variadic
                && let Some(last) = integers.get(first)
            {
                // The stack goes on where the registers end.
                let mut piece = self.in_general(*last, shape, 0);
                piece.bytes = 8;
                cursor.integer = integers.len();
                let rest = self.on_stack(cursor, shape, 8, 8)?;
                return Ok(Passing::Direct(vec![piece, rest]));
            }
            cursor.integer = integers.len();
        }
        // Apple packs the named arguments on the stack.
        if self.apple() && (!shape.composite || homogeneous.is_some()) {
            return self.packed(cursor, shape).map(direct);
        }
        self.on_stack(cursor, shape, 0, alignment).map(direct)
    }

    /// The next bytes of the stack at the value's own alignment.
    fn packed(self, cursor: &mut Cursor, shape: &Shape) -> Result<AbiPiece, AbiIssue> {
        let start = cursor
            .stack
            .checked_next_multiple_of(shape.alignment)
            .ok_or(AbiIssue::UnknownLayout)?;
        cursor.stack = start;
        let piece = self.on_stack(cursor, shape, 0, shape.alignment)?;
        cursor.stack = start
            .checked_add(shape.size)
            .ok_or(AbiIssue::UnknownLayout)?;
        Ok(piece)
    }

    fn vfp(self, first: RegisterIndex, count: u64, precision: Precision) -> Vec<AbiPiece> {
        let singles = u16::from(precision.bits() / 32);
        let bytes = u64::from(precision.bits() / 8);
        (0..count)
            .zip((first..).step_by(singles as usize))
            .map(|(member, single)| {
                self.float_piece(
                    64 + single / 2,
                    if single % 2 == 1 { 4 } else { 0 },
                    member * bytes,
                    bytes,
                )
            })
            .collect()
    }

    fn aapcs32(self, shape: &Shape, role: Role, cursor: &mut Cursor) -> Result<Passing, AbiIssue> {
        let integers = self.convention.arguments();
        let asked = if shape.composite && !self.watch() {
            shape.natural
        } else {
            shape.alignment
        };
        let aligned = asked >= 8 && !self.apcs();
        let alignment = if aligned { 8 } else { 4 };
        let homogeneous = shape.homogeneous_floats(self.floats);
        if self.watch() && homogeneous.is_none() && shape.composite && shape.size > 16 {
            return self.by_reference(cursor);
        }
        // A variadic function follows the base standard.
        let homogeneous = homogeneous.filter(|_| !role.variadic);
        if let Some((precision, count)) = homogeneous {
            // A vector takes an even double register and the next.
            let every = if shape.holds_vector() { 2 } else { 1 };
            if let Some(first) = cursor.singles(count, precision, every) {
                return Ok(Passing::Direct(self.vfp(first, count, precision)));
            }
            return self.on_stack(cursor, shape, 0, alignment).map(direct);
        }
        let mut first = cursor.integer;
        if aligned {
            first = first.next_multiple_of(2);
        }
        if let Some(pieces) = self.all_general(shape, integers, first) {
            cursor.integer = first + pieces.len();
            return Ok(Passing::Direct(pieces));
        }
        cursor.integer = integers.len();
        if first < integers.len() && cursor.stack == 0 {
            return self.split(cursor, shape, &integers[first..], 4);
        }
        self.on_stack(cursor, shape, 0, alignment).map(direct)
    }

    /// The first words in `registers` and the rest on the stack.
    fn split(
        self,
        cursor: &mut Cursor,
        shape: &Shape,
        registers: &[RegisterIndex],
        alignment: u64,
    ) -> Result<Passing, AbiIssue> {
        let word = self.word();
        let mut pieces: Vec<_> = registers
            .iter()
            .zip(0..)
            .map(|(index, at): (&RegisterIndex, u64)| self.in_general(*index, shape, at * word))
            .collect();
        let taken = registers.len() as u64 * word;
        pieces.push(self.on_stack(cursor, shape, taken, alignment)?);
        Ok(Passing::Direct(pieces))
    }

    fn riscv(self, shape: &Shape, role: Role, cursor: &mut Cursor) -> Result<Passing, AbiIssue> {
        let (integers, floats) = (
            self.convention.arguments(),
            self.convention.float_arguments(),
        );
        let word = self.word();
        if role.named
            && let Some(pieces) = self.flattened(shape, cursor, integers, floats)
        {
            return Ok(Passing::Direct(pieces));
        }
        if shape.size > 2 * word {
            return self.by_reference(cursor);
        }
        let aligned = shape.size > word && shape.alignment >= 2 * word;
        if aligned && !role.named {
            cursor.integer = cursor.integer.next_multiple_of(2);
        }
        if let Some(pieces) = self.all_general(shape, integers, cursor.integer) {
            cursor.integer += pieces.len();
            return Ok(Passing::Direct(pieces));
        }
        if let Some(last) = integers
            .get(cursor.integer..)
            .filter(|left| !left.is_empty())
        {
            cursor.integer = integers.len();
            return self.split(cursor, shape, last, word);
        }
        self.on_stack(cursor, shape, 0, if aligned { 2 * word } else { word })
            .map(direct)
    }

    /// A float, or a structure of one or two floats, or of one and an integer,
    /// in a register for each.
    fn flattened(
        self,
        shape: &Shape,
        cursor: &mut Cursor,
        integers: &[RegisterIndex],
        floats: &[RegisterIndex],
    ) -> Option<Vec<AbiPiece>> {
        if !matches!(shape.leaves.len(), 1 | 2) || shape.leaves.iter().any(|leaf| leaf.shared) {
            return None;
        }
        let (mut general, mut vector) = (cursor.integer, cursor.float);
        let mut pieces = Vec::with_capacity(2);
        for leaf in &shape.leaves {
            let bytes = leaf.bits.div_ceil(8);
            let index = match leaf.kind {
                LeafKind::Float(precision) if self.float_fits(precision) => {
                    vector += 1;
                    floats.get(vector - 1)
                }
                LeafKind::Integer
                    if !leaf.pointer && bytes <= self.word() && leaf.offset % 8 == 0 =>
                {
                    general += 1;
                    integers.get(general - 1)
                }
                _ => None,
            }?;
            pieces.push(register(*index, 0, leaf.offset / 8, bytes, class_of(leaf)));
        }
        if vector == cursor.float {
            return None;
        }
        (cursor.integer, cursor.float) = (general, vector);
        Some(pieces)
    }

    /// The words of a value whose places are numbered through the registers
    /// and the stack after them, from place `first`.
    fn at_places(
        self,
        shape: &Shape,
        cursor: &mut Cursor,
        first: usize,
        mut float: impl FnMut(u64, usize) -> Option<AbiPiece>,
    ) -> Result<Passing, AbiIssue> {
        let word = self.word();
        let registers = self.convention.arguments();
        let words =
            usize::try_from(shape.size.div_ceil(word)).map_err(|_| AbiIssue::UnknownLayout)?;
        cursor.integer = first.checked_add(words).ok_or(AbiIssue::UnknownLayout)?;
        let mut pieces = Vec::new();
        for (place, at) in (first..cursor.integer).zip(0..) {
            let from = at * word;
            if let Some(piece) = float(from, place) {
                pieces.push(piece);
            } else if let Some(index) = registers.get(place) {
                pieces.push(self.in_general(*index, shape, from));
            } else {
                cursor.stack = ((place - registers.len()) as u64)
                    .checked_mul(word)
                    .ok_or(AbiIssue::UnknownLayout)?;
                pieces.push(self.on_stack(cursor, shape, from, 1)?);
                break;
            }
        }
        cursor.stack = (cursor.integer.saturating_sub(registers.len()) as u64)
            .checked_mul(word)
            .ok_or(AbiIssue::UnknownLayout)?;
        Ok(Passing::Direct(pieces))
    }

    fn o32(self, shape: &Shape, role: Role, cursor: &mut Cursor) -> Result<Passing, AbiIssue> {
        let first = if shape.alignment >= 8 {
            cursor.integer.next_multiple_of(2)
        } else {
            cursor.integer
        };
        let precision = match shape.scalar() {
            Some(LeafKind::Float(precision)) => Some(precision),
            _ => None,
        };
        cursor.leading &= precision.is_some() && !role.variadic;
        let register = precision
            .filter(|precision| cursor.leading && self.float_fits(*precision))
            .and_then(|_| self.convention.float_arguments().get(cursor.float));
        if let Some(index) = register {
            cursor.float += 1;
            let words = usize::try_from(shape.size / 4).map_err(|_| AbiIssue::UnknownLayout)?;
            cursor.integer = first + words;
            return Ok(direct(self.float_piece(*index, 0, 0, shape.size)));
        }
        self.at_places(shape, cursor, first, |_, _| None)
    }

    fn n64(self, shape: &Shape, role: Role, cursor: &mut Cursor) -> Result<Passing, AbiIssue> {
        let floats = self.convention.float_arguments();
        let first = if shape.alignment >= 16 {
            cursor.integer.next_multiple_of(2)
        } else {
            cursor.integer
        };
        let scalar = shape.scalar();
        self.at_places(shape, cursor, first, |from, place| {
            let index = *floats.get(place).filter(|_| role.named)?;
            let bytes = match scalar {
                Some(LeafKind::Float(precision)) if self.float_fits(precision) => shape.size,
                Some(LeafKind::LongDouble) => 8,
                None if self.float_fits(Precision::Double)
                    && shape.leaves.iter().any(|leaf| {
                        leaf.outer
                            && !leaf.shared
                            && leaf.offset == from * 8
                            && leaf.kind == LeafKind::Float(Precision::Double)
                    }) =>
                {
                    8
                }
                _ => return None,
            };
            Some(self.float_piece(index, 0, from, bytes))
        })
    }

    /// A float, or a structure of one or two floats and nothing else, in f0
    /// and f2.
    fn n64_result(self, shape: &Shape) -> Option<Passing> {
        if shape.scalar() == Some(LeafKind::LongDouble) {
            return Some(Passing::Direct(vec![
                self.float_piece(34, 0, 0, 8),
                self.float_piece(36, 0, 8, 8),
            ]));
        }
        let floats = matches!(shape.leaves.len(), 1 | 2)
            && !shape.union
            && shape.leaves.iter().all(|leaf| {
                (leaf.outer || !shape.composite)
                    && matches!(leaf.kind, LeafKind::Float(precision) if self.float_fits(precision))
            });
        floats.then(|| {
            Passing::Direct(
                shape
                    .leaves
                    .iter()
                    .zip([34, 36])
                    .map(|(leaf, index)| self.float_piece(index, 0, leaf.offset / 8, leaf.bits / 8))
                    .collect(),
            )
        })
    }

    fn powerpc(self, shape: &Shape, cursor: &mut Cursor) -> Result<Passing, AbiIssue> {
        let integers = self.convention.arguments();
        let floats = self.convention.float_arguments();
        let alignment = if shape.size >= 8 { 8 } else { 4 };
        match shape.scalar() {
            None => self.by_reference(cursor),
            Some(LeafKind::Float(precision)) if self.float_fits(precision) => {
                if let Some(index) = floats.get(cursor.float) {
                    cursor.float += 1;
                    return Ok(direct(self.float_piece(*index, 0, 0, shape.size)));
                }
                self.on_stack(cursor, shape, 0, alignment).map(direct)
            }
            Some(LeafKind::LongDouble) => {
                if cursor.float + 2 <= floats.len() {
                    cursor.float += 2;
                    return Ok(Passing::Direct(
                        self.pair_of_doubles(floats[cursor.float - 2]),
                    ));
                }
                cursor.float = floats.len();
                self.on_stack(cursor, shape, 0, alignment).map(direct)
            }
            Some(_) => {
                let first = if shape.size == 8 {
                    cursor.integer.next_multiple_of(2)
                } else {
                    cursor.integer
                };
                if let Some(pieces) = self.all_general(shape, integers, first) {
                    cursor.integer = first + pieces.len();
                    return Ok(Passing::Direct(pieces));
                }
                cursor.integer = integers.len();
                self.on_stack(cursor, shape, 0, alignment).map(direct)
            }
        }
    }

    fn elfv2(self, shape: &Shape, role: Role, cursor: &mut Cursor) -> Result<Passing, AbiIssue> {
        let vectors = match shape.homogeneous(8) {
            Some((kind @ LeafKind::Vector, count)) => Some((kind, 16, count)),
            _ => None,
        };
        let members = vectors.or_else(|| {
            let (precision, count) = self.in_doublewords(shape)?;
            let bytes = u64::from(precision.bits() / 8);
            Some((LeafKind::Float(precision), bytes, count))
        });
        // An aggregate of floats is aligned as one of them is, a `long double` as its doubles.
        let first =
            if vectors.is_some() || shape.composite && shape.alignment >= 16 && members.is_none() {
                cursor.integer.next_multiple_of(2)
            } else {
                cursor.integer
            };
        let (registers, used) = if vectors.is_some() {
            (self.convention.vector_arguments(), &mut cursor.vector)
        } else {
            (self.convention.float_arguments(), &mut cursor.float)
        };
        let left = &registers[*used..];
        // An unnamed vector goes in no vector register.
        let Some((kind, bytes, count)) =
            members.filter(|_| !left.is_empty() && (role.named || vectors.is_none()))
        else {
            return self.at_places(shape, cursor, first, |_, _| None);
        };
        let taken = left.len().min(usize::try_from(count).unwrap_or(usize::MAX));
        *used += taken;
        let end = taken as u64 * bytes;
        let mut pieces = self.members(kind, count, left);
        let Passing::Direct(places) = self.at_places(shape, cursor, first, |_, _| None)? else {
            unreachable!("places are direct")
        };
        let mut left_over = Vec::new();
        for place in places {
            let last = place.object_offset + place.bytes;
            if !role.named {
                for piece in &mut pieces {
                    if (place.object_offset..last).contains(&piece.object_offset) {
                        let copy = self.part(&place, piece.object_offset, piece.bytes);
                        piece.copy = Some((copy.location, copy.low));
                    }
                }
            }
            // What the float registers do not reach.
            let from = end.max(place.object_offset);
            if from < last {
                left_over.push(self.part(&place, from, last - from));
            }
        }
        pieces.append(&mut left_over);
        Ok(Passing::Direct(pieces))
    }

    /// The `bytes` bytes of the object from `from` where `place` holds them.
    fn part(self, place: &AbiPiece, from: u64, bytes: u64) -> AbiPiece {
        let before = from - place.object_offset;
        let after = place.bytes - before - bytes;
        let (location, low) = match place.location {
            AbiLocation::Stack(offset) => (AbiLocation::Stack(offset + before as i64), 0),
            register @ AbiLocation::Register(_) => (
                register,
                place.low + if self.big_endian { after } else { before } as u8,
            ),
        };
        AbiPiece {
            location,
            low,
            object_offset: from,
            bytes,
            ..place.clone()
        }
    }

    fn i386(self, shape: &Shape, role: Role, cursor: &mut Cursor) -> Result<Passing, AbiIssue> {
        // Windows passes the address of a structure that an attribute, on it
        // or within it, aligns past a word.
        if self.windows() && role.named && shape.composite && shape.alignment > shape.scalars.max(4)
        {
            return self.by_reference(cursor);
        }
        let apple = self.format == Format::MachO;
        if shape.scalar() == Some(LeafKind::Vector) {
            // xmm0 on; a variadic function takes none there.
            let registers = if apple { 4 } else { 3 };
            if !role.variadic && cursor.vector < registers {
                cursor.vector += 1;
                let slot = 16 + 2 * cursor.vector as RegisterIndex;
                return Ok(Passing::Direct(self.vector(slot, 0)));
            }
            return match (self.windows(), role.variadic) {
                (false, _) => self.on_stack(cursor, shape, 0, 16).map(direct),
                (true, false) => self.by_reference(cursor),
                (true, true) => Err(AbiIssue::UnsupportedType),
            };
        }
        if shape.holds_vector() {
            // Elsewhere compilers disagree on the alignment.
            return if apple {
                self.on_stack(cursor, shape, 0, 16).map(direct)
            } else {
                Err(AbiIssue::UnsupportedType)
            };
        }
        let registers = self.convention.arguments();
        let integer = if shape.composite {
            shape.lone_float().is_none()
        } else {
            shape.scalar() == Some(LeafKind::Integer)
        };
        if integer && cursor.integer < registers.len() {
            let words = usize::try_from(shape.size.div_ceil(4)).unwrap_or(usize::MAX);
            if self.convention == Convention::Regparm {
                if let Some(pieces) = self.all_general(shape, registers, cursor.integer) {
                    cursor.integer += pieces.len();
                    return Ok(Passing::Direct(pieces));
                }
                cursor.integer = registers.len();
            } else if words == 1 && !shape.composite {
                cursor.integer += 1;
                return Ok(direct(self.in_general(
                    registers[cursor.integer - 1],
                    shape,
                    0,
                )));
            } else if self.wide_uses_registers || shape.composite && !self.windows() {
                cursor.integer = cursor.integer.saturating_add(words).min(registers.len());
            }
        }
        self.on_stack(cursor, shape, 0, 4).map(direct)
    }

    fn i386_result(self, shape: &Shape) -> Option<Passing> {
        let float = |precision: Precision| {
            direct(self.float_piece(318, 0, 0, u64::from(precision.bits() / 8)))
        };
        match shape.scalar() {
            Some(LeafKind::Float(precision)) => return Some(float(precision)),
            Some(LeafKind::LongDouble) => return Some(Passing::Direct(x87(RegisterClass::X87))),
            Some(LeafKind::Vector) => return Some(Passing::Direct(self.vector(18, 0))),
            Some(LeafKind::Integer) if shape.size > 8 => return None,
            Some(LeafKind::Integer) => {}
            // System V returns every composite in memory. Windows and Apple
            // return in registers one that is as large as a register or two, Apple only
            // where its members are too.
            None if !(self.windows() || self.format == Format::MachO && shape.register_sized)
                || !matches!(shape.size, 1 | 2 | 4 | 8) =>
            {
                return None;
            }
            None => {
                if self.format == Format::MachO
                    && let Some(precision) = shape.lone_float()
                {
                    return Some(float(precision));
                }
            }
        }
        self.all_general(shape, &[0, 2], 0).map(Passing::Direct)
    }

    /// Go's register ABI gives each scalar of a value a register, or the whole
    /// value the stack; its assembly ABI has the stack alone.
    fn go(self, shape: &Shape, cursor: &mut Cursor) -> Result<Passing, AbiIssue> {
        let integers = self.convention.arguments();
        let floats = self.convention.float_arguments();
        let (mut general, mut vector) = (cursor.integer, cursor.float);
        let pieces: Option<Vec<_>> = shape
            .leaves
            .iter()
            .map(|leaf| {
                if leaf.repeated || leaf.bits > 64 {
                    return None;
                }
                let index = if leaf.kind == LeafKind::Integer {
                    general += 1;
                    integers.get(general - 1)
                } else {
                    vector += 1;
                    floats.get(vector - 1)
                }?;
                Some(register(
                    *index,
                    0,
                    leaf.offset / 8,
                    leaf.bits / 8,
                    class_of(leaf),
                ))
            })
            .collect();
        if let Some(pieces) = pieces {
            (cursor.integer, cursor.float) = (general, vector);
            return Ok(Passing::Direct(pieces));
        }
        self.packed(cursor, shape).map(direct)
    }

    /// The scalar WebAssembly passes a value as: its own, or the only one of
    /// a structure that is no larger.
    fn wasm_scalar(self, shape: &Shape) -> Option<&Leaf> {
        match shape.leaves.as_slice() {
            [leaf] if !leaf.bit_field && leaf.bits == shape.size * 8 => Some(leaf),
            _ => None,
        }
    }

    fn wasm(self, shape: &Shape, role: Role, cursor: &mut Cursor) -> Result<Passing, AbiIssue> {
        if !role.named {
            return Err(AbiIssue::UnsupportedType);
        }
        let Some(leaf) = self.wasm_scalar(shape) else {
            return self.by_reference(cursor);
        };
        let pieces = (0..leaf.bits.div_ceil(64))
            .map(|part| {
                let index = self.convention.arguments().get(cursor.integer)?;
                cursor.integer += 1;
                let from = part * 8;
                let class = if leaf.bits > 64 {
                    RegisterClass::Integer
                } else {
                    class_of(leaf)
                };
                Some(register(*index, 0, from, (shape.size - from).min(8), class))
            })
            .collect::<Option<Vec<_>>>()
            .ok_or(AbiIssue::UnsupportedType)?;
        Ok(Passing::Direct(pieces))
    }

    /// The arguments after the number, a register for each word.
    fn syscall(self, shape: &Shape, cursor: &mut Cursor) -> Result<Passing, AbiIssue> {
        let registers = &self.convention.arguments()[1..];
        let word = match self.convention {
            Convention::SyscallI386 | Convention::SyscallMips | Convention::SyscallPowerPc => 4,
            _ => 8,
        };
        if shape.scalar() != Some(LeafKind::Integer) || shape.size > word {
            return Err(AbiIssue::UnsupportedType);
        }
        let index = registers
            .get(cursor.integer)
            .ok_or(AbiIssue::UnsupportedType)?;
        cursor.integer += 1;
        Ok(direct(register(
            *index,
            0,
            0,
            shape.size,
            RegisterClass::Integer,
        )))
    }
}

impl Cursor {
    /// The first of the free VFP registers for `count` floats in a row, a multiple of
    /// `every` of them from the first register: a float may take one that a double's
    /// alignment left. Once one goes on the stack, all later ones do.
    fn singles(&mut self, count: u64, precision: Precision, every: usize) -> Option<RegisterIndex> {
        let size = u32::from(precision.bits() / 32);
        let singles = u32::try_from(count).ok()? * size;
        let mask = u16::try_from((1u32 << singles) - 1).ok()?;
        let first = (0..=16u32.checked_sub(singles)?)
            .step_by(size as usize * every)
            .find(|first| self.singles >> first & mask == mask);
        match first {
            Some(first) => self.singles &= !(mask << first),
            None => self.singles = 0,
        }
        first.map(|first| first as RegisterIndex)
    }
}

fn class_of(leaf: &Leaf) -> RegisterClass {
    if leaf.kind == LeafKind::Integer {
        RegisterClass::Integer
    } else {
        RegisterClass::Simd
    }
}

/// The top of the x87 stack: the significand, then the sign and exponent.
fn x87(class: RegisterClass) -> Vec<AbiPiece> {
    vec![register(282, 0, 0, 8, class), register(283, 0, 8, 2, class)]
}

/// System V's class of the eight bytes of a value.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Eightbyte {
    Integer,
    Sse,
    /// The upper half of the vector whose lower half precedes it.
    SseUp,
    X87,
}

/// The classes of a value of up to two eightbytes, none for one that holds
/// only padding; or nothing for a value System V passes in memory.
fn eightbytes(shape: &Shape) -> Option<[Option<Eightbyte>; 2]> {
    if shape.size > 16 || shape.unaligned {
        return None;
    }
    let mut classes = [None; 2];
    for leaf in &shape.leaves {
        let class = match leaf.kind {
            LeafKind::Integer => Eightbyte::Integer,
            LeafKind::Float(_) => Eightbyte::Sse,
            LeafKind::LongDouble => Eightbyte::X87,
            LeafKind::Vector => Eightbyte::Sse,
        };
        for (at, merged) in (0u64..).zip(&mut classes) {
            let class = if at == 1 && leaf.kind == LeafKind::Vector {
                Eightbyte::SseUp
            } else {
                class
            };
            if leaf.offset < (at + 1) * 64 && leaf.offset + leaf.bits > at * 64 {
                *merged = Some(match *merged {
                    None => class,
                    Some(before) if before == class => class,
                    Some(before) if [before, class].contains(&Eightbyte::Integer) => {
                        Eightbyte::Integer
                    }
                    Some(Eightbyte::Sse | Eightbyte::SseUp) if class != Eightbyte::X87 => {
                        Eightbyte::Sse
                    }
                    Some(_) => return None,
                });
            }
        }
    }
    if classes[1] == Some(Eightbyte::SseUp) && classes[0] != Some(Eightbyte::Sse) {
        classes[1] = Some(Eightbyte::Sse);
    }
    // The second half of a `long double` alone has no place.
    let x87 = |class: Option<Eightbyte>| class == Some(Eightbyte::X87);
    (x87(classes[0]) == x87(classes[1])).then_some(classes)
}

fn classed(
    shape: &Shape,
    classes: &[Option<Eightbyte>; 2],
    mut next: impl FnMut(RegisterClass) -> RegisterIndex,
) -> Vec<AbiPiece> {
    let mut upper = None;
    (0u64..)
        .step_by(8)
        .zip(classes)
        .filter_map(|(from, class)| {
            let class = match (*class)? {
                Eightbyte::Integer => RegisterClass::Integer,
                Eightbyte::Sse | Eightbyte::SseUp | Eightbyte::X87 => RegisterClass::Simd,
            };
            let index = upper
                .filter(|_| classes[1] == Some(Eightbyte::SseUp))
                .unwrap_or_else(|| next(class));
            upper = Some(index + 1);
            Some(register(index, 0, from, (shape.size - from).min(8), class))
        })
        .collect()
}

#[cfg(test)]
mod tests;
