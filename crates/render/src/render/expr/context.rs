use super::{CType, Expr, FxHashMap, Isa, Member, Memo, Precision, reg_name};

#[derive(Clone, Copy, Debug)]
pub(crate) struct Declared {
    pub(crate) bits: u32,
    pub(crate) signed: bool,
    /// A parameter, which arrives extended to 64 bits as its type says.
    pub(crate) param: bool,
    /// Of an integer type, which takes a function's address as a number.
    pub(crate) integer: bool,
    /// A `_Bool`, which holds zero or one.
    pub(crate) truth: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(in crate::render) struct ParameterRead {
    pub(in crate::render) name: String,
    pub(in crate::render) size: u8,
    pub(in crate::render) shift: u32,
    pub(in crate::render) signed: bool,
}

pub(crate) struct Ctx<'a> {
    pub(in crate::render) inline_functions: std::cell::RefCell<Vec<super::super::InlineFunction>>,
    pub(in crate::render) ir: &'a vlk_ir::ir::FunctionIr,
    pub(in crate::render) interface: &'a super::super::interface::Interface,
    pub(in crate::render) variadic: Option<&'a super::super::variadic::Plan>,
    pub(in crate::render) abi: Option<&'a super::super::abi::Plan>,
    pub(in crate::render) call_outputs: super::super::calls::Outputs,
    pub(in crate::render) virtual_tables: super::super::virtual_calls::Tables,
    pub(in crate::render) block_addresses: rustc_hash::FxHashSet<u64>,
    pub(in crate::render) jump_provider: String,
    pub(in crate::render) isa: Isa,
    /// How many values the function returns in one structure, when more
    /// than one.
    pub(in crate::render) results: usize,
    /// The function returns nothing: a `return` carries no value.
    pub(in crate::render) void_return: bool,
    pub(in crate::render) float_return: Option<Precision>,
    pub(in crate::render) names: FxHashMap<u16, &'a str>,
    pub(in crate::render) go_word_types: FxHashMap<u16, CType>,
    pub(in crate::render) callee_signatures:
        std::collections::BTreeMap<u64, vlk_types::types::DeclaredSignature>,
    pub(in crate::render) landing_pads: FxHashMap<u64, Vec<(u64, u64)>>,
    pub(in crate::render) strings: FxHashMap<u64, String>,
    /// Rendered stack address to local name, computed once per function so a
    /// load and its store share a name even after the stack pointer moves.
    pub(in crate::render) slots: FxHashMap<String, String>,
    /// Byte addresses proven to fit a scalar stack parameter at this access width.
    pub(in crate::render) parameter_addresses: FxHashMap<(String, u8), String>,
    pub(in crate::render) parameter_reads: FxHashMap<(String, u8), ParameterRead>,
    /// Rendered stack address within a wider local to that address as bytes
    /// into the local.
    pub(in crate::render) local_parts: FxHashMap<String, String>,
    pub(in crate::render) frame_bounds: FxHashMap<String, String>,
    pub(in crate::render) call_returns_used: std::cell::RefCell<FxHashMap<String, bool>>,
    /// Frame addresses within one declared object, with their remaining byte extent.
    pub(in crate::render) transfer_addresses: FxHashMap<String, (String, u64)>,
    pub(in crate::render) frame_origins: FxHashMap<u16, i64>,
    /// Variables declared `uintptr_t` though they hold 32-bit addresses.
    pub(in crate::render) address_locals: rustc_hash::FxHashSet<u16>,
    pub(in crate::render) frame_addresses: Vec<(Expr, String)>,
    /// Declared width of each local, so a mask to that width can be dropped.
    pub(in crate::render) local_widths: FxHashMap<String, u8>,
    pub(in crate::render) local_aggregates: FxHashMap<String, super::super::aggregates::Aggregate>,
    /// For a union member of a local, the other members at its address,
    /// by width.
    pub(in crate::render) local_views: FxHashMap<String, Vec<(u8, String)>>,
    pub(in crate::render) local_element_types: FxHashMap<String, CType>,
    /// The structure locals by the addresses of their first byte as printed:
    /// their names and types.
    pub(in crate::render) local_structures: FxHashMap<String, (String, CType)>,
    /// Pointer locals whose arithmetic C scales by a pointee wider than a byte.
    pub(in crate::render) local_scaled: rustc_hash::FxHashSet<String>,
    pub(in crate::render) local_floats: FxHashMap<String, Precision>,
    pub(in crate::render) signed_locals: rustc_hash::FxHashSet<String>,
    /// Parameters wider than 32 bits: masking one is a real truncation.
    pub(in crate::render) wide_parameters: rustc_hash::FxHashSet<u16>,
    /// The variables that are a parameter for its whole life, by variable:
    /// their setting from the parameter's register is the parameter itself.
    pub(in crate::render) parameter_variables: FxHashMap<u16, u16>,
    /// Variables set as the function's first statements to storage the
    /// declarations stand for; their assignments are those declarations.
    pub(in crate::render) declared_bindings: rustc_hash::FxHashSet<u16>,
    pub(in crate::render) symbols: &'a super::super::FunctionSymbols<'a>,
    pub(in crate::render) globals: crate::render::globals::Globals<'a>,
    /// The constants that are numbers though a function is at that address, where the
    /// function is of an object.
    pub(in crate::render) numbers: Option<std::collections::BTreeSet<u64>>,
    /// Non-executable `(start, size)` ranges: a constant address inside one is a global.
    pub(in crate::render) data_ranges: &'a [(u64, u64)],
    /// Structure fields the debug info names, by struct and byte offset.
    pub(in crate::render) members: FxHashMap<(String, i64), Member>,
    /// For a field that shares a cell with others, the union members there
    /// by offset, one per width.
    pub(in crate::render) member_views: FxHashMap<(String, i64), Vec<Member>>,
    /// The arrays inside recovered structures, by struct: each one's offset and
    /// element type.
    pub(in crate::render) array_members: FxHashMap<String, Vec<(i64, CType)>>,
    /// The constant each index register adds to the rest of its value.
    pub(in crate::render) index_constants: FxHashMap<u16, u64>,
    pub(in crate::render) element_types: FxHashMap<u16, CType>,
    /// The pointers, by name, to `char`, whose sign the platform decides.
    pub(in crate::render) plain_chars: rustc_hash::FxHashSet<String>,
    pub(in crate::render) arrays: FxHashMap<String, crate::render::naming::Layout>,
    pub(in crate::render) scaled_offsets: FxHashMap<u16, u64>,
    /// Registers whose readers only ever look at the low 32 bits.
    pub(in crate::render) narrow_registers: rustc_hash::FxHashSet<u16>,
    pub(in crate::render) floats: FxHashMap<u16, Precision>,
    pub(in crate::render) readonly_floats: FxHashMap<u16, (String, Precision)>,
    /// Pointers whose arithmetic C scales by a pointee wider than a byte.
    pub(in crate::render) scaled: rustc_hash::FxHashSet<u16>,
    pub(in crate::render) returned: Option<Declared>,
    /// The pointer type each named register is declared with, as a cast
    /// names it, and the function's return type when it is a pointer.
    pub(in crate::render) pointer_types: FxHashMap<u16, String>,
    pub(in crate::render) local_pointer_types: FxHashMap<String, String>,
    pub(in crate::render) return_pointer_type: Option<String>,
    /// The function's return type as C writes it.
    pub(in crate::render) return_type: String,
    pub(in crate::render) declared: FxHashMap<u16, Declared>,
    pub(in crate::render) value_bits: FxHashMap<u16, u32>,
    pub(in crate::render) read_once: rustc_hash::FxHashSet<u16>,
    /// Counter steps, by origin and register, that never pass the largest
    /// value of the counter's signed width.
    pub(in crate::render) exact_steps: rustc_hash::FxHashSet<(u64, u16)>,
    pub(in crate::render) transfer_values: rustc_hash::FxHashSet<(u16, Expr)>,
    /// For each variable of the IR that holds the significand of a `long double`,
    /// the one that holds its sign and exponent, which names it.
    pub(in crate::render) extended_values: FxHashMap<u16, u16>,
    /// The functions whose address the body takes, to declare ahead of it.
    pub(in crate::render) taken: std::cell::RefCell<std::collections::BTreeSet<String>>,
    pub(in crate::render) memo: Memo,
    /// A call printed where the variable it is assigned to is read.
    pub(in crate::render) fused: std::cell::RefCell<Option<(u16, super::super::calls::Captured)>>,
}

impl Ctx<'_> {
    /// Whether `value` is known to be a number though a function is at that address.
    pub(in crate::render) fn number(&self, value: u64) -> bool {
        self.numbers
            .as_ref()
            .is_some_and(|numbers| numbers.contains(&value))
    }

    /// Whether a register read at `width` bits reads a whole address: all
    /// 64 bits, or as many as the target's pointers have.
    pub(in crate::render) fn whole_address(&self, width: u8) -> bool {
        width == 64 || usize::from(width) == vlk_arch::arch::pointer_bytes(self.isa) as usize * 8
    }

    pub(in crate::render) fn raw_vector(&self, index: u16) -> bool {
        vlk_arch::arch::vector_half(self.isa, index).is_some()
            && self
                .declared
                .get(&index)
                .is_some_and(|declared| declared.integer)
    }

    pub(super) fn bit_values(&self) -> bool {
        matches!(
            self.isa,
            vlk_base::target::Isa::Arm32 | vlk_base::target::Isa::Mips32
        ) || self.abi.is_some()
            // Integer registers carry the floats a convention passes as bits.
            || self.ir.float_abi != vlk_base::target::FloatAbi::Double
            || self.declared.keys().any(|index| self.raw_vector(*index))
            || self
                .floats
                .keys()
                .any(|index| vlk_arch::arch::vector_half(self.isa, *index).is_some())
    }

    pub(in crate::render) fn register(&self, index: u16, width: u8) -> String {
        match self.names.get(&index) {
            Some(name) => (*name).to_owned(),
            None => self
                .call_outputs
                .sources
                .get(&index)
                .cloned()
                .unwrap_or_else(|| {
                    let width = if index == vlk_arch::arch::stack_pointer(self.isa) {
                        64
                    } else {
                        width
                    };
                    reg_name(self.isa, index, width)
                }),
        }
    }
}
