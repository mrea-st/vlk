use crate::render::int::Printed;
use vlk_arch::arch::RegisterIndex;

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
    /// Tells whether a condition holds whose flags no instruction read here sets.
    pub(in crate::render) condition_provider: String,
    pub(in crate::render) goroutine: Option<super::super::goroutine::Goroutine>,
    pub(in crate::render) isa: Isa,
    pub(in crate::render) stack_pointer_moves: bool,
    /// The variables through which memory is accessed as it may be, unaligned.
    pub(in crate::render) unaligned: rustc_hash::FxHashSet<RegisterIndex>,
    /// The values the function returns in one structure, when more than one.
    pub(in crate::render) results: Vec<vlk_ir::ir::ResultRegister>,
    /// The function returns nothing: a `return` carries no value.
    pub(in crate::render) void_return: bool,
    pub(in crate::render) float_return: Option<Precision>,
    pub(in crate::render) names: FxHashMap<RegisterIndex, &'a str>,
    pub(in crate::render) landing_pads: FxHashMap<u64, Vec<(u64, u64)>>,
    pub(in crate::render) strings: FxHashMap<u64, String>,
    /// The text of each constant string object, by address.
    pub(in crate::render) string_objects: FxHashMap<u64, String>,
    pub(in crate::render) places: super::super::places::Places,
    /// What the calls leave open until their callees are printed.
    pub(in crate::render) opened: std::cell::RefCell<crate::render::calls::Opened>,
    pub(in crate::render) call_returns_used: std::cell::RefCell<FxHashMap<String, bool>>,
    pub(in crate::render) frame_origins: FxHashMap<RegisterIndex, i64>,
    /// The addresses past the stack pointer that name no storage of the frame as C
    /// declares it, by their distance from it.
    pub(in crate::render) frame_addresses: FxHashMap<i64, String>,
    pub(in crate::render) local_aggregates: FxHashMap<i64, super::super::aggregates::Aggregate>,
    pub(in crate::render) symbols: &'a super::super::FunctionSymbols<'a>,
    pub(in crate::render) globals: crate::render::globals::Globals<'a>,
    /// Non-executable `(start, size)` ranges: a constant address inside one is a global.
    pub(in crate::render) data_ranges: &'a [(u64, u64)],
    /// Structure fields the debug info names, by struct and byte offset.
    pub(in crate::render) members: FxHashMap<(String, i64), Member>,
    /// For a field that shares a cell with others, the union members there
    /// by offset, one per width.
    pub(in crate::render) member_views: FxHashMap<(String, i64), Vec<Member>>,
    /// The arrays inside recovered structures, by struct: each one's offset and
    /// element type.
    pub(in crate::render) array_members: FxHashMap<String, Vec<(i64, String, CType)>>,
    pub(in crate::render) arrays: FxHashMap<String, crate::render::naming::Layout>,
    pub(in crate::render) returned: Option<Declared>,
    /// The function's return type when it is a pointer.
    pub(in crate::render) return_pointer_type: Option<CType>,
    /// The function's return type as C writes it.
    pub(in crate::render) return_type: String,
    pub(in crate::render) registers: super::super::registers::Registers,
    pub(in crate::render) value_bits: FxHashMap<RegisterIndex, u32>,
    pub(in crate::render) sign_extended:
        FxHashMap<RegisterIndex, vlk_analysis::types::value_width::SignExtended>,
    pub(in crate::render) read_once: rustc_hash::FxHashSet<RegisterIndex>,
    /// The names a project gives variables, and the length of the one each has without it.
    pub(in crate::render) given: Vec<(String, usize)>,
    /// What is known of the loops, once asked for.
    pub(in crate::render) loops: std::cell::OnceCell<vlk_analysis::analysis::loop_tests::Loops>,
    /// The steps of the locals that stay within their type, once asked for.
    pub(in crate::render) slot_steps:
        std::cell::OnceCell<vlk_analysis::analysis::counters::ExactSlotSteps>,
    pub(in crate::render) scales: Scales<'a>,
    pub(in crate::render) transfer_values: rustc_hash::FxHashSet<(RegisterIndex, Expr)>,
    /// For each variable of the IR that holds the significand of a `long double`,
    /// the one that holds its sign and exponent, which names it.
    pub(in crate::render) extended_values: FxHashMap<RegisterIndex, RegisterIndex>,
    /// The functions whose address the body takes, to declare ahead of it.
    pub(in crate::render) taken: std::cell::RefCell<std::collections::BTreeSet<String>>,
    pub(in crate::render) helpers: super::super::helpers::Helpers,
    /// The structures members were printed of, each with the member's name.
    pub(in crate::render) members_printed:
        std::cell::RefCell<rustc_hash::FxHashSet<(String, String)>>,
    pub(in crate::render) memo: Memo,
    /// A call printed where the variable it is assigned to is read.
    pub(in crate::render) fused: std::cell::RefCell<Option<(RegisterIndex, Printed)>>,
}

/// What the variables of the function as it was typed are multiples of, once asked for.
pub(in crate::render) struct Scales<'a> {
    ir: &'a vlk_ir::ir::FunctionIr,
    known: std::cell::OnceCell<FxHashMap<RegisterIndex, u64>>,
}

impl<'a> Scales<'a> {
    pub(in crate::render) fn new(ir: &'a vlk_ir::ir::FunctionIr) -> Self {
        Self {
            ir,
            known: std::cell::OnceCell::new(),
        }
    }

    pub(in crate::render) fn of(&self, variable: RegisterIndex) -> Option<u64> {
        self.known
            .get_or_init(|| vlk_analysis::types::scales::address_register_scales(self.ir))
            .get(&variable)
            .copied()
    }
}

impl Ctx<'_> {
    pub(in crate::render) fn loops(&self) -> &vlk_analysis::analysis::loop_tests::Loops {
        self.loops
            .get_or_init(|| vlk_analysis::analysis::loop_tests::Loops::of(self.ir))
    }

    pub(in crate::render) fn slot_steps(
        &self,
    ) -> &vlk_analysis::analysis::counters::ExactSlotSteps {
        self.slot_steps.get_or_init(|| {
            let sp = vlk_arch::arch::stack_pointer(self.isa);
            let slots = self.places.variables_of_their_own(sp);
            vlk_analysis::analysis::counters::exact_slot_steps(self.ir, slots)
        })
    }

    /// Whether a register read at `width` bits reads a whole address: all
    /// 64 bits, or as many as the target's pointers have.
    pub(in crate::render) fn whole_address(&self, width: u8) -> bool {
        width == 64 || width == vlk_arch::arch::pointer_bits(self.isa)
    }

    pub(in crate::render) fn raw_vector(&self, index: RegisterIndex) -> bool {
        vlk_arch::arch::vector_half(self.isa, index).is_some()
            && self
                .known(index)
                .declared
                .is_some_and(|declared| declared.integer)
    }

    /// Whether `address` is that of an object declared `volatile`, whose reads and writes
    /// are printed as the machine code has them.
    pub(in crate::render) fn is_volatile(&self, address: &Expr) -> bool {
        let mut terms = Vec::new();
        vlk_ir::ir::visit::sum_terms(address, false, &mut terms);
        terms.iter().any(|(term, _)| {
            crate::render::naming::pointer_target(term, self)
                .is_some_and(|target| target.is_volatile())
        })
    }

    /// Whether the `bytes` at `address` are data of the image.
    pub(in crate::render) fn is_data(&self, address: u64, bytes: u64) -> bool {
        let next = self
            .data_ranges
            .partition_point(|(start, _)| *start <= address);
        self.data_ranges[..next]
            .last()
            .is_some_and(|(start, size)| {
                size.checked_sub(address - start)
                    .is_some_and(|rest| rest >= bytes)
            })
    }

    /// The first data that begins after `address`, where that is less than a page away.
    pub(super) fn data_after(&self, address: u64) -> Option<u64> {
        vlk_analysis::analysis::shared_structures::data_after(self.data_ranges, address)
    }

    pub(super) fn bit_values(&self) -> bool {
        matches!(
            self.isa,
            vlk_base::target::Isa::Arm32 | vlk_base::target::Isa::Mips32
        ) || self.abi.is_some()
            // Integer registers carry the floats a convention passes as bits.
            || self.ir.float_abi != vlk_base::target::FloatAbi::Double
            || self.registers.iter().any(|(index, known)| {
                self.raw_vector(index)
                    || known.float.is_some()
                        && vlk_arch::arch::vector_half(self.isa, index).is_some()
            })
    }

    pub(in crate::render) fn register(&self, index: RegisterIndex, width: u8) -> String {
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
