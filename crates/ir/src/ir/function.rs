//! A function as the stages after the lift see it: its code, and what is known beside it.

use std::collections::{BTreeMap, BTreeSet};
use vlk_arch::arch::RegisterIndex;

use super::{Block, Blocks, Call, Callee, ConstantTable, ResultExtensions, Stmt};
use vlk_base::target::{FloatAbi, Isa};
use vlk_types::types::{
    Access, CType, Convention, DebugLocal, DeclaredSignature, Definition, EntryAlignment,
    Extension, Member, Param, Precision, StackParam, Structure,
};

#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct FunctionIr {
    pub addr: u64,
    pub name: Option<String>,
    pub size: u64,
    pub isa: Isa,
    pub big_endian: bool,
    pub float_abi: FloatAbi,
    pub code: Code,
    pub declaration: Declaration,
    pub types: Types,
    pub frame: StackFrame,
    pub calls: Calls,
}

/// The statements, and what tells how to read them.
#[derive(Debug, Clone, Default, serde::Serialize, serde::Deserialize)]
pub struct Code {
    pub blocks: Blocks,
    /// The blocks exceptions unwind into, each with the code ranges whose
    /// calls throw them there.
    pub landing_pads: Vec<(u64, Vec<(u64, u64)>)>,
    pub variable_registers: BTreeMap<RegisterIndex, RegisterIndex>,
    pub debug_registers: Vec<(RegisterIndex, String)>,
    /// The constants the function uses as addresses of data the image
    /// holds, such as its string literals, whatever their magnitude.
    pub addresses: BTreeSet<u64>,
    /// Read-only data read at a computed address, as far as that address reaches.
    pub constant_tables: Vec<ConstantTable>,
}

/// What the function takes and returns, and where.
#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct Declaration {
    pub convention: Convention,
    pub params: Vec<Param>,
    /// The argument registers that are no parameters since calls of the function leave them
    /// without a value for it.
    pub unset: Vec<RegisterIndex>,
    /// Parameters the debug info places in the caller's stack frame.
    pub stack_params: Vec<StackParam>,
    /// The debug info declares further, variadic, parameters.
    pub variadic: bool,
    pub ret_type: CType,
    /// The source declaration and its ABI mapping, separate from physical inputs.
    pub signature: Option<DeclaredSignature>,
    /// Whether that declaration is only of the places of the values, as the code shows
    /// them: an integer has the type its register has in `params`.
    pub shown_places: bool,
    /// Where the function may return the whole of its xmm result register and not only the
    /// float in it: the argument registers it would take whole.
    pub open_vector: Option<Vec<RegisterIndex>>,
    /// The second result register, where the function leaves a word in it beside its result
    /// and no caller tells whether that is the high word of one of two.
    pub second_word: Option<RegisterIndex>,
    /// The bytes of its arguments the function removes from the stack, when known.
    pub stack_removed: Option<u16>,
    /// The argument registers the function's declaration gives integers
    /// narrower than them, and how the convention has the caller extend each,
    /// where C extends a value of the declared type in the same way.
    pub entry_extensions: BTreeMap<RegisterIndex, Extension>,
}

/// The types of the values, and the definitions they name.
#[derive(Debug, Clone, Default, serde::Serialize, serde::Deserialize)]
pub struct Types {
    /// The types the prototypes of the library functions the body calls
    /// give the variables it passes them and those holding their results.
    pub value_types: BTreeMap<RegisterIndex, CType>,
    /// The variables the function passes where a callee takes a pointer.
    pub pointer_values: Vec<RegisterIndex>,
    pub signed_params: rustc_hash::FxHashSet<RegisterIndex>,
    pub accesses: Vec<Access>,
    /// The types of frame slots, by offset from the stack pointer on entry,
    /// that only ever hold a pointer to a recovered structure.
    pub slot_types: BTreeMap<i64, CType>,
    /// Structures recovered from the accesses through pointer parameters.
    pub structures: Vec<Structure>,
    /// The tags of those a request shares over several functions, whose members
    /// they all settle together.
    pub shared_structures: BTreeSet<String>,
    pub definitions: Vec<Definition>,
    pub members: Vec<Member>,
    /// The structures and unions held by value inside another, each by its
    /// path and offset in the outermost.
    pub embedded_members: Vec<Member>,
    /// The members of a union, at whatever depth, that `members` leaves out for
    /// another at the same offset.
    pub union_members: Vec<Member>,
    /// Fixed-address objects with source types from debug information.
    pub debug_globals: Vec<(u64, CType, u64)>,
    /// Those the code shows to be structures: the address, the type and how many bytes are
    /// known of each.
    pub data: Vec<(u64, CType, u64)>,
    /// The addresses it stores to at which a datum starts, as all functions show them.
    pub data_starts: BTreeSet<u64>,
    /// The bytes it names a place in that are known to be one datum, where all functions are
    /// known: where each starts and ends.
    pub data_extents: Option<Vec<(u64, u64)>>,
}

/// The stack frame, by offset from the stack pointer on entry.
#[derive(Debug, Clone, Default, serde::Serialize, serde::Deserialize)]
pub struct StackFrame {
    /// The lowest offset that the stack pointer reaches once its adjustments
    /// are gone; 0 while they remain.
    pub bottom: i64,
    pub entry_alignment: Option<EntryAlignment>,
    pub debug_locals: Vec<DebugLocal>,
    /// The slots where the prologue saves registers that each return restores:
    /// no local of the function reaches into them.
    pub saved_slots: Vec<i64>,
    /// Entry-stack bounds of register argument spill storage, when known.
    pub stack_spills: Option<(i64, i64)>,
    /// The ranges that the function reached through one pointer before its
    /// accesses named their slots: each is one object.
    pub pointed_ranges: Vec<(i64, i64)>,
    /// Whether a return leaves the stack pointer elsewhere than where it was on entry, where
    /// the caller goes on with it.
    pub returns_moved: bool,
}

/// Two words next to each other among the arguments of a call, in places where its convention
/// passes a value of 64 bits.
#[derive(Debug, Clone, Copy, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct WordPair {
    /// The position of the first.
    pub first: usize,
    /// Whether the argument before it is a register the code does not set for the call, which
    /// passes nothing if the two are one value.
    pub left_out: bool,
}

/// What is known of the calls beside what each lists.
#[derive(Debug, Clone, Default, serde::Serialize, serde::Deserialize)]
pub struct Calls {
    pub callees: BTreeMap<u64, Callee>,
    /// The function type the debug information declares for the pointer
    /// each call, by its address, goes through.
    pub pointer_calls: BTreeMap<u64, CType>,
    /// The declaration, with its places, of the function each of them reaches that takes or
    /// returns a structure, a union or a scalar of 16 bytes.
    pub pointer_signatures: BTreeMap<u64, DeclaredSignature>,
    /// The calls through pointers that pass the address for a result in memory as their last
    /// argument.
    pub result_addresses: BTreeSet<u64>,
    /// The positions of the arguments each call, by address, passes as doubles
    /// where no declaration tells: those of a variadic function of the program,
    /// and the parameters handed on in floating-point registers.
    pub double_arguments: BTreeMap<u64, Vec<usize>>,
    /// Where each call, by address, lists two words that may be one value of 64 bits, as no
    /// declaration tells.
    pub word_pairs: BTreeMap<u64, Vec<WordPair>>,
    /// The calls whose callees are declared to return integers narrower
    /// than the result register, and how the convention has them extend
    /// the result, where C extends it in the same way.
    pub result_extensions: ResultExtensions,
}

impl Declaration {
    #[must_use]
    pub fn new(convention: Convention) -> Self {
        Self {
            convention,
            params: Vec::new(),
            unset: Vec::new(),
            stack_params: Vec::new(),
            variadic: false,
            ret_type: CType::U64,
            signature: None,
            shown_places: false,
            open_vector: None,
            second_word: None,
            stack_removed: None,
            entry_extensions: BTreeMap::new(),
        }
    }
}

impl FunctionIr {
    /// The precision the return register holds a float result in.
    pub fn held_result(&self) -> Option<Precision> {
        let held = self.declaration.ret_type.held(self.isa, self.float_abi);
        held.precision()
    }

    /// Whether the register of `param` holds its float in another precision than the
    /// declaration gives it.
    pub fn widened(&self, param: &Param) -> bool {
        let floats = self.declaration.convention.float_arguments();
        floats.contains(&param.index) && param.ty.held(self.isa, self.float_abi) != param.ty
    }

    pub fn callee(&self, address: u64) -> Option<&Callee> {
        self.calls.callees.get(&address)
    }

    pub fn callee_mut(&mut self, address: u64) -> &mut Callee {
        self.calls.callees.entry(address).or_default()
    }

    /// The scalar declaration of the function at `address`.
    pub fn callee_signature(&self, address: u64) -> Option<&DeclaredSignature> {
        self.callee(address)?.signature.as_ref()
    }

    /// The declaration of the function at `address`, where it takes or returns a structure.
    pub fn callee_composite(&self, address: u64) -> Option<&DeclaredSignature> {
        self.callee(address)?.composite.as_ref()
    }

    /// Whether the call `stmt` passes the address for a result in memory as its last argument.
    pub fn passes_result_address(&self, stmt: &Stmt) -> bool {
        let target = stmt.call().and_then(|call| self.callee(call.target?));
        target.is_some_and(|callee| callee.result_address)
            || (stmt.at).is_some_and(|at| self.calls.result_addresses.contains(&at))
    }

    /// The declaration of the function `stmt` calls, directly or through a pointer, where it
    /// takes or returns a structure.
    pub fn called_composite(&self, stmt: &Stmt) -> Option<&DeclaredSignature> {
        let Call {
            target, through, ..
        } = stmt.call()?;
        match through {
            None => self.callee_composite((*target)?),
            Some(_) => self.calls.pointer_signatures.get(&stmt.at?),
        }
    }

    pub fn single_block(isa: Isa, stmts: Vec<Stmt>) -> Self {
        let convention = Convention::of(isa, vlk_base::target::Format::Elf, false);
        Self::new(isa, convention, vec![Block { start: 0, stmts }])
    }

    /// A function of which only the code is known.
    pub fn new(isa: Isa, convention: Convention, blocks: Vec<Block>) -> Self {
        Self {
            addr: 0,
            name: None,
            size: 0,
            isa,
            big_endian: false,
            float_abi: FloatAbi::default(),
            code: Code {
                blocks: blocks.into(),
                ..Code::default()
            },
            declaration: Declaration::new(convention),
            types: Types::default(),
            frame: StackFrame::default(),
            calls: Calls::default(),
        }
    }
}
