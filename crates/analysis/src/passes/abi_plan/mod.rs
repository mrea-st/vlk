//! Where the values of a declared signature live when a function is
//! entered and left: the registers that carry the words of each logical
//! parameter, the objects passed in memory, and the object a result is
//! built in. The analysis records these facts and reads the objects in
//! memory through variables that hold their addresses; the IR keeps its
//! physical parameters and result.

use rustc_hash::{FxHashMap, FxHashSet};
use vlk_arch::arch::RegisterIndex;

use vlk_ir::ir::visit::{address_terms, low_word};
use vlk_ir::ir::{Expr, FunctionIr, StmtKind};
use vlk_types::types::{
    AbiLocation, AbiPiece, CType, Convention, Extension, Member, Param, Passing, Precision,
    RegisterClass, ValueAbi, sanitize,
};

use super::abi_objects;

mod fields;
mod words;

/// A register word of a logical parameter.
#[derive(Clone, Debug)]
pub struct Capture {
    pub register: RegisterIndex,
    pub piece: AbiPiece,
    /// How the word is declared: as the register's whole 64 bits, or, on
    /// a 32-bit target, as the word or member the register holds.
    pub ty: CType,
    /// The logical parameter the word is of.
    pub parameter: usize,
    /// The member of the parameter the variable holds, when the body reads the word a
    /// member at a time.
    pub field: Option<Member>,
    /// The integer members the word holds, in order.
    pub parts: Vec<Member>,
    /// Whether the body may read the parameter itself for the word.
    pub direct: bool,
    /// How the register holds a parameter narrower than itself, where the
    /// body reads the bits above it.
    pub extension: Option<Extension>,
    /// The float the register holds, as the path to it in the parameter, and
    /// the precision it is held in, where that is not the bytes in order.
    pub float: Option<(String, Precision)>,
}

/// A variable that holds the address of an object passed in memory.
#[derive(Clone, Debug)]
pub struct Pointer {
    pub register: RegisterIndex,
    pub offset: u64,
    /// The logical parameter the object is; `None` for the result.
    pub parameter: Option<usize>,
    /// The bytes of an object that addresses computed from the variable are in, where they
    /// are not all followed.
    pub held: Option<u64>,
}

impl Pointer {
    /// The address the variable holds, where the ones computed from it are not all followed.
    #[must_use]
    pub fn address(&self) -> Option<Address> {
        Some(Address {
            register: self.register,
            parameter: self.parameter,
            size: self.held?,
        })
    }
}

/// A register that holds the address of an object on entry which the body goes on reading
/// and writing it through, where the address cannot be followed.
#[derive(Clone, Debug)]
pub struct Address {
    pub register: RegisterIndex,
    /// The logical parameter the object is; `None` for the result.
    pub parameter: Option<usize>,
    /// The bytes of the object.
    pub size: u64,
}

/// The bytes from the start of an object to an address in it, where they are known.
type Place = Option<i64>;

impl Address {
    /// The variables of `ir` that hold this address or one computed from it, where such an
    /// address may lie outside the object, which C allows no pointer to. None where all lie
    /// in the object or at its end.
    #[must_use]
    pub fn variables_outside(&self, ir: &FunctionIr) -> FxHashSet<RegisterIndex> {
        let stmts = || ir.code.blocks.iter().flat_map(|block| &block.stmts);
        let pointer = vlk_arch::arch::pointer_bytes(ir.isa);
        let places = self.places(ir);
        let leaves = |value: &Expr| self.leaves(value, false, pointer, &places);
        if stmts().any(|stmt| match &stmt.kind {
            StmtKind::Store { addr, value, .. } => {
                self.leaves(addr, true, pointer, &places) || leaves(value)
            }
            _ => stmt.operands().into_iter().any(leaves),
        }) {
            places.into_keys().collect()
        } else {
            FxHashSet::default()
        }
    }

    /// Whether `ir` reads or writes memory outside the object at a known distance from it,
    /// which is then no memory of the object's.
    fn strays(&self, ir: &FunctionIr) -> bool {
        let pointer = vlk_arch::arch::pointer_bytes(ir.isa);
        let places = self.places(ir);
        let outside = |addr: &Expr| {
            let place = place(addr, pointer, &places).flatten();
            place.is_some_and(|at| u64::try_from(at).map_or(true, |at| at >= self.size))
        };
        fn reads(expr: &Expr, outside: &impl Fn(&Expr) -> bool) -> bool {
            matches!(expr, Expr::Load { addr, .. } if outside(addr))
                || (vlk_ir::ir::visit::children(expr).into_iter())
                    .any(|child| reads(child, outside))
        }
        let mut stmts = ir.code.blocks.iter().flat_map(|block| &block.stmts);
        stmts.any(|stmt| {
            matches!(&stmt.kind, StmtKind::Store { addr, .. } if outside(addr))
                || (stmt.operands().into_iter()).any(|operand| reads(operand, &outside))
        })
    }

    /// The variables of `ir` that hold this address or one computed from it.
    fn places(&self, ir: &FunctionIr) -> FxHashMap<RegisterIndex, Place> {
        let stmts = || ir.code.blocks.iter().flat_map(|block| &block.stmts);
        let pointer = vlk_arch::arch::pointer_bytes(ir.isa);
        let mut places = FxHashMap::from_iter([(self.register, Some(0))]);
        loop {
            let known = places.len();
            for stmt in stmts() {
                if let StmtKind::Assign { dest, value } = &stmt.kind
                    && !places.contains_key(&dest.index)
                    && let Some(place) = place(value, pointer, &places)
                {
                    places.insert(dest.index, place);
                }
            }
            if places.len() == known {
                return places;
            }
        }
    }

    /// Whether `value`, an address that is `accessed` or any other value, computes an address
    /// that is not known to lie in the object.
    fn leaves(
        &self,
        value: &Expr,
        accessed: bool,
        pointer: u8,
        places: &FxHashMap<RegisterIndex, Place>,
    ) -> bool {
        if let Expr::Load { addr, .. } = value {
            return self.leaves(addr, true, pointer, places);
        }
        let mut terms = Vec::new();
        address_terms(value, false, pointer, &mut terms);
        let Some(start) = terms.iter().find_map(|term| object_term(term, places)) else {
            let mut children = vlk_ir::ir::visit::children(value).into_iter();
            return children.any(|child| self.leaves(child, false, pointer, places));
        };
        if terms.len() == 1 {
            return false;
        }
        let known = start.map(|start| start.wrapping_add(constant(&terms, pointer)));
        let inside = known
            .and_then(|at| u64::try_from(at).ok())
            .is_some_and(|at| at <= self.size);
        let mut rest = terms
            .iter()
            .filter(|(term, _)| !matches!(term, Expr::Const(..)));
        !inside
            || !accessed && rest.clone().count() > 1
            || rest.any(|(term, _)| self.leaves(term, false, pointer, places))
    }
}

/// The place `value` has in the object that the variables in `places` point into; the outer
/// `None` is a value that is no address computed from theirs.
fn place(value: &Expr, pointer: u8, places: &FxHashMap<RegisterIndex, Place>) -> Option<Place> {
    let mut terms = Vec::new();
    address_terms(value, false, pointer, &mut terms);
    if let Some(start) = terms.iter().find_map(|term| object_term(term, places)) {
        let indexed = terms
            .iter()
            .filter(|(term, _)| !matches!(term, Expr::Const(..)))
            .count()
            > 1;
        return Some(
            start
                .filter(|_| !indexed)
                .map(|start| start.wrapping_add(constant(&terms, pointer))),
        );
    }
    match low_word(value) {
        Expr::Select(select) => [&select.then, &select.els]
            .into_iter()
            .find_map(|arm| place(arm, pointer, places)),
        _ => None,
    }
}

fn object_term(
    (term, negative): &(&Expr, bool),
    places: &FxHashMap<RegisterIndex, Place>,
) -> Option<Place> {
    match low_word(term) {
        Expr::Reg { index, .. } if !negative => places.get(index).copied(),
        _ => None,
    }
}

/// The sum of the constants of `terms`, as addresses of `pointer` bytes add up.
fn constant(terms: &[(&Expr, bool)], pointer: u8) -> i64 {
    let sum = terms
        .iter()
        .fold(0_i64, |sum, (term, negative)| match term {
            Expr::Const(value, _) if *negative => sum.wrapping_sub(*value as i64),
            Expr::Const(value, _) => sum.wrapping_add(*value as i64),
            _ => sum,
        });
    if pointer == 4 {
        i64::from(sum as i32)
    } else {
        sum
    }
}

/// The object a result is built in.
#[derive(Clone, Debug)]
pub struct ResultObject {
    pub ty: CType,
    /// The register pieces it is returned in.
    pub pieces: Vec<AbiPiece>,
    /// Whether it is returned through memory the caller provides.
    pub indirect: bool,
    /// The integer members each piece holds.
    pub parts: Vec<Vec<Member>>,
}

/// A logical parameter the body reads as a physical parameter of its own.
#[derive(Clone, Copy, Debug)]
pub struct Fixed {
    pub position: usize,
    /// Its register, or `None` for the stack parameter at that position.
    pub register: Option<RegisterIndex>,
}

#[derive(Clone, Debug)]
pub struct Plan {
    /// The logical parameters, with the names the declaration gives them.
    pub params: Vec<(String, CType)>,
    pub captures: Vec<Capture>,
    pub pointers: Vec<Pointer>,
    pub result: Option<ResultObject>,
    pub big_endian: bool,
    /// Whether the target is 32-bit, where each register is a word.
    pub words: bool,
    pub fixed: Vec<Fixed>,
    /// The parameters that arrive in a register of their own.
    pub kept: Vec<Param>,
    pub ret: CType,
    pub addresses: Vec<Address>,
}

impl Plan {
    /// The variables the body sets from the entry registers, which the printed
    /// declarations set from the logical parameters instead.
    pub fn declared(&self) -> impl Iterator<Item = RegisterIndex> + '_ {
        self.pointers.iter().map(|pointer| pointer.register).chain(
            self.captures
                .iter()
                .filter(|capture| capture.field.is_some())
                .map(|capture| capture.register),
        )
    }
}

/// The bits of the word holding `piece` that the value defines, a structure's
/// first bytes the highest of them where `from_top`.
fn mask(value: &ValueAbi, piece: &AbiPiece, from_top: bool) -> u64 {
    let start = piece.object_offset * 8;
    let end = start + piece.bytes * 8;
    let mut mask = 0;
    for &(offset, count) in &value.defined_bits {
        let low = offset.max(start);
        let high = (offset + count).min(end);
        if low < high {
            let bits = high - low;
            let range = u64::MAX >> (64 - bits);
            mask |= if from_top && piece.class == Some(RegisterClass::Integer) {
                range << (u64::from(piece.low) * 8 + end - high)
            } else {
                range << (low - start)
            };
        }
    }
    mask
}

/// Whether `value` is a scalar of 16 bytes or a wider vector passed in memory, or by
/// eightbytes in registers of one kind, of which a parameter may have those no register is
/// left for on the stack.
fn wide_scalar(value: &ValueAbi, returned: bool) -> bool {
    // A vector may be declared with less alignment, which is nothing to its register.
    let in_vector_register = matches!(&value.passing, Passing::Direct(pieces)
        if (pieces.iter()).all(|piece| piece.class == Some(RegisterClass::Simd)));
    if !CType::VECTOR_SIZES.contains(&value.size)
        || value.alignment != value.size && !in_vector_register
        || value.defined_bits != [(0, value.size * 8)]
    {
        return false;
    }
    let Passing::Direct(pieces) = &value.passing else {
        return true;
    };
    let mut end = 0;
    for piece in pieces {
        let placed = match piece.location {
            AbiLocation::Register(_) => {
                piece.bytes == 8
                    && matches!(
                        piece.class,
                        Some(RegisterClass::Integer | RegisterClass::Simd)
                    )
                    && piece.class == pieces[0].class
            }
            AbiLocation::Stack(_) => !returned && piece.class.is_none() && piece.copy.is_none(),
        };
        if !placed || piece.low != 0 || piece.object_offset != end {
            return false;
        }
        end += piece.bytes;
    }
    end == value.size && (pieces.len() == 1 || pieces[0].location != pieces[1].location)
}

fn logical_type(ty: &CType, value: &ValueAbi, returned: bool) -> Option<CType> {
    if value.aggregate {
        return Some(ty.clone());
    }
    let integer = |signed| {
        let name = if signed {
            "__int128"
        } else {
            "unsigned __int128"
        };
        CType::Named(name.to_owned())
    };
    let wide = match ty {
        CType::Int { bytes: 16, signed } => Some(integer(*signed)),
        CType::Named(name) => match name.split_whitespace().collect::<Vec<_>>().as_slice() {
            ["__int128"] | ["signed", "__int128"] | ["__int128", "signed"] => Some(integer(true)),
            ["unsigned", "__int128"] | ["__int128", "unsigned"] => Some(integer(false)),
            _ if ty.is_quad() || ty.is_pair_of_doubles() || ty.vector_bytes().is_some() => {
                Some(ty.unqualified())
            }
            _ => None,
        },
        _ => None,
    };
    if value.size > 8 || wide.is_some() {
        return wide.filter(|_| wide_scalar(value, returned));
    }
    if ty
        .integer()
        .is_some_and(|(bits, _)| u64::from(bits) != value.size * 8)
    {
        return None;
    }
    Some(ty.clone())
}

/// The type the body gives a parameter whose declaration tells only its place.
pub(crate) fn recovered_type<'ir>(ir: &'ir FunctionIr, value: &ValueAbi) -> Option<&'ir CType> {
    let Passing::Direct(pieces) = &value.passing else {
        return None;
    };
    let [piece] = pieces.as_slice() else {
        return None;
    };
    if !ir.declaration.shown_places || piece.class != Some(RegisterClass::Integer) {
        return None;
    }
    let held = |param: &&Param| piece.location == AbiLocation::Register(param.index);
    let ty = &ir.declaration.params.iter().find(held)?.ty;
    let word = u32::from(vlk_arch::arch::pointer_bits(ir.isa));
    let whole = ty.integer().is_some_and(|(bits, _)| bits == word);
    (ty.is_pointer() || whole).then_some(ty)
}

struct ValidatedAbi<'ir> {
    signature: &'ir vlk_types::types::DeclaredSignature,
    params: Vec<(String, CType)>,
    ret: CType,
    /// The bits the body reads of each register on entry, where every statement is known.
    demands: Option<FxHashMap<RegisterIndex, u64>>,
    captured: FxHashSet<RegisterIndex>,
    /// The words whose padding the body reads.
    padded: FxHashSet<RegisterIndex>,
}

/// Whether the definition is printed with the parameters its declaration
/// gives rather than those the analysis recovered.
#[must_use]
pub fn prints_declaration(ir: &FunctionIr) -> bool {
    validate(ir).is_some()
}

fn validate(ir: &FunctionIr) -> Option<ValidatedAbi<'_>> {
    let signature = ir.declaration.signature.as_ref()?;
    let Ok(abi) = signature.abi.as_ref() else {
        return None;
    };
    if signature.params.len() != abi.arguments.len()
        || !abi.arguments.iter().chain(&abi.result).any(|value| {
            value.aggregate || value.size > 8 && !abi.convention.splits_wide_arguments()
        })
    {
        return None;
    }
    for (ty, value) in signature
        .params
        .iter()
        .map(|(_, ty)| ty)
        .zip(&abi.arguments)
        .chain(abi.result.iter().map(|value| (&signature.ret, value)))
    {
        if value.validate().is_err() {
            return None;
        }
        if value.aggregate {
            let definition =
                ir.types.definitions.iter().find(
                    |definition| matches!(ty, CType::Named(name) if *name == definition.name),
                )?;
            if definition.size != value.size
                || definition.alignment != Some(value.alignment)
                || !definition.compatible_with.contains(&abi.convention)
            {
                return None;
            }
        }
    }
    let params: Option<Vec<_>> = signature
        .params
        .iter()
        .zip(&abi.arguments)
        .map(|((name, ty), value)| {
            let ty = match recovered_type(ir, value) {
                Some(ty) => ty.clone(),
                None => logical_type(ty, value, false)?,
            };
            Some((sanitize(name), ty))
        })
        .collect();
    let params = params?;
    let ret = match &abi.result {
        Some(value) => logical_type(&signature.ret, value, true)?,
        None => signature.ret.clone(),
    };
    if abi.result.as_ref().is_some_and(|value| matches!(&value.passing, Passing::Direct(pieces) if pieces.iter().any(|piece| !matches!(piece.location, AbiLocation::Register(_))))) {
        return None;
    }
    let from_top = |value: &ValueAbi| ir.big_endian && value.aggregate;
    let return_masks: Vec<_> = match abi.result.as_ref().map(|value| (&value.passing, value)) {
        // The body returns a scalar as one value, whatever words carry it.
        Some((Passing::Direct(_), value))
            if abi.convention.splits_wide_arguments() && !value.aggregate =>
        {
            vec![u64::MAX >> (64 - value.size.min(8) * 8)]
        }
        Some((Passing::Direct(pieces), value)) => pieces
            .iter()
            .map(|piece| mask(value, piece, from_top(value)))
            .collect(),
        _ => vec![0],
    };
    if !crate::ssa::returns_values(ir, return_masks.len()) {
        return None;
    }
    let demands = crate::ssa::entry_demands(ir, &return_masks);
    let mut captured = FxHashSet::default();
    let mut padded = FxHashSet::default();
    for value in &abi.arguments {
        // A scalar on a 32-bit target stays the parameter the body reads.
        if abi.convention.splits_wide_arguments() && !value.aggregate {
            continue;
        }
        if let Passing::Direct(pieces) = &value.passing {
            for piece in pieces {
                let AbiLocation::Register(index) = piece.location else {
                    continue;
                };
                if !captured.insert(index) {
                    return None;
                }
                // Copied whole, a word carries the padding the object has.
                if demanded(demands.as_ref(), index) & !mask(value, piece, from_top(value)) != 0 {
                    padded.insert(index);
                }
            }
        }
    }
    Some(ValidatedAbi {
        signature,
        params,
        ret,
        demands,
        captured,
        padded,
    })
}

/// The bits `demands` tells of `register`, all where it is unknown what the body reads.
fn demanded(demands: Option<&FxHashMap<RegisterIndex, u64>>, register: RegisterIndex) -> u64 {
    demands.map_or(u64::MAX, |demands| {
        demands.get(&register).copied().unwrap_or(0)
    })
}

/// The float narrower than its register that `piece` of a parameter is: a
/// `PowerPC` register holds it as a double, others in their low bits. The
/// outer `None` is one the declaration does not name.
fn held_float(
    ir: &FunctionIr,
    ty: &CType,
    value: &ValueAbi,
    piece: &AbiPiece,
) -> Option<Option<(String, Precision)>> {
    if piece.class != Some(RegisterClass::Simd) || piece.bytes == 8 {
        return Some(None);
    }
    let (path, precision) = if value.aggregate {
        let leaf = crate::types::layouts::leaves(&ir.types.members, ty, &value.defined_bits)?
            .take_while(|leaf| leaf.offset <= piece.object_offset)
            .find(|leaf| leaf.offset == piece.object_offset)?;
        (format!(".{}", leaf.path), leaf.ty.precision()?)
    } else {
        (String::new(), ty.precision()?)
    };
    let held = if ir.isa.powerpc() {
        Precision::Double
    } else {
        precision
    };
    Some(Some((path, held)))
}

/// The plan of a function whose declared signature has an aggregate the
/// plan covers, reading the objects passed in memory through variables
/// that hold their addresses and words of several members as a variable
/// for each; `None` leaves the function as it was.
pub fn prepare(ir: &mut FunctionIr) -> Option<Plan> {
    let homes = homes(ir);
    if homes.is_empty() {
        return plan(ir, &homes);
    }
    let before = ir.code.blocks.clone();
    let mut stores: Vec<usize> = homes
        .iter()
        .flat_map(|home| &home.stores)
        .copied()
        .collect();
    stores.sort_unstable();
    for at in stores.into_iter().rev() {
        ir.code.blocks[0].stmts.remove(at);
    }
    let plan = plan(ir, &homes);
    if plan.is_none() {
        ir.code.blocks = before;
    }
    plan
}

/// The memory right below the part of a structure passed on the stack where the function puts
/// the words of it that registers pass: the parameter, which holds them already.
struct Home {
    parameter: usize,
    /// The statements of the first block that store the words.
    stores: Vec<usize>,
}

fn homes(ir: &FunctionIr) -> Vec<Home> {
    let signature = ir.declaration.signature.as_ref();
    let Some(abi) = signature.and_then(|signature| signature.abi.as_ref().ok()) else {
        return Vec::new();
    };
    let split = abi
        .arguments
        .iter()
        .enumerate()
        .filter(|(_, value)| value.aggregate);
    split
        .filter_map(|(parameter, value)| {
            let Passing::Direct(pieces) = &value.passing else {
                return None;
            };
            let tail = stack_tail(value, pieces, false)??;
            let abi_objects::Source::Stack(start) = tail.source else {
                return None;
            };
            let words: Vec<_> = pieces
                .iter()
                .filter_map(|piece| match piece.location {
                    AbiLocation::Register(register) => {
                        let place = start - tail.offset as i64 + piece.object_offset as i64;
                        Some((register, place, piece.bytes as u8))
                    }
                    AbiLocation::Stack(_) => None,
                })
                .collect();
            let stores = abi_objects::entry_stores(ir, &words)?;
            (!stores.is_empty()).then_some(Home { parameter, stores })
        })
        .collect()
}

fn plan(ir: &mut FunctionIr, homes: &[Home]) -> Option<Plan> {
    let Some(ValidatedAbi {
        signature,
        params,
        ret,
        demands,
        captured,
        padded,
    }) = validate(ir)
    else {
        return returned_object(ir);
    };
    let Ok(abi) = signature.abi.as_ref() else {
        unreachable!("ABI validation requires a supported signature");
    };
    let words = abi.convention.splits_wide_arguments();
    let arguments = &abi.arguments;
    let (mut storage, kept, fixed) = if words {
        words::storage(ir, &abi.arguments, homes)?
    } else {
        (
            parameter_storage(&abi.arguments, homes)?,
            Vec::new(),
            Vec::new(),
        )
    };
    let result = result_object(abi.result.as_ref(), &ret, &mut storage)?;
    let Storage {
        mut objects,
        pointer_parameters,
        mut captures,
    } = storage;
    if !words {
        for (object, parameter) in objects.iter_mut().zip(&pointer_parameters) {
            // The caller extends a scalar to a word, which its value ends on a
            // big-endian target.
            let Some(parameter) = parameter.filter(|parameter| !arguments[*parameter].aggregate)
            else {
                continue;
            };
            object.extension = ir
                .declaration
                .convention
                .result_extension(&params[parameter].1)
                .filter(|extension| extension.width == 64);
        }
        for capture in &mut captures {
            let value = &arguments[capture.parameter];
            if abi.convention == Convention::Elfv2 || ir.big_endian {
                capture.float =
                    held_float(ir, &params[capture.parameter].1, value, &capture.piece)?;
            }
        }
    }
    let pointer_registers: FxHashSet<_> = objects
        .iter()
        .filter_map(|object| match object.source {
            abi_objects::Source::Register(index) => Some(index),
            abi_objects::Source::Stack(_) | abi_objects::Source::StackAddress(_) => None,
        })
        .collect();
    if ir.declaration.params.iter().any(|param| {
        !captured.contains(&param.index)
            && !pointer_registers.contains(&param.index)
            && !kept.iter().any(|kept| kept.index == param.index)
            && !captures
                .iter()
                .any(|capture| capture.register == param.index)
            && demanded(demands.as_ref(), param.index) != 0
    }) {
        return None;
    }
    let arrays: Vec<_> = (objects.iter().zip(&pointer_parameters))
        .map(|(object, parameter)| {
            let parameter = parameter.filter(|parameter| arguments[*parameter].aggregate)?;
            Some(arrays_in(ir, &params[parameter].1, object.offset))
        })
        .collect();
    let mut named = FxHashSet::default();
    for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
        named.extend(vlk_ir::ir::visit::statement_writes(stmt));
        vlk_ir::ir::visit::for_each_read(stmt, |register| {
            named.insert(register);
        });
    }
    captures.retain(|capture| named.contains(&capture.register));
    let (pointers, addresses) = reached(ir, objects, pointer_parameters, arrays)?;
    let mut plan = Plan {
        params,
        captures,
        pointers,
        result,
        big_endian: ir.big_endian,
        words,
        fixed,
        kept,
        ret,
        addresses,
    };
    fields::captures(ir, &mut plan);
    for capture in &mut plan.captures {
        if padded.contains(&capture.register) {
            capture.parts.clear();
            capture.extension = ir
                .declaration
                .convention
                .result_extension(&plan.params[capture.parameter].1)
                .filter(|extension| extension.width == 64);
        }
    }
    fields::split(ir, &mut plan);
    mark_direct_captures(ir, &mut plan, homes);
    Some(plan)
}

/// Where the arrays in the structure `ty` start, from its byte `from` on.
fn arrays_in(ir: &FunctionIr, ty: &CType, from: u64) -> Vec<u64> {
    let members = ir.types.members.iter();
    members
        .filter(|member| ty.structure() == Some(member.structure.as_str()))
        .filter(|member| matches!(member.ty, CType::Array(_)))
        .filter_map(|member| u64::try_from(member.offset).ok()?.checked_sub(from))
        .collect()
}

/// The variables that hold the addresses of `objects`, each of the parameter in
/// `parameters`, and the registers that go on holding one where they cannot all be followed.
fn reached(
    ir: &mut FunctionIr,
    objects: Vec<abi_objects::Object>,
    parameters: Vec<Option<usize>>,
    arrays: Vec<Option<Vec<u64>>>,
) -> Option<(Vec<Pointer>, Vec<Address>)> {
    let mut follow = |objects: &[abi_objects::Object], parameters: &[Option<usize>]| {
        let bindings = abi_objects::prepare(ir, objects)?;
        let pointers = bindings.into_iter().zip(parameters);
        Some(
            pointers
                .map(|(binding, &parameter)| Pointer {
                    register: binding.register,
                    offset: binding.offset,
                    parameter,
                    held: None,
                })
                .collect(),
        )
    };
    if let Some(pointers) = follow(&objects, &parameters) {
        return Some((pointers, Vec::new()));
    }
    let mut addresses = Vec::new();
    let (mut stacked, mut stacked_parameters) = (Vec::new(), Vec::new());
    let mut stacked_arrays = Vec::new();
    for ((object, parameter), arrays) in objects.into_iter().zip(parameters).zip(arrays) {
        if let abi_objects::Source::Register(register) = object.source {
            addresses.push(Address {
                register,
                parameter,
                size: object.size,
            });
        } else {
            stacked.push(object);
            stacked_parameters.push(parameter);
            stacked_arrays.push(arrays);
        }
    }
    if let Some(pointers) = follow(&stacked, &stacked_parameters) {
        return Some((pointers, addresses));
    }
    let before = ir.code.blocks.clone();
    let Some(bindings) = crate::observer::checked("passes::abi_objects::hold", ir, |ir| {
        abi_objects::hold(ir, &stacked, &stacked_arrays)
    }) else {
        ir.code.blocks = before;
        return None;
    };
    let pointers: Vec<Pointer> = (bindings.into_iter().zip(&stacked).zip(stacked_parameters))
        .map(|((binding, object), parameter)| Pointer {
            register: binding.register,
            offset: binding.offset,
            parameter,
            held: Some(object.size),
        })
        .collect();
    let mut held = pointers.iter().filter_map(Pointer::address);
    if held.any(|address| address.strays(ir)) {
        ir.code.blocks = before;
        return None;
    }
    Some((pointers, addresses))
}

/// The plan of a function that returns by value the structure its result
/// address points at: the body builds it in an object of its own, which it
/// reaches through the variables the address passes to where that can be
/// followed, else through one variable holding the object's address in
/// place of the caller's, and keeps its other parameters as they are.
fn returned_object(ir: &mut FunctionIr) -> Option<Plan> {
    let register = ir.declaration.convention.indirect_result()?;
    let CType::Named(name) = &ir.declaration.ret_type else {
        return None;
    };
    let tag = name.strip_prefix("struct ")?.to_owned();
    let address = ir
        .declaration
        .params
        .iter()
        .find(|param| param.index == register)?;
    if address.ty.pointee_struct() != Some(tag.as_str())
        || !ir.declaration.stack_params.is_empty()
        || ir.declaration.variadic
    {
        return None;
    }
    let kept: Vec<Param> = ir
        .declaration
        .params
        .iter()
        .filter(|param| param.index != register)
        .cloned()
        .collect();
    let size = ir
        .types
        .structures
        .iter()
        .find(|structure| structure.name == tag)
        .and_then(|structure| {
            let pointer = vlk_arch::arch::pointer_bytes(ir.isa);
            structure.size.or_else(|| {
                let ends: Option<Vec<u64>> = structure
                    .fields
                    .iter()
                    .map(|(offset, ty)| offset.checked_add(u64::from(ty.size(pointer)?)))
                    .collect();
                ends?.into_iter().max()
            })
        })?;
    let object = abi_objects::Object {
        offset: 0,
        size,
        source: abi_objects::Source::Register(register),
        output: true,
        extension: None,
        defined_bits: vec![(0, size * 8)],
    };
    let (pointers, addresses) = reached(ir, vec![object], vec![None], vec![None])?;
    Some(Plan {
        params: kept
            .iter()
            .map(|param| (param.name.clone(), param.ty.clone()))
            .collect(),
        captures: Vec::new(),
        addresses,
        pointers,
        result: Some(ResultObject {
            ty: ir.declaration.ret_type.clone(),
            pieces: Vec::new(),
            indirect: true,
            parts: Vec::new(),
        }),
        big_endian: ir.big_endian,
        words: false,
        fixed: kept
            .iter()
            .enumerate()
            .map(|(position, param)| Fixed {
                position,
                register: Some(param.index),
            })
            .collect(),
        kept,
        ret: ir.declaration.ret_type.clone(),
    })
}

/// Where the values of a signature live on entry: the registers that
/// carry their bits and the objects passed in memory.
#[derive(Default)]
struct Storage {
    objects: Vec<abi_objects::Object>,
    /// The parameter each object stands for; `None` for the result.
    pointer_parameters: Vec<Option<usize>>,
    captures: Vec<Capture>,
}

/// The part of a value its stack pieces hold, from the first of them on;
/// the outer `None` where they do not line up. All of the value where the
/// function puts the rest of it below them.
fn stack_tail(
    value: &ValueAbi,
    pieces: &[AbiPiece],
    whole: bool,
) -> Option<Option<abi_objects::Object>> {
    let mut tail: Option<(u64, i64)> = None;
    for piece in pieces {
        let AbiLocation::Stack(offset) = piece.location else {
            continue;
        };
        let base = offset.checked_sub(i64::try_from(piece.object_offset).ok()?)?;
        match tail {
            Some((_, previous)) if previous != base => return None,
            Some((start, _)) if start <= piece.object_offset => {}
            _ => tail = Some((piece.object_offset, base)),
        }
    }
    let Some((start, base)) = tail else {
        return Some(None);
    };
    let start = if whole { 0 } else { start };
    Some(Some(abi_objects::Object {
        offset: start,
        size: value.size.checked_sub(start)?,
        defined_bits: value
            .defined_bits
            .iter()
            .filter_map(|&(offset, count)| {
                let end = offset + count;
                let low = offset.max(start * 8);
                (low < end).then(|| (low - start * 8, end - low))
            })
            .collect(),
        source: abi_objects::Source::Stack(base.checked_add(i64::try_from(start).ok()?)?),
        output: false,
        extension: None,
    }))
}

/// The object a caller passes the address of at `pointer`.
fn in_memory(value: &ValueAbi, pointer: AbiLocation) -> abi_objects::Object {
    abi_objects::Object {
        offset: 0,
        size: value.size,
        defined_bits: value.defined_bits.clone(),
        source: match pointer {
            AbiLocation::Register(register) => abi_objects::Source::Register(register),
            AbiLocation::Stack(slot) => abi_objects::Source::StackAddress(slot),
        },
        output: false,
        extension: None,
    }
}

/// The storage of each parameter; `None` where its stack pieces do not line
/// up.
fn parameter_storage(arguments: &[ValueAbi], homes: &[Home]) -> Option<Storage> {
    let mut storage = Storage::default();
    for (parameter, value) in arguments.iter().enumerate() {
        match &value.passing {
            Passing::Direct(pieces) => {
                for piece in pieces {
                    if let AbiLocation::Register(register) = piece.location {
                        storage.captures.push(Capture {
                            register,
                            piece: piece.clone(),
                            ty: CType::U64,
                            parameter,
                            field: None,
                            parts: Vec::new(),
                            direct: false,
                            extension: None,
                            float: None,
                        });
                    }
                }
                if let Some(tail) = stack_tail(
                    value,
                    pieces,
                    homes.iter().any(|home| home.parameter == parameter),
                )? {
                    storage.objects.push(tail);
                    storage.pointer_parameters.push(Some(parameter));
                }
            }
            Passing::Indirect { pointer, .. } => {
                storage.objects.push(in_memory(value, *pointer));
                storage.pointer_parameters.push(Some(parameter));
            }
        }
    }
    Some(storage)
}

/// The object an aggregate or a result of 16 bytes or more is built in, adding to
/// `storage` the memory a caller passes for it. The outer `None` is a
/// result passed in a way the plan does not cover.
fn result_object(
    value: Option<&ValueAbi>,
    ret: &CType,
    storage: &mut Storage,
) -> Option<Option<ResultObject>> {
    let result = match value {
        Some(value) if value.aggregate || value.size >= 16 => {
            let (pieces, indirect) = match &value.passing {
                Passing::Direct(pieces) => (pieces.clone(), false),
                Passing::Indirect {
                    pointer: AbiLocation::Register(index),
                    ..
                } => {
                    storage.objects.push(abi_objects::Object {
                        offset: 0,
                        size: value.size,
                        defined_bits: value.defined_bits.clone(),
                        source: abi_objects::Source::Register(*index),
                        output: true,
                        extension: None,
                    });
                    storage.pointer_parameters.push(None);
                    (Vec::new(), true)
                }
                _ => return None,
            };
            Some(ResultObject {
                ty: ret.clone(),
                pieces,
                indirect,
                parts: Vec::new(),
            })
        }
        _ => None,
    };
    Some(result)
}

/// Lets a capture read as its parameter or the member it holds where the body never writes
/// its register: neither changes, so that is what the register holds at every read.
fn mark_direct_captures(ir: &FunctionIr, plan: &mut Plan, homes: &[Home]) {
    let writes: FxHashSet<_> = ir
        .code
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .flat_map(vlk_ir::ir::visit::statement_writes)
        .collect();
    let word = if plan.words { 4 } else { 8 };
    for capture in &mut plan.captures {
        let parameter = &plan.params[capture.parameter].1;
        let Some(ty) = held_type(capture, parameter, word, plan.big_endian) else {
            continue;
        };
        // The entry alone sets a member's variable.
        let written = capture.field.is_none() && writes.contains(&capture.register);
        // The function may write the parameter where it has all of it in memory.
        let kept = homes.iter().any(|home| home.parameter == capture.parameter);
        if written || kept || parameter.is_volatile() || ty.is_volatile() {
            continue;
        }
        capture.ty = ty.unqualified();
        capture.direct = true;
    }
}

/// The type of the parameter, or of the one member of it, that the lowest bits of the
/// register are.
fn held_type(capture: &Capture, parameter: &CType, word: u64, big_endian: bool) -> Option<CType> {
    if let Some(member) = &capture.field {
        return Some(member.ty.clone());
    }
    let piece = &capture.piece;
    match capture.parts.as_slice() {
        [member] => {
            let lowest = !big_endian || piece.start(word, true) + member.width == word;
            let integer = member.ty.integer().is_some() && lowest;
            (member.width == piece.bytes && (integer || member.ty == capture.ty))
                .then(|| member.ty.clone())
        }
        [] if capture.float.is_none() => {
            let (bits, signed) = parameter.integer()?;
            let extended = capture
                .extension
                .is_none_or(|by| (u32::from(by.bits), by.signed) == (bits, signed));
            (matches!(bits, 8 | 16 | 32 | 64)
                && !parameter.is_bool()
                && piece.object_offset == 0
                && piece.bytes == u64::from(bits / 8)
                && extended)
                .then(|| parameter.clone())
        }
        _ => None,
    }
}

#[cfg(test)]
mod tests;
