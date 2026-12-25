//! Declarations of functions and structures that no debug information describes.

use vlk_base::target::{Isa, LongDouble};
use vlk_loader::loader::Image;
use vlk_loader::loader::dwarf::{FunctionTypes, UnitTypes};
use vlk_types::types::abi::{LayoutKind, TypeLayout};
use vlk_types::types::{Abi, AbiIssue, CType, Convention};

use super::runtime::callee_name;
use super::words::scalar_layout;

/// The declaration of the function at `address` where its name is that of a runtime or
/// library function that takes or returns floats of 16 bytes, for which no code tells that
/// the registers of one belong together.
pub(crate) fn wide_float_function(image: &Image, address: u64) -> Option<FunctionTypes> {
    use vlk_prototypes::prototypes::{long_double_library, wide_float_runtime};
    LayoutKind::quad(image.isa).filter(|_| image.functions.contains_key(&address))?;
    let abi = image.platform_abi().ok()?;
    let (name, outside) = callee_name(image, address)?;
    let library = || {
        // The C library names a function on quads so where `long double` may be another
        // format.
        let quad = name.strip_prefix("__");
        match quad.and_then(|name| name.strip_suffix("ieee128")) {
            Some(name) => long_double_library(&format!("{name}l"), LongDouble::Quad),
            None => long_double_library(name, image.long_double?),
        }
    };
    let prototype =
        wide_float_runtime(name, image.isa).or_else(|| library().filter(|_| outside))?;
    let layout = |ty: &CType| value_layout(ty, image.isa);
    let params = prototype.params.into_iter();
    let params = params.map(|ty| {
        let layout = layout(&ty).ok_or(AbiIssue::UnsupportedType);
        (ty, layout)
    });
    let returned = layout(&prototype.ret)?;
    Some(undescribed(
        params.collect(),
        Some((prototype.ret, returned)),
        abi,
    ))
}

/// The layout of a scalar in memory, one of 16 bytes included.
pub fn value_layout(ty: &CType, isa: Isa) -> Option<TypeLayout> {
    let (size, kind) = if ty.is_quad() {
        (16, LayoutKind::quad(isa)?)
    } else if ty.is_pair_of_doubles() {
        (16, LayoutKind::LongDouble)
    } else if let Some(bytes) = ty.vector_bytes() {
        (bytes, LayoutKind::Vector)
    } else if ty.to_string().ends_with("__int128") {
        (16, LayoutKind::Integer)
    } else if let Some((bits, _)) = ty.integer() {
        (u64::from(bits / 8), LayoutKind::Integer)
    } else {
        return scalar_layout(ty, vlk_arch::arch::pointer_bytes(isa));
    };
    Some(TypeLayout {
        size,
        alignment: Some(size),
        kind,
        trivial: true,
    })
}

/// The declaration of a function that no entry of debug information describes.
pub(crate) fn undescribed(
    params: Vec<(CType, Result<TypeLayout, AbiIssue>)>,
    ret: Option<(CType, TypeLayout)>,
    abi: Abi,
) -> FunctionTypes {
    use vlk_types::types::calls::{FunctionSource, TypeSource};
    let count = params.len();
    let (types, param_layouts): (Vec<_>, Vec<_>) = params.into_iter().unzip();
    let (ret, ret_layout) = ret.unzip();
    FunctionTypes {
        locals: Vec::new(),
        locals_from_body: Vec::new(),
        registers: Vec::new(),
        param_layouts,
        param_aggregate_sizes: vec![None; count],
        param_function_results: Vec::new(),
        params: types.into_iter().map(|ty| (None, Some(ty))).collect(),
        ret,
        ret_aggregate_size: ret_layout
            .as_ref()
            .filter(|layout| layout.is_composite())
            .map(|layout| layout.size),
        variadic: false,
        ret_layout: Ok(ret_layout),
        abi: Ok(abi),
        source: FunctionSource {
            function: TypeSource { unit: 0, die: 0 },
            parameters: vec![None; count],
            result: None,
        },
    }
}

/// A structure of `count` members of the type `element`, and its definition.
pub(crate) fn homogeneous_structure(
    element: &CType,
    member_layout: &TypeLayout,
    count: u8,
    convention: Convention,
) -> ((CType, TypeLayout), UnitTypes) {
    use vlk_types::types::abi::LayoutField;
    let bytes = member_layout.size;
    let CType::Named(element_name) = element else {
        unreachable!("a float or vector type is named");
    };
    let structure = format!("vlk_{}s{count}", element_name.trim_start_matches("vlk_"));
    let fields: Vec<String> = (0..count).map(|member| format!("f{member}")).collect();
    let size = bytes * u64::from(count);
    let ret_layout = TypeLayout {
        size,
        alignment: Some(bytes),
        kind: LayoutKind::Struct(
            (0..u64::from(count))
                .map(|member| LayoutField {
                    bit_offset: member * bytes * 8,
                    bit_size: None,
                    defined: true,
                    layout: member_layout.clone(),
                })
                .collect(),
        ),
        trivial: true,
    };
    let unit = UnitTypes {
        members: fields
            .iter()
            .enumerate()
            .map(|(member, name)| vlk_types::types::Member {
                structure: structure.clone(),
                offset: member as i64 * bytes as i64,
                name: name.clone(),
                ty: element.clone(),
                width: bytes,
            })
            .collect(),
        definitions: vec![vlk_types::types::Definition {
            name: format!("struct {structure}"),
            members: fields
                .iter()
                .map(|name| format!("{element_name} {name};"))
                .collect(),
            fields,
            contains: Vec::new(),
            size,
            alignment: Some(bytes),
            compatible_with: vec![convention],
        }],
        ..UnitTypes::default()
    };
    let ty = CType::Named(format!("struct {structure}"));
    ((ty, ret_layout), unit)
}
