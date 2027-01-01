use super::*;
use vlk_base::target::Isa;

fn image(methods: &[(u64, &str, &str)]) -> Image {
    let mut image = Image::from_code(Isa::AArch64, 0x1000, vec![0; 0x100]);
    image.format = vlk_base::target::Format::MachO;
    let methods = methods.iter().map(|&(address, selector, encoding)| Method {
        address: Some(address),
        selector: selector.to_owned(),
        encoding: encoding.to_owned(),
    });
    image.objc_methods = methods.collect();
    image
}

fn spelled(types: &FunctionTypes) -> (String, Vec<String>) {
    let params = types.params.iter();
    (
        types.ret.as_ref().unwrap().to_string(),
        params
            .map(|(_, ty)| ty.as_ref().unwrap().to_string())
            .collect(),
    )
}

fn declared(selector: &str, encoding: &str) -> Option<(String, Vec<String>)> {
    let image = image(&[(0x1000, selector, encoding)]);
    let types = function_types(&image, 0x1000)?;
    let params = &types.params;
    assert_eq!(params[0].0.as_deref(), Some("self"));
    assert_eq!(params[1].0.as_deref(), Some("_cmd"));
    Some(spelled(&types))
}

#[test]
fn an_encoding_gives_the_types_of_a_method() {
    for (selector, encoding, result, parameters) in [
        ("weight", "d16@0:8", "double", &[][..]),
        ("setOn:", "v20@0:8B16", "void", &["_Bool"]),
        (
            "set:of:",
            "v32@0:8@\"Item\"16r*24",
            "void",
            &["void *", "const char *"],
        ),
        (
            "do:at:with:",
            "@40@0:8@?<v@?i>16^{Item=#}24^d32",
            "void *",
            &["void *", "void *", "double *"],
        ),
        (
            "moveTo:by:",
            "v36@0:8{Point=dd}16f32",
            "void",
            &["struct Point", "float"],
        ),
    ] {
        let (ret, params) = declared(selector, encoding).unwrap();
        assert_eq!(ret, result, "{encoding}");
        assert_eq!(params[..2], ["void *", "void *"]);
        assert_eq!(params[2..], *parameters, "{encoding}");
    }
}

#[test]
fn a_type_that_an_encoding_leaves_out_declares_nothing() {
    for (selector, encoding) in [
        ("set:", "v32@0:816"),
        ("set:of:", "v40@0:8{Vector=}16@32"),
        ("bits", "{Bits=b3b5}16@0:8"),
        ("set:", "v28@0:8@16"),
        ("weight", "d16@0"),
        ("moveTo:", "v36@0:8{Point=dd}16f32"),
        ("", ""),
    ] {
        assert_eq!(declared(selector, encoding), None, "{encoding}");
    }
}

#[test]
fn a_structure_is_laid_out_by_its_fields() {
    let image = image(&[
        (0x1000, "frame", "{Rect={Point=dd}{Size=dd}}16@0:8"),
        (0x1010, "time", "{?=qiIq}16@0:8"),
        (0x1020, "small", "{Pair=cq}16@0:8"),
    ]);
    let (types, unit) = image.selector_types("frame").unwrap();
    assert_eq!(types.ret_aggregate_size, Some(32));
    let find = |name: &str| {
        let mut definitions = unit.definitions.iter();
        definitions
            .find(|definition| definition.name == name)
            .unwrap()
    };
    let rect = find("struct Rect");
    assert_eq!(rect.members, ["struct Point f_0;", "struct Size f_10;"]);
    assert_eq!(rect.contains, ["struct Point", "struct Size"]);
    let inner = unit
        .members
        .iter()
        .find(|member| (member.structure.as_str(), member.name.as_str()) == ("Rect", "f_10.f_8"));
    assert_eq!(inner.unwrap().offset, 24);
    assert_eq!(find("struct vlk_qiIq").size, 24);
    let small = find("struct Pair");
    assert_eq!((small.size, small.alignment), (16, Some(8)));
    assert_eq!(small.members, ["int8_t f_0;", "int64_t f_8;"]);
}

#[test]
fn methods_that_differ_declare_nothing_for_their_selector() {
    let image = image(&[
        (0x1000, "size", "f16@0:8"),
        (0x1010, "size", "q16@0:8"),
        (0x1020, "name", "@\"Text\"16@0:8"),
        (0x1030, "name", "@16@0:8"),
        (0x1040, "one", "{Box=d}16@0:8"),
        (0x1050, "two", "{Box=q}16@0:8"),
        (0x1060, "holds", "{Outer={Box=d}}16@0:8"),
        (0x1070, "shared", "q16@0:8"),
        (0x1070, "other", "d16@0:8"),
    ]);
    let types = |address| function_types(&image, address).map(|types| spelled(&types).0);
    assert!(image.selector_types("size").is_none());
    assert_eq!(types(0x1000).as_deref(), Some("float"));
    assert_eq!(types(0x1010).as_deref(), Some("int64_t"));
    assert!(image.selector_types("name").is_some());
    // One name for two structures.
    for address in [0x1040, 0x1050, 0x1060] {
        assert_eq!(types(address), None);
    }
    assert_eq!(types(0x1070), None);
}
