use crate::common;

use vlk::render::Rendered;
use vlk::service::Binary;

const FUNCTIONS: &[&str] = &[
    "fill13", "fill24", "zero13", "copy24", "move16", "length", "compare",
];

fn arguments(code: &str, name: &str, expressions: &[&str]) -> String {
    let marker = format!("{name}(");
    let signature = code
        .lines()
        .find(|line| line.contains(&marker) && line.ends_with(" {"))
        .unwrap_or_else(|| panic!("missing function {name}: {code}"));
    let (_, parameters) = signature.split_once('(').expect("function parameters open");
    let (parameters, _) = parameters
        .split_once(')')
        .expect("function parameters close");
    let types: Vec<_> = parameters
        .split(',')
        .map(|parameter| {
            let parameter = parameter.trim();
            let end = parameter
                .rfind(|c: char| !c.is_ascii_alphanumeric() && c != '_')
                .expect("parameter has a type and name");
            &parameter[..=end]
        })
        .collect();
    assert_eq!(types.len(), expressions.len(), "{signature}");
    types
        .iter()
        .zip(expressions)
        .map(|(ty, value)| format!("({ty})(uintptr_t)({value})"))
        .collect::<Vec<_>>()
        .join(", ")
}

fn execute(name: &str, rendered: &Rendered, label: &str, binary: &Binary) {
    let mut reference = include_str!("cases/inline_functions/functions.c").to_owned();
    for function in FUNCTIONS {
        reference = reference.replace(function, &format!("reference_{function}"));
    }
    let expressions: &[&str] = match name {
        "copy24" => &["a+8", "a+48"],
        "move16" => &["a+32", "a+offset"],
        "compare" => &["a", "b"],
        "length" => &["a"],
        _ => &["a+8"],
    };
    let arguments = arguments(&rendered.code, name, expressions);
    let check = match name {
        "length" => {
            format!("a[offset]=0; if ({name}({arguments}) != reference_length(a)) return 1;")
        }
        "compare" => format!(
            "b[(seed*7)%64] ^= (unsigned char)seed; a[offset]=0; b[63-offset]=0; if ({name}({arguments}) != reference_compare(a,b)) return 1;"
        ),
        "copy24" => {
            format!(
                "{name}({arguments}); reference_copy24(b+8,b+48); if (memcmp(a,b,96)) return 1;"
            )
        }
        "move16" => format!(
            "{name}({arguments}); reference_move16(b+32,b+offset); if (memcmp(a,b,96)) return 1;"
        ),
        _ => format!("{name}({arguments}); reference_{name}(b+8); if (memcmp(a,b,96)) return 1;"),
    };
    let mut definitions = String::new();
    let mut initialization = String::new();
    for line in rendered.code.lines() {
        let Some(declaration) = line.strip_prefix("extern ") else {
            continue;
        };
        let (declaration, comment) = declaration
            .split_once(';')
            .expect("global declaration ends");
        let (ty, global) = declaration.rsplit_once(' ').expect("global type and name");
        let address = comment
            .strip_prefix(" /* address: 0x")
            .expect("global has an address")
            .strip_suffix(" */")
            .expect("address comment ends");
        let address = u64::from_str_radix(address, 16).expect("hexadecimal global address");
        if ty == "uint8_t" {
            let global = global.strip_suffix("[]").expect("literal byte array");
            let bytes = binary
                .image()
                .read_vaddr(address, 16)
                .expect("sixteen literal bytes");
            let values = bytes
                .iter()
                .map(u8::to_string)
                .collect::<Vec<_>>()
                .join(", ");
            definitions.push_str(&format!(
                "_Alignas(16) uint8_t {global}[16] = {{ {values} }};\n"
            ));
            continue;
        }
        assert!(matches!(ty, "double" | "uint64_t"), "{line}");
        let bytes = binary
            .image()
            .read_vaddr(address, 8)
            .expect("fixture literal exists");
        let bits = u64::from_le_bytes(bytes.try_into().expect("eight literal bytes"));
        definitions.push_str(&format!("{declaration};\n"));
        initialization.push_str(&format!(
            "{{ uint64_t bits=UINT64_C({bits}); memcpy(&{global}, &bits, 8); }}\n"
        ));
    }
    let source = format!(
        "#include <stdint.h>\n#include <string.h>\n{reference}\n{}\n{definitions}\nint main(void) {{ {initialization} _Alignas(16) unsigned char a[96], b[96]; for (unsigned seed=0;seed<256;++seed) {{ for (unsigned offset=0;offset<64;++offset) {{ for(unsigned i=0;i<96;++i) a[i]=b[i]=(unsigned char)(1+(i*17+seed)%255); {check} }} }} return 0; }}\n",
        rendered.code
    );

    common::compiler::run_c_with(label, &["-Werror", "-fno-inline"], &source);
}

#[test]
fn optimized_fixtures_compile_and_match_reference_execution() {
    let mut recognized = 0;
    let mut missed = 0;
    let mut report =
        String::from("# Recognition requires one call covering the complete source operation.\n");
    for architecture in ["x86_64", "aarch64"] {
        for compiler in ["clang", "gcc"] {
            for level in [2, 3] {
                // One level shows what declared types add.
                for suffix in if level == 2 {
                    &["", ".debug"][..]
                } else {
                    &[""]
                } {
                    let label = format!("{architecture}.{compiler}.O{level}{suffix}");
                    let path =
                        common::root().join(format!("tests/data/inline_functions/{label}.elf"));
                    let mut binary = Binary::open(&path).unwrap();
                    for name in FUNCTIONS {
                        let address = binary.find_address(name).unwrap();
                        let rendered = binary
                            .decompile_with_dependencies(address, None, None)
                            .unwrap();
                        let expected = match *name {
                            "fill13" | "zero13" => Some(("memset", Some(13))),
                            "fill24" => Some(("memset", Some(24))),
                            "copy24" => Some(("memmove", Some(24))),
                            "move16" => Some(("memmove", Some(16))),
                            "length" => Some(("strlen", None)),
                            _ => None,
                        };
                        let found: Vec<_> = rendered
                            .inline_functions
                            .iter()
                            .map(|call| (call.function.as_str(), call.bytes))
                            .collect();
                        match expected {
                            Some(expected) if found.contains(&expected) => recognized += 1,
                            Some(_) => missed += 1,
                            None => assert!(found.is_empty(), "{label} {name}: {found:?}"),
                        }
                        execute(name, &rendered, &label, &binary);
                        report.push_str(&format!(
                            "{label} {name}: {}\n",
                            serde_json::to_string(&rendered.inline_functions).unwrap()
                        ));
                    }
                }
            }
        }
    }
    report.push_str(&format!("recognized={recognized} missed={missed}\n"));
    assert!(
        common::check_expected(
            &common::root().join("tests/golden/inline_functions.txt"),
            &report
        )
        .is_none(),
        "{report}"
    );
}

/// A function the compiler also inlined keeps its type and parameters on the
/// abstract instance its out-of-line copy refers to, and a member function defined
/// outside its class keeps them on the declaration: both still declare what the
/// function returns.
#[test]
fn definitions_take_their_signature_from_their_origin() {
    for (language, source, function, signature) in [
        (
            "-xc",
            "int table[4];\nint get(int k) { return table[k & 3] + 1; }\n\
             int main(int argc, char **argv) { return get(argc); }\n",
            "get",
            "int get(int k) {",
        ),
        (
            "-xc++",
            "struct C { int v; int get(int k); };\nint C::get(int k) { return v + k; }\n\
             int use(C *c) { return c->get(3); }\n",
            "C::get(int)",
            "int C__get(struct C *this, int k) {",
        ),
    ] {
        let Some(mut binary) = common::compiler::object(
            "definitions-take-their",
            &["--target=x86_64-linux-gnu", "-O2", "-g", language],
            source,
        ) else {
            continue;
        };
        let address = binary.find(function).unwrap().addr;
        let code = binary.decompile(address, None, None).unwrap();
        assert!(code.contains(signature), "{function}:\n{code}");
        assert!(code.contains("return "), "{function}:\n{code}");
    }
}
