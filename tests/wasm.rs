use crate::common;

use std::collections::BTreeSet;

use vlk::service::Binary;

fn fixtures() -> Vec<std::path::PathBuf> {
    common::fixtures()
        .into_iter()
        .filter(|path| path.starts_with("wasm"))
        .collect()
}

/// The functions with code here, leaving out those the module imports.
fn defined(binary: &Binary) -> Vec<vlk::loader::Function> {
    binary
        .image()
        .functions
        .values()
        .filter(|function| binary.image().section_at(function.addr).is_some())
        .cloned()
        .collect()
}

/// A preview ends at the first instruction after which the code does not
/// go on: a trap, an unconditional branch, a return or a tail call.
#[test]
fn wasm_previews_end_at_the_first_exit() {
    let mut ended_by = std::collections::BTreeMap::<String, usize>::new();
    for fixture in fixtures() {
        let binary = Binary::open(&common::fixtures_dir().join(&fixture)).unwrap();
        for function in defined(&binary) {
            let size = function.size.unwrap();
            let lines =
                vlk::disasm::listing(binary.image(), function.addr, size, usize::MAX, &[]).unwrap();
            let exit = lines.iter().position(|line| {
                matches!(
                    line.instruction.split_whitespace().next(),
                    Some(
                        "unreachable"
                            | "br"
                            | "br_table"
                            | "return"
                            | "return_call"
                            | "return_call_indirect"
                    )
                )
            });
            let Some(exit) = exit else {
                continue;
            };
            let preview = vlk::disasm::preview(binary.image(), function.addr, size, usize::MAX);
            assert_eq!(
                preview.len(),
                exit + 1,
                "{} at {:#x}: {preview:#?}",
                fixture.display(),
                function.addr
            );
            let word = lines[exit].instruction.split_whitespace().next().unwrap();
            *ended_by.entry(word.to_owned()).or_default() += 1;
        }
    }
    assert!(ended_by.contains_key("br_table"), "{ended_by:?}");
}

/// A function takes and returns what its type says, and a call to an
/// import is named after it.
#[test]
fn wasm_signatures_follow_the_function_types() {
    let mut binary = Binary::open(&common::fixtures_dir().join("wasm/memory.O2.wasm")).unwrap();
    let address = binary.find("__wasm_call_ctors").unwrap().addr;
    let code = binary.decompile(address, None, None).unwrap();
    assert!(code.contains("void __wasm_call_ctors(void)"), "{code}");
    let address = binary.find("string_length").unwrap().addr;
    let code = binary.decompile(address, None, None).unwrap();
    assert!(code.contains("strlen(s)"), "{code}");
    let mut binary =
        Binary::open(&common::fixtures_dir().join("wasm/float.O2.stripped.wasm")).unwrap();
    let all: String = defined(&binary)
        .iter()
        .map(|function| binary.decompile(function.addr, None, None).unwrap())
        .collect();
    assert!(all.contains("double "), "{all}");
    assert!(all.contains("float "), "{all}");
}

/// The exports name the functions and globals of a module without a name
/// section.
#[test]
fn wasm_exports_name_functions_and_data() {
    let path = common::fixtures_dir().join("wasm/l4_memory.O2.stripped.wasm");
    let mut binary = Binary::open(&path).unwrap();
    assert!(binary.image().stripped);
    let names: BTreeSet<String> = defined(&binary)
        .into_iter()
        .filter_map(|function| function.name)
        .collect();
    assert!(names.contains("array_sum"), "{names:?}");
    let all: String = defined(&binary)
        .iter()
        .map(|function| binary.decompile(function.addr, None, None).unwrap())
        .collect();
    assert!(all.contains("banner"), "{all}");
    assert!(all.contains("g_counter"), "{all}");
}
