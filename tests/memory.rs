use crate::common;

use serde_json::{Value, json};
use vlk::service::Binary;

const ARCHITECTURES: &[&str] = &["x86_64", "i386", "aarch64", "arm", "thumb", "aarch64_be"];

fn script(code: &str) -> Value {
    serde_json::from_str(&common::script(code)).expect("a JSON script result")
}

#[test]
fn bytes_values_and_constants_are_found_on_each_architecture() {
    for arch in ARCHITECTURES {
        let path = common::root().join(format!("tests/data/byte_search/{arch}.elf"));
        let open = format!("const b=vlk.open({path:?});");
        let count = |search: &str| {
            script(&format!("{open} b.search({search}).matches"))
                .as_array()
                .unwrap()
                .len()
        };
        assert_eq!(count("'48 8b ?? 24'"), 1, "{arch}");
        assert_eq!(count("'00 00', {section: '.bss'}"), 15, "{arch}");
        assert_eq!(
            script(&format!(
                "{open} [b.readMemory('zero_values','u32',{{count:4}}).values, \
                 b.readMemory('large_integer','u64').values]"
            )),
            json!([[0, 0, 0, 0], ["0xfedcba9876543210"]]),
            "{arch}"
        );
        let expected = script(&format!("{open} b.detectConstants()"));
        let matches = expected["matches"].as_array().unwrap();
        for name in [
            "aes_sbox",
            "sha256_round_constants",
            "crc32_table",
            "base64_alphabet",
            "deflate_length_bases",
        ] {
            let matched = matches
                .iter()
                .find(|value| value["name"] == name && value["kind"] == "data")
                .unwrap();
            assert_eq!(
                matched["byteOrder"],
                if matches!(name, "aes_sbox" | "base64_alphabet") {
                    "bytes"
                } else if *arch == "aarch64_be" {
                    "big"
                } else {
                    "little"
                }
            );
            assert!(
                !matched["functions"].as_array().unwrap().is_empty(),
                "{arch}: {matched}"
            );
        }
        assert!(
            matches
                .iter()
                .any(|value| value["name"] == "tea_delta" && value["kind"] == "immediates"),
            "{arch}: {expected}"
        );
    }
}

#[test]
fn text_integers_structs_arrays_and_global_names_are_visible() {
    for arch in ARCHITECTURES {
        let path = common::root().join(format!("tests/data/byte_search/{arch}.elf"));
        let prefix = format!("const b=vlk.open({path:?}); ");
        let result = script(&format!(
            "{prefix} ({{ascii:b.search('byte search example',{{encoding:'ascii'}}), wide:b.search('byte😀',{{encoding:'utf16'}}), integer:b.search('0xfedcba9876543210',{{encoding:'integer',width:8}}), text:b.readMemory('greeting','cstring'), wideText:b.readMemory('wide_greeting','utf16'), floats:[b.readMemory('single_value','f32').values[0],b.readMemory('double_value','f64').values[0]], pointer:b.readMemory('text_pointer','pointer')}})"
        ));
        for key in ["ascii", "wide", "integer"] {
            assert_eq!(
                result[key]["matches"].as_array().unwrap().len(),
                1,
                "{arch}: {result}"
            );
        }
        assert_eq!(result["text"]["values"], json!(["byte search example"]));
        assert_eq!(result["wideText"]["values"], json!(["byte😀"]));
        assert_eq!(result["floats"], json!([1.5, -2.5]));
        assert_eq!(
            result["pointer"]["bytes"],
            if matches!(*arch, "i386" | "arm" | "thumb") {
                4
            } else {
                8
            }
        );
        let structure = script(&format!(
            "{prefix} b.readMemory('text_pointer','struct sample *').values"
        ));
        assert_eq!(structure, result["pointer"]["values"], "{arch}");
        let result = script(&format!("{prefix} b.readMemory('record','struct sample')"));
        assert_eq!(
            result["values"],
            json!([{"tag":7,"value":-1234,"words":[0x12345678,9,10]}]),
            "{arch}"
        );
        let mut binary = Binary::open(&path).unwrap();
        let address = binary.find("table_byte").unwrap().addr;
        let code = binary.decompile(address, None).unwrap();
        assert!(code.contains("aes_sbox"), "{arch}: {code}");
        assert!(!code.contains("substitution"), "{arch}: {code}");
    }
}

#[test]
fn a_search_keeps_to_its_range_and_failures_leave_the_binary_usable() {
    let path = common::root().join("tests/data/byte_search/x86_64.elf");
    let binary = Binary::open(&path).unwrap();
    let address = binary.find_address("wildcard_bytes").unwrap();
    let start = vlk::addr::format(address);
    let end = vlk::addr::format(address + 4);
    let short = vlk::addr::format(address + 3);
    let section = binary.image().section_at(address).unwrap().name.clone();
    let open = format!("const b=vlk.open({path:?});");
    assert_eq!(
        script(&format!(
            "{open} [{end:?}, {short:?}].map(end => \
             b.search('48 8b ?? 24',{{start:{start:?},end,section:{section:?}}}).matches.length)"
        )),
        json!([1, 0])
    );
    let result = script(&format!(
        "{open} const errors=[]; for(const run of [()=>b.search('xx'),()=>b.search('256',{{encoding:'integer',width:1}}),()=>b.readMemory('0xffffffffffffffff','u64'),()=>b.readMemory('record','missing'),()=>b.readMemory('record','u64',{{count:100000}})]) {{try{{run()}}catch(e){{errors.push(e.message)}}}} ({{errors,ok:b.readMemory('large_integer','u64').values}})"
    ));
    assert_eq!(result["errors"].as_array().unwrap().len(), 5);
    assert_eq!(result["ok"], json!(["0xfedcba9876543210"]));
}

#[test]
fn detected_names_compile_and_preserve_every_table_element() {
    let path = common::root().join("tests/data/byte_search/aarch64.elf");
    let mut binary = Binary::open(&path).unwrap();
    let address = binary.find("table_byte").unwrap().addr;
    let code = binary.decompile(address, None).unwrap();
    // The table is defined with the function, as far as the index reaches.
    assert!(
        code.contains("static const unsigned char aes_sbox[256] = {"),
        "{code}"
    );
    let directory = common::scratch("memory");
    let original = directory.join("original.o");
    let compiled = common::compiler::run(
        common::compiler::native()
            .args(["-O1", "-Dtable_byte=original_table_byte", "-c"])
            .arg(common::root().join("tests/cases/memory/values.c"))
            .arg("-o")
            .arg(&original),
        None,
    );
    assert!(compiled.status.success(), "{compiled:?}");
    common::compiler::run_c_with(
        "memory-table",
        &[original.to_str().unwrap()],
        &format!(
            "{code}\nunsigned original_table_byte(unsigned);\nint main(void) {{ for(unsigned i=0;i<1024;i++) if(table_byte(i)!=original_table_byte(i)) return 1; return 0; }}\n"
        ),
    );
}

#[test]
fn global_annotations_override_detected_table_names() {
    let path = common::root().join("tests/data/byte_search/aarch64.elf");
    let directory = common::scratch("memory-project");
    let project = directory.join("project.json");
    let code = format!(
        "const b=vlk.open({path:?},{{project:{project:?}}}); const address=b.search('63 7c 77 7b').matches[0].addr; b.projectSet({{target:{{kind:'global',address}},name:'lookup_bytes'}}); b.getFunction('table_byte').decompile()"
    );
    let printed = common::script(&code);
    assert!(printed.contains("lookup_bytes"), "{printed}");
    assert!(!printed.contains("aes_sbox"), "{printed}");
}

#[test]
fn pe_virtual_tails_are_zero_without_reading_the_next_file_region() {
    use object::{Object as _, ObjectSection as _};
    let path = common::root().join("tests/data/byte_search/section_tail.dll");
    let bytes = std::fs::read(&path).unwrap();
    let file = object::File::parse(bytes.as_slice()).unwrap();
    let section = file.section_by_name(".data").unwrap();
    let (file_offset, file_size) = section.file_range().unwrap();
    assert!(section.size() > file_size + 16);
    let next = usize::try_from(file_offset + file_size).unwrap();
    assert_eq!(
        bytes[next], 0xa5,
        "the next file region contains different initialized data"
    );
    let start = vlk::addr::format(section.address() + file_size - 2);
    let end = vlk::addr::format(section.address() + file_size + 2);
    let tail = vlk::addr::format(section.address() + file_size);
    assert_eq!(
        script(&format!(
            "const b=vlk.open({path:?}); [b.readMemory({tail:?},'u32',{{count:4}}).values, \
             b.search('00 00 00 00',{{start:{start:?},end:{end:?}}}).matches.length]"
        )),
        json!([[0, 0, 0, 0], 1])
    );
}
