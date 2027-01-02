//! The project file of a binary as text.

use vlk::error::Result;
use vlk::service::Binary;

pub(crate) fn set(binary: &mut Binary, text: &str) -> Result<bool> {
    let was_shared = binary.is_shared();
    binary.import_project(vlk::project::read(text.as_bytes())?)?;
    Ok(binary.is_shared() || !was_shared)
}

pub(crate) fn text(binary: &mut Binary) -> Result<String> {
    vlk::project::text(&binary.export_project()?)
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::{Value, json};

    fn opened() -> Binary {
        let path = concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../../tests/fixtures/library_types_gcc"
        );
        let bytes = std::fs::read(path).unwrap();
        Binary::from_bytes("library_types_gcc", bytes, &Default::default()).unwrap()
    }

    #[test]
    fn a_variable_is_named_by_the_target_its_function_gives() {
        const ADDRESS: u64 = 0x1450;
        let mut binary = opened();
        binary.share(None).unwrap();
        let body = crate::body::of(&mut binary, ADDRESS).unwrap();
        let mut project: Value = serde_json::from_str(&text(&mut binary).unwrap()).unwrap();
        let named = json!({ "target": body["variables"]["v4"], "name": "given_here" });
        project["annotations"].as_array_mut().unwrap().push(named);
        assert!(set(&mut binary, &project.to_string()).unwrap());
        let code = binary.decompile(ADDRESS, None).unwrap();
        assert!(code.contains("given_here"), "{code}");

        let saved = text(&mut binary).unwrap();
        let mut again = opened();
        assert!(set(&mut again, &saved).unwrap());
        assert_eq!(text(&mut again).unwrap(), saved);
        assert_eq!(again.decompile(ADDRESS, None).unwrap(), code);
    }

    #[test]
    fn a_structure_and_its_members_are_named_by_the_targets_of_their_words() {
        const ADDRESS: u64 = 0x201240;
        let path = concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../../tests/fixtures/metrics/structs.x86_64.O0.stripped.elf"
        );
        let bytes = std::fs::read(path).unwrap();
        let mut binary = Binary::from_bytes("structs", bytes, &Default::default()).unwrap();
        let words = |body: &Value| -> Vec<Value> {
            let lines = body["lines"].as_array().unwrap().iter();
            let tokens = lines.flat_map(|line| line[2].as_array().unwrap());
            tokens.cloned().collect()
        };
        let body = crate::body::of(&mut binary, ADDRESS).unwrap();
        let tag = "struct S_201240_a0";
        assert!(words(&body).contains(&json!(["t", "S_201240_a0", tag])));
        assert!(words(&body).contains(&json!(["v", "f_8", "S_201240_a0.f_8"])));
        assert_eq!(body["users"][tag], json!(["0x201240"]));

        let mut project: Value = serde_json::from_str(&text(&mut binary).unwrap()).unwrap();
        project["annotations"] = json!([
            { "target": body["structures"][tag], "name": "rectangle" },
            { "target": body["members"]["S_201240_a0.f_8"], "name": "right" },
        ]);
        set(&mut binary, &project.to_string()).unwrap();
        let named = crate::body::of(&mut binary, ADDRESS).unwrap();
        assert_eq!(
            named["structures"]["struct rectangle"],
            body["structures"][tag]
        );
        let right = json!(["v", "right", "rectangle.right"]);
        let places = words(&named).into_iter().filter(|word| *word == right);
        assert_eq!(places.count(), 2);
        assert_eq!(
            named["members"]["rectangle.right"],
            body["members"]["S_201240_a0.f_8"]
        );
    }

    #[test]
    fn a_type_that_a_function_does_not_follow_is_told_with_its_target() {
        const ADDRESS: u64 = 0x1450;
        let mut binary = opened();
        let plain = crate::body::of(&mut binary, ADDRESS).unwrap();
        assert_eq!(plain["unapplied"], json!([]));
        let mut project: Value = serde_json::from_str(&text(&mut binary).unwrap()).unwrap();
        let target = &plain["variables"]["v4"];
        project["annotations"] = json!([{ "target": target, "c_type": "float", "name": "given" }]);
        set(&mut binary, &project.to_string()).unwrap();
        let body = crate::body::of(&mut binary, ADDRESS).unwrap();
        let code = binary.decompile(ADDRESS, None).unwrap();
        let [told] = body["unapplied"].as_array().unwrap().as_slice() else {
            panic!("{body}");
        };
        assert_eq!(told[0], *target);
        let sentence = told[1].as_str().unwrap();
        assert!(
            sentence.starts_with("`float` is not applied: "),
            "{sentence}"
        );
        assert!(code.contains(&format!("/* {sentence} */")), "{code}");
        assert!(code.contains("given"), "{code}");
    }

    #[test]
    fn a_project_is_refused_as_a_whole_and_tells_what_is_found_again() {
        let mut binary = opened();
        binary.share(None).unwrap();
        let before = text(&mut binary).unwrap();
        let with = |annotation: Value| {
            let mut project: Value = serde_json::from_str(&before).unwrap();
            project["annotations"]
                .as_array_mut()
                .unwrap()
                .push(annotation);
            project.to_string()
        };
        let function = json!({ "kind": "function", "address": "0x1450" });
        let bad = with(json!({ "target": function, "name": "no name" }));
        for refused in ["{", &bad, &before.replace("sha256\": \"", "sha256\": \"0")] {
            set(&mut binary, refused).unwrap_err();
            assert_eq!(text(&mut binary).unwrap(), before);
            assert!(binary.is_shared());
        }
        let code = json!({ "kind": "classification", "address": "0x1450" });
        assert!(
            !set(
                &mut binary,
                &with(json!({ "target": code, "text": "data" }))
            )
            .unwrap()
        );
    }
}
