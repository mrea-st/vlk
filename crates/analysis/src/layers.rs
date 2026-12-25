use std::fs;
use std::path::Path;

/// Each layer uses only itself and those before it.
const LAYERS: [&str; 7] = [
    "observer",
    "conventions",
    "lift",
    "ssa",
    "types",
    "passes",
    "analysis",
];

/// Adds each line of the code under `path`, without its tests, that names a later layer.
fn upward(path: &Path, layer: usize, found: &mut Vec<String>) {
    let name = path.file_stem().unwrap().to_str().unwrap();
    if name.ends_with("tests") || ["testing", "hardware"].contains(&name) {
        return;
    }
    if path.is_dir() {
        for entry in fs::read_dir(path).unwrap() {
            upward(&entry.unwrap().path(), layer, found);
        }
        return;
    }
    let source = fs::read_to_string(path).unwrap();
    let code = source.split("#[cfg(test)]\nmod tests {").next().unwrap();
    for (line, text) in code.lines().enumerate() {
        let later = |name: &&str| {
            [";", "::"]
                .iter()
                .any(|end| text.contains(&format!("crate::{name}{end}")))
        };
        if LAYERS[layer + 1..].iter().any(later) {
            found.push(format!("{}:{}: {text}", path.display(), line + 1));
        }
    }
}

#[test]
fn each_layer_uses_only_those_before_it() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("src");
    let mut found = Vec::new();
    for (layer, name) in LAYERS.iter().enumerate() {
        let file = root.join(name).with_extension("rs");
        let path = if file.exists() { file } else { root.join(name) };
        upward(&path, layer, &mut found);
    }
    assert!(found.is_empty(), "{}", found.join("\n"));
}
