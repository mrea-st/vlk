use std::collections::{BTreeMap, BTreeSet};
use std::time::Instant;

use serde_json::{Value, json};

use crate::deadline::passed;
use crate::error::Result;
use crate::service::Binary;

pub(crate) fn detect(binary: &mut Binary, deadline: Option<Instant>) -> Result<Value> {
    let data = crate::tables::data(binary.image(), deadline)?;
    let immediates = super::constants::all(binary.image(), deadline)?;
    let index = binary.navigation(deadline)?;
    let mut matches = Vec::new();
    for matched in data {
        let functions: BTreeSet<_> = index
            .xrefs
            .iter()
            .filter(|xref| {
                xref.target >= matched.address && xref.target - matched.address < matched.size
            })
            .map(|xref| crate::addr::format(xref.function))
            .collect();
        matches.push(json!({ "name": matched.name, "addr": crate::addr::format(matched.address), "size": matched.size, "section": matched.section, "byteOrder": matched.order, "kind": "data", "functions": functions }));
    }
    let mut by_function = BTreeMap::<u64, BTreeMap<u64, u64>>::new();
    for immediate in immediates {
        if let Some(function) = immediate.function {
            by_function
                .entry(function)
                .or_default()
                .entry(immediate.value)
                .or_insert(immediate.instruction);
        }
    }
    for pattern in crate::tables::patterns() {
        if !pattern.immediates || pattern.order != "little" {
            continue;
        }
        for (function, values) in &by_function {
            if !pattern.words.iter().all(|word| values.contains_key(word)) {
                continue;
            }
            let address = pattern
                .words
                .iter()
                .filter_map(|word| values.get(word))
                .min()
                .copied()
                .expect("a nonempty matched immediate group");
            matches.push(json!({ "name": pattern.name, "addr": crate::addr::format(address), "size": pattern.bytes.len(), "section": Value::Null, "byteOrder": Value::Null, "kind": "immediates", "functions": [crate::addr::format(*function)] }));
        }
    }
    passed(deadline)?;
    Ok(json!({ "matches": matches, "failures": index.failures }))
}
