use std::collections::{BTreeMap, BTreeSet};
use std::time::Instant;

use serde::Serialize;

use crate::deadline::passed;
use crate::error::Result;
use crate::service::Binary;

/// Where the binary holds the constants of a known algorithm.
#[derive(Debug, Clone, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct DetectedConstant {
    #[serde(serialize_with = "crate::addr::serialize")]
    pub addr: u64,
    /// The byte order of data; none for numbers in code.
    pub byte_order: Option<&'static str>,
    #[serde(serialize_with = "addresses")]
    pub functions: BTreeSet<u64>,
    /// `data` or `immediates`.
    pub kind: &'static str,
    pub name: String,
    pub section: Option<String>,
    pub size: u64,
}

#[derive(Debug, Clone, Serialize)]
pub struct DetectedConstants {
    pub failures: Vec<super::Failure>,
    pub matches: Vec<DetectedConstant>,
}

fn addresses<S: serde::Serializer>(
    addresses: &BTreeSet<u64>,
    serializer: S,
) -> std::result::Result<S::Ok, S::Error> {
    serializer.collect_seq(addresses.iter().map(|addr| crate::addr::format(*addr)))
}

pub(crate) fn detect(binary: &mut Binary, deadline: Option<Instant>) -> Result<DetectedConstants> {
    binary.navigation(deadline)?;
    let (index, _) = binary.built_navigation();
    let image = binary.image();
    let data = crate::tables::data(image, deadline)?;
    let mut matches = Vec::new();
    for matched in data
        .into_iter()
        .filter(|matched| image.in_scope(matched.address))
    {
        let range = matched.address..matched.address.saturating_add(matched.size);
        matches.push(DetectedConstant {
            addr: matched.address,
            byte_order: Some(matched.order),
            functions: index.into(range).map(|xref| xref.function).collect(),
            kind: "data",
            name: matched.name.to_owned(),
            section: Some(matched.section.to_owned()),
            size: matched.size,
        });
    }
    let mut by_function = BTreeMap::<u64, BTreeMap<u64, u64>>::new();
    let constants = index.constants.iter();
    for constant in constants.filter(|constant| image.in_scope(constant.function)) {
        by_function
            .entry(constant.function)
            .or_default()
            .entry(constant.value)
            .or_insert(constant.instruction);
    }
    for pattern in crate::tables::patterns() {
        if !pattern.immediates || pattern.order != "little" {
            continue;
        }
        for (function, values) in &by_function {
            let uses: Option<Vec<u64>> = pattern
                .words
                .iter()
                .map(|word| values.get(word).copied())
                .collect();
            let Some(addr) = uses.and_then(|uses| uses.into_iter().min()) else {
                continue;
            };
            matches.push(DetectedConstant {
                addr,
                byte_order: None,
                functions: BTreeSet::from([*function]),
                kind: "immediates",
                name: pattern.name.to_owned(),
                section: None,
                size: pattern.bytes.len() as u64,
            });
        }
    }
    passed(deadline)?;
    Ok(DetectedConstants {
        failures: index.failures.clone(),
        matches,
    })
}
