use std::collections::BTreeMap;
use std::time::Instant;

use super::Binary;
use crate::error::Result;
use crate::iocs::{Indicator, Reference};

type Indicators = BTreeMap<(String, String), Indicator>;

pub(super) fn ioc_api_kind(name: &str) -> Option<&'static str> {
    match name {
        "CreateMutexA" | "CreateMutexW" | "OpenMutexA" | "OpenMutexW" | "CreateEventA"
        | "CreateEventW" => Some("mutexEventName"),
        "InternetOpenA" | "InternetOpenW" | "WinHttpOpen" => Some("userAgent"),
        _ => None,
    }
}

fn found<'a>(
    indicators: &'a mut Indicators,
    kind: String,
    value: String,
    source: &str,
) -> &'a mut Indicator {
    let indicator = indicators
        .entry((kind.clone(), value.clone()))
        .or_insert_with(|| Indicator {
            kind,
            value,
            sources: Vec::new(),
            references: Vec::new(),
        });
    indicator.sources.push(source.to_owned());
    indicator
}

impl Binary {
    /// Classifies indicators in static strings and, with `decode`, in text recovered by
    /// bounded emulation.
    pub fn iocs(&mut self, decode: bool, deadline: Option<Instant>) -> Result<Vec<Indicator>> {
        let mut indicators = Indicators::new();
        self.static_string_indicators(&mut indicators, deadline)?;
        if decode {
            self.decoded_string_indicators(&mut indicators, deadline)?;
        }
        self.crypto_constant_indicators(&mut indicators, deadline)?;
        let mut result: Vec<_> = indicators.into_values().collect();
        for indicator in &mut result {
            indicator.sources.sort();
            indicator.sources.dedup();
            indicator.references.sort();
            indicator.references.dedup();
        }
        result.sort();
        Ok(result)
    }

    fn static_string_indicators(
        &mut self,
        indicators: &mut Indicators,
        deadline: Option<Instant>,
    ) -> Result<()> {
        self.navigation(deadline)?;
        let (index, _) = self.built_navigation();
        let literals = index.strings().iter();
        for literal in literals.filter(|literal| self.image().in_scope(literal.addr)) {
            for (kind, value) in crate::iocs::classify(&literal.text) {
                let indicator = found(indicators, kind, value, "staticString");
                for xref in index.references(literal) {
                    indicator.references.push(Reference {
                        function: xref.function,
                        address: xref.block,
                    });
                }
            }
        }
        Ok(())
    }

    /// A string passed to a call that names a mutex, an event or a user agent is an
    /// indicator of that kind whatever its text.
    fn decoded_string_indicators(
        &mut self,
        indicators: &mut Indicators,
        deadline: Option<Instant>,
    ) -> Result<()> {
        let decoded = self.decoded_strings(deadline)?;
        for string in decoded {
            let target_name = string.target.and_then(|target| self.imported_name(target));
            let mut classified = crate::iocs::classify(&string.text);
            if let Some(kind) = target_name.and_then(ioc_api_kind) {
                classified.push((kind.to_owned(), string.text.clone()));
            }
            for (kind, value) in classified {
                found(indicators, kind, value, "decodedString")
                    .references
                    .push(Reference {
                        function: string.function,
                        address: string.site,
                    });
            }
        }
        Ok(())
    }

    fn crypto_constant_indicators(
        &mut self,
        indicators: &mut Indicators,
        deadline: Option<Instant>,
    ) -> Result<()> {
        for matched in crate::xrefs::tables::detect(self, deadline)?.matches {
            let lower = matched.name.to_ascii_lowercase();
            if !["aes", "md5", "sha1", "sha256", "sha512", "chacha", "salsa"]
                .iter()
                .any(|part| lower.contains(part))
            {
                continue;
            }
            let kind = "cryptoConstant".to_owned();
            let indicator = found(indicators, kind, matched.name, "staticConstant");
            if matched.section.is_none() {
                let uses = matched.functions.iter().map(|&function| Reference {
                    function,
                    address: matched.addr,
                });
                indicator.references.extend(uses);
                continue;
            }
            let range = matched.addr..matched.addr.saturating_add(matched.size);
            let (index, _) = self.built_navigation();
            indicator
                .references
                .extend(index.into(range).map(|xref| Reference {
                    function: xref.function,
                    address: xref.block,
                }));
        }
        Ok(())
    }
}
