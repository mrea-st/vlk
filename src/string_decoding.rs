//! Strings recovered from bounded execution with known inputs.

use std::time::Instant;

use serde::Serialize;

use crate::eval::emulation::DecodedString;
use crate::program::Program;

/// A scalar string or integer found in a decoded configuration buffer.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
#[serde(untagged)]
pub enum ConfigurationValue {
    String(String),
    Integer(i64),
}

/// A field extracted from a decoded configuration buffer.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct ConfigurationField {
    /// Field name or flattened JSON path.
    pub name: String,
    pub value: ConfigurationValue,
}

/// A decoded buffer recognized as a configuration document.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct DecodedConfiguration {
    /// Address of the decoded buffer in the emulated address space.
    #[serde(serialize_with = "crate::addr::serialize")]
    pub addr: u64,
    #[serde(serialize_with = "crate::addr::serialize")]
    pub function: u64,
    /// Instruction at the decoder call or subsequent string use.
    #[serde(serialize_with = "crate::addr::serialize")]
    pub site: u64,
    #[serde(serialize_with = "crate::addr::serialize")]
    pub decoder: u64,
    /// Loaded decoder name, when available.
    pub decoder_name: Option<String>,
    /// Constant key argument, when available.
    pub key: Option<u64>,
    pub text: String,
    /// Parsing operations that consumed bytes from the buffer.
    pub evidence: Vec<String>,
    /// Configuration fields in source order.
    pub fields: Vec<ConfigurationField>,
}

pub(crate) fn recover(
    program: &Program,
    function: u64,
    deadline: Option<Instant>,
) -> crate::error::Result<Vec<DecodedString>> {
    crate::eval::emulation::recover_strings(program, function, deadline)
}

/// Extracts flat fields from decoded buffers that are also used as configuration data.
#[must_use]
pub fn configurations(strings: &[DecodedString]) -> Vec<DecodedConfiguration> {
    let mut configurations = Vec::new();
    for string in strings {
        if string.evidence.is_empty() {
            continue;
        }
        let Some(fields) = configuration_fields(&string.text) else {
            continue;
        };
        configurations.push(DecodedConfiguration {
            addr: string.addr,
            function: string.function,
            site: string.site,
            decoder: string.decoder,
            decoder_name: string.decoder_name.clone(),
            key: string.key,
            text: string.text.clone(),
            evidence: string.evidence.clone(),
            fields,
        });
    }
    configurations
}

fn configuration_fields(text: &str) -> Option<Vec<ConfigurationField>> {
    let mut fields = Vec::new();
    if let Ok(value) = serde_json::from_str::<serde_json::Value>(text) {
        collect_json_fields(&value, "", &mut fields);
    }
    if fields.len() < 2 {
        fields.clear();
        for part in text.split(['&', ';', '\n', ',']) {
            let part = part.trim().trim_matches(['{', '}', '[', ']']);
            let Some((name, value)) = part.split_once(['=', ':']) else {
                continue;
            };
            let name = name.trim().trim_matches(['"', '\'']);
            let value = value.trim().trim_matches(['"', '\'']);
            if name.is_empty() || value.is_empty() {
                continue;
            }
            let value = parse_configuration_value(value);
            fields.push(ConfigurationField {
                name: name.to_owned(),
                value,
            });
        }
    }
    (fields.len() >= 2).then_some(fields)
}

fn collect_json_fields(
    value: &serde_json::Value,
    prefix: &str,
    fields: &mut Vec<ConfigurationField>,
) {
    match value {
        serde_json::Value::Object(object) => {
            for (name, value) in object {
                let path = if prefix.is_empty() {
                    name.clone()
                } else {
                    format!("{prefix}.{name}")
                };
                collect_json_fields(value, &path, fields);
            }
        }
        serde_json::Value::Array(values) => {
            for (index, value) in values.iter().enumerate() {
                let path = format!("{prefix}[{index}]");
                collect_json_fields(value, &path, fields);
            }
        }
        serde_json::Value::String(value) => fields.push(ConfigurationField {
            name: prefix.to_owned(),
            value: ConfigurationValue::String(value.clone()),
        }),
        serde_json::Value::Number(value) => {
            if let Some(value) = value.as_i64() {
                fields.push(ConfigurationField {
                    name: prefix.to_owned(),
                    value: ConfigurationValue::Integer(value),
                });
            }
        }
        _ => {}
    }
}

fn parse_configuration_value(value: &str) -> ConfigurationValue {
    let parsed = value
        .strip_prefix("0x")
        .and_then(|digits| i64::from_str_radix(digits, 16).ok())
        .or_else(|| value.parse::<i64>().ok());
    match parsed {
        Some(value) => ConfigurationValue::Integer(value),
        None => ConfigurationValue::String(value.to_owned()),
    }
}

pub(crate) fn comment(string: &DecodedString) -> String {
    let mut escaped = String::new();
    for character in string.text.chars() {
        match character {
            '\\' => escaped.push_str("\\\\"),
            '"' => escaped.push_str("\\\""),
            '/' => escaped.push_str("\\057"),
            _ if character.is_control() => {
                escaped.push_str(&vlk_base::text::visible(&character.to_string()));
            }
            _ => escaped.push(character),
        }
    }
    format!("decoded at 0x{:x}: \"{escaped}\"", string.site)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn configurations_extract_json_and_delimited_scalar_fields() {
        let decoded = |text: &str| DecodedString {
            addr: 1,
            function: 2,
            site: 3,
            decoder: 4,
            decoder_name: Some("decode".to_owned()),
            key: Some(93),
            stack: false,
            encoding: "utf8",
            text: text.to_owned(),
            evidence: vec!["test".to_owned()],
            target: None,
        };
        let mut unconsumed = decoded("host=example.test;port=443");
        unconsumed.evidence.clear();
        let results = configurations(&[
            decoded(r#"{"host":"example.test","port":443}"#),
            decoded("host=example.test;port=443;mode=fast"),
            unconsumed,
            decoded("ordinary decoded string"),
        ]);
        assert_eq!(results.len(), 2);
        assert_eq!(results[0].evidence, ["test"]);
        assert_eq!(results[0].key, Some(93));
        assert_eq!(results[0].fields.len(), 2);
        assert_eq!(results[0].fields[0].name, "host");
        assert_eq!(results[0].fields[1].value, ConfigurationValue::Integer(443));
        assert_eq!(
            results[1].fields[0].value,
            ConfigurationValue::String("example.test".to_owned())
        );
        assert_eq!(results[1].fields[1].value, ConfigurationValue::Integer(443));
    }
}
