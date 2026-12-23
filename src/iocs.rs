use std::collections::BTreeMap;

use serde::Serialize;

#[derive(Clone, Debug, Serialize, PartialEq, Eq, PartialOrd, Ord)]
#[serde(rename_all = "camelCase")]
pub struct Reference {
    #[serde(serialize_with = "crate::addr::serialize")]
    pub function: u64,
    #[serde(serialize_with = "crate::addr::serialize")]
    pub address: u64,
}

#[derive(Clone, Debug, Serialize, PartialEq, Eq, PartialOrd, Ord)]
#[serde(rename_all = "camelCase")]
pub struct Indicator {
    pub kind: String,
    pub value: String,
    pub sources: Vec<String>,
    pub references: Vec<Reference>,
}

/// Classifies supported indicators in a string. IPv4-looking version text beginning with `v`
/// is excluded; a dotted numeric string without that prefix is treated as an address.
#[must_use]
pub fn classify(text: &str) -> Vec<(String, String)> {
    let mut results = BTreeMap::<(String, String), ()>::new();
    let whole = classify_one(text);
    // A part of either is not one of its own.
    let complete: Vec<String> = whole
        .iter()
        .map(|(kind, _)| kind.clone())
        .filter(|kind| kind == "registryKey" || kind == "userAgent")
        .collect();
    for (kind, value) in whole {
        results.insert((kind, value), ());
    }
    for token in
        text.split(|c: char| c.is_whitespace() || c == '"' || c == '\'' || c == '(' || c == ')')
    {
        for (kind, value) in classify_one(token) {
            if !complete.contains(&kind) {
                results.insert((kind, value), ());
            }
        }
    }
    results.into_keys().collect()
}

fn classify_one(text: &str) -> Vec<(String, String)> {
    let mut found = BTreeMap::<(String, String), ()>::new();
    let trimmed = text.trim_matches(|c: char| !c.is_alphanumeric() && !"./:@%[]_-\\".contains(c));
    let lower = trimmed.to_ascii_lowercase();
    let mut add = |kind: &str, value: &str| {
        if !value.is_empty() {
            found.insert((kind.to_owned(), value.to_owned()), ());
        }
    };

    // Taken from the text itself: a query may end with a character that is trimmed.
    if let Some(url) = first_url(text) {
        add("url", url);
        let (_, rest) = url.split_once("//").expect("a URL has an authority");
        let authority = rest.split(['/', '?', '#']).next().unwrap_or(rest);
        let host = authority
            .rsplit_once('@')
            .map_or(authority, |(_, host)| host);
        add_domain(host.split(':').next().unwrap_or(host), &mut add);
    }
    if let Ok(address) = trimmed.parse::<std::net::IpAddr>() {
        add("ip", &address.to_string());
    }
    if let Some(at) = trimmed.find('@') {
        let (local, domain) = trimmed.split_at(at);
        let domain = &domain[1..];
        if !local.is_empty()
            && local
                .chars()
                .all(|c| c.is_ascii_alphanumeric() || "._%+-".contains(c))
            && valid_domain(domain)
        {
            add("email", trimmed);
        }
    }
    if let Some(at) = lower.find("hklm\\").or_else(|| lower.find("hkey_")) {
        add("registryKey", registry_key(trimmed, at));
    }
    if trimmed.starts_with("\\\\")
        || (trimmed.len() > 2
            && trimmed.as_bytes().get(1) == Some(&b':')
            && trimmed
                .as_bytes()
                .get(2)
                .is_some_and(|b| *b == b'\\' || *b == b'/'))
    {
        add("windowsPath", trimmed);
    } else if trimmed.starts_with('/') && trimmed.len() > 1 {
        add("posixPath", trimmed);
    }
    if trimmed.starts_with("Mozilla/") {
        add("userAgent", text.trim());
    }
    add_domain(trimmed.strip_prefix("www.").unwrap_or(trimmed), &mut add);
    found.into_keys().collect()
}

/// The first URL in `text` of a scheme that is an indicator, without the punctuation of a
/// sentence after it.
fn first_url(text: &str) -> Option<&str> {
    let lower = text.to_ascii_lowercase();
    let start = ["http://", "https://", "ftp://", "ws://", "wss://"]
        .iter()
        .flat_map(|scheme| lower.match_indices(scheme))
        .map(|(at, _)| at)
        .filter(|at| {
            // Otherwise it is the end of another scheme.
            !lower[..*at].ends_with(|c: char| c.is_ascii_alphanumeric() || "+-.".contains(c))
        })
        .min()?;
    let url = &text[start..];
    let end = url
        .find(|c: char| c.is_whitespace() || "\"'<>".contains(c))
        .unwrap_or(url.len());
    Some(url[..end].trim_end_matches([')', ',', ';', '.']))
}

/// The registry key at `at`. The names in it may hold spaces: a text that begins with a key
/// is the key up to an option of a command, and one inside a text ends at the first space
/// no further name follows.
fn registry_key(text: &str, at: usize) -> &str {
    let key = &text[at..];
    let key = &key[..key
        .find(|c: char| c.is_control() || c == '"' || c == '\'')
        .unwrap_or(key.len())];
    let key = &key[..key.find(" /").unwrap_or(key.len())];
    let key = if at == 0 {
        key
    } else {
        let last = key.rfind('\\').unwrap_or(0);
        let end = key[last..].find(char::is_whitespace);
        &key[..end.map_or(key.len(), |end| last + end)]
    };
    key.trim_end_matches(|c: char| c == ';' || c.is_whitespace())
}

fn add_domain(host: &str, add: &mut impl FnMut(&str, &str)) {
    let host = host.trim_end_matches('.');
    if valid_domain(host) {
        add("domain", host);
    }
}

fn valid_domain(host: &str) -> bool {
    let parts: Vec<_> = host.split('.').collect();
    let tld = parts.last().unwrap_or(&"").to_ascii_lowercase();
    const TLDS: &[&str] = &[
        "com", "org", "net", "edu", "gov", "mil", "int", "io", "co", "uk", "jp", "de", "fr", "ru",
        "cn", "info", "biz", "xyz", "me", "app", "dev", "site", "online", "tech",
    ];
    parts.len() >= 2
        && TLDS.contains(&tld.as_str())
        && parts.iter().all(|part| {
            !part.is_empty()
                && part.len() <= 63
                && part.chars().all(|c| c.is_ascii_alphanumeric() || c == '-')
                && !part.starts_with('-')
                && !part.ends_with('-')
        })
}

#[cfg(test)]
mod tests {
    use super::classify;

    #[test]
    fn prose_and_spaced_addresses_are_not_indicators() {
        assert!(
            classify("ordinary sentence").is_empty(),
            "ordinary prose produced indicators"
        );
        assert!(
            !classify("text @example.com")
                .iter()
                .any(|value| value.0 == "email"),
            "an email address with spaces was accepted"
        );
    }

    fn values(text: &str, kind: &str) -> Vec<String> {
        let found = classify(text).into_iter();
        found
            .filter(|(found, _)| found == kind)
            .map(|(_, value)| value)
            .collect()
    }

    #[test]
    fn urls_are_whole_and_of_their_own_scheme() {
        let cases: [(&str, &[&str], &[&str]); 5] = [
            (
                "http://evil.example.com/gate.php?id=",
                &["http://evil.example.com/gate.php?id="],
                &["evil.example.com"],
            ),
            (
                "http://user:pw@evil.com:8080/a",
                &["http://user:pw@evil.com:8080/a"],
                &["evil.com"],
            ),
            (
                "see (https://a.example.org/x).",
                &["https://a.example.org/x"],
                &["a.example.org"],
            ),
            (
                "<a href=http://b.example.org/>",
                &["http://b.example.org/"],
                &["b.example.org"],
            ),
            ("news://host/", &[], &[]),
        ];
        for (text, urls, domains) in cases {
            assert_eq!(values(text, "url"), urls, "{text}");
            assert_eq!(values(text, "domain"), domains, "{text}");
        }
    }

    #[test]
    fn registry_keys_keep_the_spaces_in_their_names() {
        for (text, key) in [
            (
                r"HKLM\SOFTWARE\Microsoft\Windows NT\CurrentVersion\Winlogon",
                r"HKLM\SOFTWARE\Microsoft\Windows NT\CurrentVersion\Winlogon",
            ),
            (
                r"HKEY_CURRENT_USER\Software\Some Vendor",
                r"HKEY_CURRENT_USER\Software\Some Vendor",
            ),
            (
                r"reg add HKLM\Software\Windows NT\Run /v name",
                r"HKLM\Software\Windows NT\Run",
            ),
            (r"found HKLM\Software\Bad here", r"HKLM\Software\Bad"),
        ] {
            assert_eq!(values(text, "registryKey"), [key], "{text}");
        }
    }
}
