use std::collections::BTreeSet;
use std::net::{IpAddr, Ipv4Addr, Ipv6Addr};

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
    pub kind: &'static str,
    pub value: String,
    pub sources: Vec<String>,
    pub references: Vec<Reference>,
}

/// The indicators in a string, as pairs of a kind and a value.
#[must_use]
pub fn classify(text: &str) -> BTreeSet<(&'static str, String)> {
    let mut found = BTreeSet::new();
    let mut add = |kind, value: &str| {
        found.insert((kind, value.to_owned()));
    };
    if text.starts_with("Mozilla/") {
        add("userAgent", text.trim());
    }
    for url in urls(text) {
        add("url", url);
        let authority = url[url.find("//").map_or(0, |at| at + 2)..]
            .split(['/', '?', '#'])
            .next()
            .unwrap_or_default();
        let host = authority
            .rsplit_once('@')
            .map_or(authority, |(_, host)| host);
        if let Some(address) = address(host) {
            add("ip", &address.to_string());
        } else if let Some(domain) = domain(host, false) {
            add("domain", domain);
        }
    }
    let mut before = None;
    for (at, c) in text.char_indices() {
        let previous = before.replace(c);
        if !previous.is_none_or(ends_word) || ends_word_of_name(c) {
            continue;
        }
        let rest = &text[at..];
        let word = &rest[..rest.find(ends_word_of_name).unwrap_or(rest.len())];
        // After a colon it would be the end of a longer one.
        let whole = |address: &IpAddr| address.is_ipv4() || previous != Some(':');
        if let Some(address) = address(word).filter(whole) {
            add("ip", &address.to_string());
        } else if let Some(email) = email(word) {
            add("email", email);
        } else if let Some(domain) = domain(word, true) {
            add("domain", domain);
        }
        if let Some(path) = windows_path(rest) {
            add("windowsPath", path);
        } else if is_registry_key(rest) {
            add("registryKey", registry_key(rest, at == 0));
        } else if let Some(path) = posix_path(rest) {
            // The slash of a drive is no start of a path.
            let mut before = text[..at].chars().rev();
            let drive = before.next() == Some(':')
                && before.next().is_some_and(|c| c.is_ascii_alphabetic())
                && !before.next().is_some_and(char::is_alphanumeric);
            if !drive {
                add("posixPath", path);
            }
        }
    }
    found
}

/// Whether what follows `c` may be an indicator of its own.
fn ends_word(c: char) -> bool {
    c.is_whitespace() || c.is_control() || "\"'`()=,;|&>:".contains(c)
}

/// As [`ends_word`], where a colon stands before a port or inside an address.
fn ends_word_of_name(c: char) -> bool {
    c != ':' && ends_word(c)
}

/// The URLs in `text` of a scheme that is an indicator, without the punctuation of a sentence
/// after them.
fn urls(text: &str) -> impl Iterator<Item = &str> {
    text.match_indices("://").filter_map(|(at, _)| {
        let scheme = text[..at]
            .rfind(|c: char| !c.is_ascii_alphanumeric() && !"+-.".contains(c))
            .map_or(0, |at| {
                at + text[at..].chars().next().map_or(1, char::len_utf8)
            });
        ["http", "https", "ftp", "ws", "wss"]
            .iter()
            .any(|name| text[scheme..at].eq_ignore_ascii_case(name))
            .then_some(())?;
        let url = &text[scheme..];
        let end = url.find(|c: char| !c.is_ascii_graphic() || "\"'<>|`".contains(c));
        let url = url[..end.unwrap_or(url.len())].trim_end_matches([')', ',', ';', '.']);
        (url.len() > at - scheme + 3).then_some(url)
    })
}

/// The address that `text` begins with, which a port or a path may follow.
fn address(text: &str) -> Option<IpAddr> {
    let host = text.split('/').next()?.trim_end_matches(['.', '!', '?']);
    if let Some(address) = host
        .split(':')
        .next()
        .and_then(|host| host.parse::<Ipv4Addr>().ok())
    {
        // Object identifiers of X.509 look the same: 2.5.4 names attributes, 2.5.29 extensions.
        return (!matches!(address.octets(), [2, 5, 4 | 29, _])).then_some(address.into());
    }
    let host = host
        .strip_prefix('[')
        .and_then(|host| host.split(']').next())
        .unwrap_or(host);
    let address = host.parse::<Ipv6Addr>().ok()?;
    // Names joined by a double colon may be of hexadecimal digits alone.
    (!address.is_unspecified() && host.contains(|c: char| c.is_ascii_digit()))
        .then_some(address.into())
}

fn email(text: &str) -> Option<&str> {
    let text = text.trim_end_matches(['.', ':', '!', '?']);
    let text = text.strip_prefix('<').unwrap_or(text);
    let (local, host) = text.split_once('@')?;
    let valid = |c: char| c.is_ascii_alphanumeric() || "._%+-".contains(c);
    (!local.is_empty() && local.chars().all(valid) && domain(host, true) == Some(host))
        .then_some(text)
}

/// The domain that `text` begins with, which a port or a path may follow. With `known`, its
/// last label is one that is rarely something else, such as the extension of a file.
fn domain(text: &str, known: bool) -> Option<&str> {
    const KNOWN: &[&str] = &[
        "com", "org", "net", "edu", "gov", "mil", "int", "io", "co", "uk", "jp", "de", "fr", "ru",
        "cn", "info", "biz", "xyz", "me", "dev", "site", "online", "tech", "eu", "us", "ca", "nl",
        "es", "br", "kr", "tw", "hk", "au", "ch", "se", "cz", "ua", "ir", "su", "club", "shop",
        "icu", "onion",
    ];
    let host = text
        .split(['/', ':'])
        .next()?
        .trim_end_matches(['.', '?', '!']);
    let (names, last) = host.rsplit_once('.')?;
    let accepted = if known {
        // Identifiers of packages have the labels of a domain in reverse.
        let first = names.split('.').next()?;
        KNOWN.iter().any(|known| known.eq_ignore_ascii_case(last))
            && !["com", "org", "net", "io"].contains(&first)
    } else {
        last.starts_with(|c: char| c.is_ascii_alphabetic())
    };
    let label = |part: &str| {
        (1..=63).contains(&part.len())
            && part.chars().all(|c| c.is_ascii_alphanumeric() || c == '-')
            && !part.starts_with('-')
            && !part.ends_with('-')
    };
    (accepted && host.split('.').all(label)).then_some(host)
}

/// Whether `text` begins with a key below one of the roots of the registry, or with one that
/// programs give together with the handle of a root.
fn is_registry_key(text: &str) -> bool {
    let (first, rest) = text.split_once('\\').unwrap_or_default();
    match first.to_ascii_lowercase().as_str() {
        "hklm"
        | "hkcu"
        | "hkcr"
        | "hku"
        | "hkcc"
        | "hkey_local_machine"
        | "hkey_current_user"
        | "hkey_classes_root"
        | "hkey_users"
        | "hkey_current_config"
        | "software" => rest.starts_with(|c: char| c.is_ascii_graphic() && c != '\\'),
        "system" => rest.get(..10).is_some_and(|name| {
            name.eq_ignore_ascii_case("CurrentCon") || name.eq_ignore_ascii_case("ControlSet")
        }),
        _ => false,
    }
}

/// The registry key that `text` begins with. The names in it may hold spaces: a text that is
/// `whole` is the key up to an option of a command, and a part of one ends at the first space
/// no further name follows.
fn registry_key(text: &str, whole: bool) -> &str {
    let key = &text[..text
        .find(|c: char| c.is_control() || c == '"' || c == '\'')
        .unwrap_or(text.len())];
    let key = &key[..key.find(" /").unwrap_or(key.len())];
    let key = if whole {
        key
    } else {
        let last = key.rfind('\\').unwrap_or(0);
        let end = key[last..].find(char::is_whitespace);
        &key[..end.map_or(key.len(), |end| last + end)]
    };
    key.trim_end_matches(|c: char| c == ';' || c.is_whitespace())
}

/// The path that `text` begins with: one on a drive, of a device, on another computer or below
/// a variable of the environment.
fn windows_path(text: &str) -> Option<&str> {
    let device = text.starts_with(r"\\?\") || text.starts_with(r"\\.\");
    let start = if device { 4 } else { 0 };
    let drive = matches!(text.as_bytes()[start..], [letter, b':', b'\\' | b'/', ..]
        if letter.is_ascii_alphabetic());
    let (names, least) = if drive {
        (start + 3, usize::from(text.as_bytes()[start + 2] == b'/'))
    } else if device {
        (start, 1)
    } else if text.starts_with(r"\\") {
        (2, 2)
    } else {
        let name = text.strip_prefix('%')?.split_once("%\\")?.0;
        let valid = |c: char| c.is_ascii_alphanumeric() || "_()".contains(c);
        if name.len() < 2 || !name.chars().all(valid) {
            return None;
        }
        (name.len() + 3, 1)
    };
    let path = &text[..names + path_length(&text[names..], '\\')];
    let path = path.trim_end_matches(['.', ',', '!', ' ']);
    let parts = path.get(names..).unwrap_or_default();
    let named = parts
        .split(['\\', '/'])
        .filter(|part| is_name(part))
        .count();
    (named >= least && !parts.starts_with('\\') && (named > 0 || names >= text.len()))
        .then_some(path)
}

/// The path from the root that `text` begins with. One name alone is an indicator only if it is
/// a usual directory, hidden, or has an extension: many texts begin with a slash.
fn posix_path(text: &str) -> Option<&str> {
    const DIRECTORIES: &[&str] = &[
        "Applications",
        "Library",
        "System",
        "Users",
        "Volumes",
        "bin",
        "boot",
        "data",
        "dev",
        "etc",
        "home",
        "lib",
        "lib64",
        "media",
        "mnt",
        "opt",
        "private",
        "proc",
        "root",
        "run",
        "sbin",
        "sdcard",
        "srv",
        "sys",
        "tmp",
        "usr",
        "var",
        "vendor",
    ];
    let names = text.strip_prefix('/')?;
    let path = &text[..=path_length(names, '/')];
    let path = path.trim_end_matches(['.', ',', '?', '!', '[', '{']);
    let names = path.get(1..)?;
    let (first, rest) = names.split_once('/').unwrap_or((names, ""));
    let extension = |name: &str| {
        let (stem, extension) = name.rsplit_once('.').unwrap_or_default();
        is_name(stem)
            && (2..=5).contains(&extension.len())
            && extension.chars().all(|c| c.is_ascii_alphanumeric())
    };
    (DIRECTORIES.contains(&first)
        || first.strip_prefix('.').is_some_and(is_name)
        || is_name(first) && !rest.trim_matches('/').is_empty()
        || extension(first.split('?').next().unwrap_or(first)))
    .then_some(path)
}

/// Whether a part of a path is a name, and not only a format or single letters.
fn is_name(part: &str) -> bool {
    part.as_bytes().windows(2).enumerate().any(|(at, pair)| {
        pair.iter().all(u8::is_ascii_alphanumeric) && (at == 0 || part.as_bytes()[at - 1] != b'%')
    })
}

/// How much of `text` belongs to a path. A space does where a name goes on after it: before a
/// capital letter, and in paths of Windows before any, when a further `separator` follows.
fn path_length(text: &str, separator: char) -> usize {
    let valid = |c: char| c.is_alphanumeric() || "/\\._-+@%~*?[]{}$#=&!^".contains(c) || c == ',';
    let windows = separator == '\\';
    let mut name = 0;
    for (at, c) in text.char_indices() {
        if c == '/' || c == '\\' {
            name = at + 1;
        } else if c == ' ' {
            let rest = &text[at + 1..];
            let capital = rest.starts_with(|c: char| c.is_uppercase() || c == '(');
            let other = windows && rest.starts_with(char::is_alphanumeric);
            let further = rest
                .find(|c: char| c == separator || !valid(c) && !" ()".contains(c))
                .is_some_and(|end| {
                    rest[end..].starts_with(separator) && !rest[..end].ends_with(' ')
                });
            if text[name..at].contains('.')
                || !(capital && windows || (capital || other) && further)
            {
                return at;
            }
        } else if !valid(c) && !(windows && "()".contains(c)) {
            return at;
        }
    }
    text.len()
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
            .filter(|(found, _)| *found == kind)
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

    #[test]
    fn addresses_stand_alone_or_before_a_port_or_a_path() {
        for (text, address) in [
            ("connect 10.1.2.3:443 failed", "10.1.2.3"),
            ("10.1.2.3:%d", "10.1.2.3"),
            ("http://10.1.2.3/gate.php", "10.1.2.3"),
            ("[2001:db8::1]:8080", "2001:db8::1"),
            ("2001:db8::1", "2001:db8::1"),
            ("server=::1", "::1"),
        ] {
            assert_eq!(values(text, "ip"), [address], "{text}");
        }
        for text in [
            "::",
            "dead::beef",
            "2.5.4.3",
            "v1.2.3.4",
            "1.2.3.4.5",
            "12:30",
        ] {
            assert!(values(text, "ip").is_empty(), "{text}");
        }
    }

    #[test]
    fn domains_are_no_files_and_no_identifiers_of_packages() {
        for (text, domain) in [
            ("evil.example.com:443", "evil.example.com"),
            ("evil.example.com/gate.php", "evil.example.com"),
            ("http://cdn.example.zip/a", "cdn.example.zip"),
        ] {
            assert_eq!(values(text, "domain"), [domain], "{text}");
        }
        for text in [
            "com.example.dev",
            "archive.zip",
            "http://%s.com/",
            "http://",
        ] {
            assert!(values(text, "domain").is_empty(), "{text}");
        }
        assert!(values("https://", "url").is_empty());
        assert_eq!(values("http://a.com|http://b.com", "url").len(), 2);
    }

    #[test]
    fn paths_are_told_from_other_texts_with_slashes() {
        let cases: [(&str, &[&str]); 9] = [
            ("PATH=/usr/bin:/bin", &["/bin", "/usr/bin"]),
            ("/proc not mounted, failed to mount.", &["/proc"]),
            ("/bin/sh -c a/b", &["/bin/sh"]),
            ("/gate.php?id=%s", &["/gate.php?id=%s"]),
            (
                "open /Library/Application Support/x/y.plist",
                &["/Library/Application Support/x/y.plist"],
            ),
            ("/.ssh/known_hosts", &["/.ssh/known_hosts"]),
            ("/proc/%d/maps:", &["/proc/%d/maps"]),
            ("C:/Windows", &[]),
            ("https://a.example.org/b/c", &[]),
        ];
        for (text, paths) in cases {
            assert_eq!(values(text, "posixPath"), paths, "{text}");
        }
        for text in [
            "/HTML",
            "/%s",
            "/%Y/%m/%d",
            "/* text */",
            "//text",
            "/A",
            "/ }3f$xj",
            "</a>",
        ] {
            assert!(values(text, "posixPath").is_empty(), "{text}");
        }
    }

    #[test]
    fn windows_paths_keep_the_spaces_in_their_names() {
        for (text, path) in [
            (r"C:\Program Files", r"C:\Program Files"),
            (
                r"run C:\Program Files (x86)\Some Vendor\a.exe -d",
                r"C:\Program Files (x86)\Some Vendor\a.exe",
            ),
            (
                r"C:\Documents and Settings\All Users\a.dat",
                r"C:\Documents and Settings\All Users\a.dat",
            ),
            (r"C:\a\bc.exe is missing", r"C:\a\bc.exe"),
            (r"%APPDATA%\Vendor\run.dll", r"%APPDATA%\Vendor\run.dll"),
            (r"\\.\pipe\name", r"\\.\pipe\name"),
            (r"\\?\C:\Windows", r"\\?\C:\Windows"),
            (r"\\server\share", r"\\server\share"),
            (r"C:\", r"C:\"),
        ] {
            assert_eq!(values(text, "windowsPath"), [path], "{text}");
        }
        for text in [r"\\", r#"\\""a"#, r"%d%\n", r"\\?\\\?\UNC\", "a:b"] {
            assert!(values(text, "windowsPath").is_empty(), "{text}");
        }
    }

    #[test]
    fn registry_keys_have_a_root_or_a_usual_start() {
        for text in [
            r"HKCU\Environment",
            r"Software\Microsoft\Windows\CurrentVersion\Run",
            r"SYSTEM\CurrentControlSet\Services\name",
        ] {
            assert_eq!(values(text, "registryKey"), [text]);
        }
        for text in ["hkey_new", r"Software\", r"system\a", r"C:\Software\a"] {
            assert!(values(text, "registryKey").is_empty(), "{text}");
        }
    }
}
