# Indicator extraction

`vlk --iocs FILE` lists indicators found in printable static strings and strings recovered by
bounded emulation. Results are grouped by kind. Add `--json` for `{"indicators": [...]}`, whose
entries have stable `kind`, `value`, `sources`, and `references` fields. Each reference contains a
function and instruction or block address. Equal kind and value pairs are combined, and their source
kinds and reference sites are retained.

The script API provides the same result through `binary.iocs()`, including scripts run with `--run`,
`--mcp`, and `--serve`. Sources are `staticString`, `decodedString`, and `staticConstant`. No
network requests or reputation lookups are made.

Every part of a string is looked at, so an indicator inside a sentence, a command or a list such as
`PATH=/usr/bin:/bin` is found.

| Kind | What counts |
| --- | --- |
| `url` | HTTP, HTTPS, FTP, WebSocket and secure WebSocket URLs with something after `://` |
| `domain` | The host of a URL, and names whose last label is in a short list of common ones. `archive.zip` and `com.example.dev` are none |
| `ip` | IPv4 and IPv6 addresses, also before a port or a path. `v1.2.3.4` and the object identifiers `2.5.4.x` and `2.5.29.x` are none |
| `email` | Addresses at such a domain |
| `windowsPath` | Paths on a drive, of a device (`\\.\pipe\name`), on another computer, or below a variable (`%APPDATA%\a.dll`) |
| `posixPath` | Paths from the root. A single name counts if it is a usual directory, hidden, or has an extension |
| `registryKey` | Keys below a root such as `HKLM\` or `HKEY_CURRENT_USER\`, and those that begin with `Software\` or `SYSTEM\CurrentControlSet\` |
| `userAgent` | Strings that begin with `Mozilla/` |
| `mutexEventName` | Names given to `CreateMutex`, `OpenMutex` and `CreateEvent` |
| `cryptoConstant` | Tables and constants of ciphers and hashes |

The names of mutexes and events, and user agents given to `InternetOpen` or `WinHttpOpen`, come from
bounded emulation, which finds the arguments of a call.
