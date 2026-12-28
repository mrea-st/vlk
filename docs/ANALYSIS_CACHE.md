# Saved analysis

Opening a binary saves discovered functions and boundaries, library signature
matches, exception information, and completed call summaries. A completed
navigation index is saved after its first query. The first request for C saves the
structures the functions share and the analysis of each function. These results are
reused by a later process; function C is still rendered on request, from the analyses of
that function and of those its declarations depend on. The navigation index and each
analysis are read only when a query needs them.

The default file is `<binary>.vlk-cache`, beside the canonical binary,
separate from the `<binary>.vlk.json` annotation project. You can delete the
cache at any time. Annotations stay in the project file. A member of an archive has a
project file of its own.

vlk trusts the file as its own output: the checksums in it find damage, not a change made
on purpose. Someone who writes a cache for a binary can make vlk show wrong names, functions
and C for it. Delete a cache that came with a binary you did not analyze yourself, or open
the binary with `--cache off`.

Choose a different file or disable both reading and writing:

```sh
vlk --functions app.elf --cache analysis.json
vlk --functions app.elf --cache off
VLK_CACHE=analysis.json vlk --functions app.elf
VLK_CACHE=off vlk --functions app.elf
```

The CLI option takes precedence over `VLK_CACHE`. JavaScript and MCP scripts
use the same open option, which also takes precedence over that variable:

```js
const b = vlk.open("app.elf", {cache: "analysis.json"});
b.getFunction("main").decompile();
const uncached = vlk.open("app.elf", {cache: false});
uncached.getFunction("main").decompile();
```

Omitting `cache` uses the environment variable or default location. `cache: true`
selects the default location. The Rust library keeps no cache unless `OpenOptions::cache` or
`Session::with_cache` names one, and does not read `VLK_CACHE`; `CacheLocation::of_tools`
gives the location the tools use. MCP's `vlk_run_script` accepts these scripts.

A cache is reused only when the binary contents, vlk version and build, cache format, host, archive
member, architecture and raw mapping, signature options and database contents, external PDB
contents, and the project's classifications of addresses as code or data match. Other annotations
are applied to what the cache holds and leave it valid. A damaged, incomplete, or mismatched cache
is ignored and rebuilt without a diagnostic. A file that is not empty and does not begin as a saved
analysis is never overwritten: opening the binary fails and names it. Cache reads are limited to 256
MiB. Writes use a separate file and an atomic rename, so simultaneous processes see complete files.
The analyses of the functions are left out where the file would be larger than that. A failed write
leaves analysis available; the command line reports it once per opened binary, and
`Binary::save_cache` returns it. Cache paths cannot replace the binary, project, or selected
signature databases.

Queries can add summaries, a navigation index and shared structures to the saved
results when the binary handle is released. Explicit signature identification through a handle
stops further cache writes for that handle, since it changes its analysis options.

Opening a binary again in the same process, as a script or MCP session does for
each request, reuses the binary it holds without reading the input again when
the size and modification time of the input, of an external debug file and of
the selected signature databases are unchanged. A file modified less than three
seconds before it was read is not judged by its time and is digested again. A
file replaced by another of the same size whose modification time is then set
back to the earlier one is not noticed until the process restarts.

The `cached-function` and `cached-references` cases of
[tools/timing.py](../tools/timing.py) time requests that find a complete cache.
