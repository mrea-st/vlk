# vlk in a browser

This crate builds vlk as a WebAssembly module, for a page that decompiles a file where it is
opened: nothing is sent anywhere.

## Building

The build needs the target `wasm32-unknown-unknown`, Node.js, and `wasm-bindgen` in the version
[Cargo.lock](../../Cargo.lock) names:

```bash
rustup target add wasm32-unknown-unknown
cargo install wasm-bindgen-cli --version 0.2.131 --locked
node crates/wasm/build.mjs
```

`target/wasm` then holds the page of [`web`](../../web), which any static web server can serve, and
`target/wasm-module` the module alone. The files of the page are in a directory named by their version. A
page that is open when a new version is published goes on where that of its own is still there:
`node crates/wasm/keep.mjs URL` puts the version published at `URL` beside the new one.

`licenses.txt`, which the page links to, has the license of every crate in the module, of the standard
library and of the data. The build fails where a crate comes without one.

Served over HTTPS or from this computer, the page opens without a network once it has opened a
program. The browser keeps its files, and takes those of a new version together once the page is
closed. It never keeps the file that is opened. Without `offline.js` in the directory it keeps nothing.

Names, types and comments given on the page stay in the browser, for each program. They are saved as the
project file that the command line reads beside a program, and one is opened like a program.

## Interface

`vlk_wasm.js` has the class `Binary`, a file that is open:

```js
import init, { Binary, architectures } from "./vlk_wasm.js";

await init();
const binary = new Binary(name, bytes, JSON.stringify({ arch: "arm64" }));
const { functions } = JSON.parse(binary.index());
const address = BigInt(functions[0][0]);
const instructions = JSON.parse(binary.assembly(address));
const code = binary.decompile(address);
```

- The options are those of [`vlk.open`](../../src/script/api/binary.d.ts), and may be left out. A
  universal Mach-O file with several architectures needs `arch`, one of those `architectures(bytes)`
  lists.
- `index`, `assembly` and `users` read instructions and take part of a second for large files.
- `body` gives the C of `decompile` line by line, with what each word is and stands for, without the
  comments that only name the program and its texts. `places` gives the lines that use an address.
- The first `decompile`, `body` or `places` waits until the structures all functions
  share are found. `divide`, `findPart`, `addFound` and `share` have several instances do that together, as
  [`workers.js`](../../web/workers.js) does. Their number does not change the result.
- `findPart` also gives the analyses it made, which `addAnalyses` takes. They stay outside the
  module, and a function is printed two to four times as fast where those it asks for are there. Any of
  them may be left out to save memory: the C is the same.
- After `shareNothing` a function waits only for those it calls, and its C has only the structures
  it shows itself. This is for hosts whose memory is not enough for what all functions share.
- `setProject` takes the text of a project file and `project` gives it, the one the command line
  reads beside the input. The names, types and comments apply at once. Where `setProject` returns
  false, what is code changed and the structures are to be found again. Instances that share the
  work need the same project. In `body`, `variables`, `structures` and `members` have the `target`
  of each, `users` the functions that use each structure, and `unapplied` the `target` of each
  entry that the function does not follow with a sentence that says why, as a comment of the C does.
- `isName` tells whether a name can be given in a project file.
- A failure vlk reports is thrown as an `Error`. Any other exception, such as a `RangeError` where
  the stack ran out or a `WebAssembly.RuntimeError` where the memory did, leaves the instance
  unusable.

## What is left out

- Files beside the input: PDB files and the saved analysis.
- The `upx` program; the built-in decoder works.
- Dyld shared caches, which are several files.
- Scripts, the servers and the solver.

## Comparing with the native build

```bash
node crates/wasm/tests/compare.mjs target/release/vlk target/wasm-module tests/fixtures/*.o
```

prints each function of the files whose C is not the same in both. With `--instances 3` that many
instances share the work, as the workers do.
