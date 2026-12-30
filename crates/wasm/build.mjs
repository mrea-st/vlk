// Builds the module into target/wasm-module, and the page that uses it into DIRECTORY, target/wasm by
// default:
//
//     node crates/wasm/build.mjs [DIRECTORY]
//
// The files of the page lie in a directory named by their version, so that a page that is open never gets
// one of another version.
//
// CARGO and WASM_BINDGEN name other programs than those on PATH. The version of wasm-bindgen
// has to be the one in Cargo.lock.

import { execFileSync } from "node:child_process";
import { createHash } from "node:crypto";
import { copyFileSync, mkdirSync, readFileSync, readdirSync, rmSync, writeFileSync } from "node:fs";
import { homedir } from "node:os";
import { join } from "node:path";
import { fileURLToPath } from "node:url";
import { licenses } from "./licenses.mjs";

const root = fileURLToPath(new URL("../..", import.meta.url));
const target = join(root, "target");
const directory = process.argv[2] ?? join(target, "wasm");
const module = join(target, "wasm-module");
// The messages of panics name source files, which are not to tell where they lay.
const cargoHome = process.env.CARGO_HOME ?? join(homedir(), ".cargo");
const flags = [`--remap-path-prefix=${root}=`, `--remap-path-prefix=${cargoHome}/=`];
const env = { ...process.env, CARGO_ENCODED_RUSTFLAGS: flags.join("\x1f") };
const run = (program, ...args) => {
  const [command, ...first] = program.split(" ");
  execFileSync(command, [...first, ...args], { cwd: root, stdio: "inherit", env });
};

run(process.env.CARGO ?? "cargo", "build", "--release", "--locked", "--package", "vlk-wasm",
  "--target", "wasm32-unknown-unknown", "--target-dir", target);
run(process.env.WASM_BINDGEN ?? "wasm-bindgen", "--target", "web", "--out-dir", module,
  join(target, "wasm32-unknown-unknown/release/vlk_wasm.wasm"));
const printed = (program, ...args) =>
  execFileSync(program, args, { cwd: root, encoding: "utf8", maxBuffer: 2 ** 28, stdio: ["ignore", "pipe", "inherit"] });
writeFileSync(join(module, "licenses.txt"), licenses(root, printed));
const page = join(root, "web");
const names = readdirSync(page).filter((name) => /\.(css|js)$/.test(name) && name !== "offline.js");
const paths = [
  ...names.map((name) => [name, join(page, name)]),
  ...["vlk_wasm.js", "vlk_wasm_bg.wasm", "licenses.txt"].map((name) => [name, join(module, name)]),
];
const digest = (content) => `sha256-${createHash("sha256").update(content).digest("base64")}`;
const html = readFileSync(join(page, "index.html"), "utf8");
const digests = paths.map(([name, path]) => [name, digest(readFileSync(path))]);
const version = createHash("sha256").update(JSON.stringify([html, digests])).digest("hex").slice(0, 16);

mkdirSync(directory, { recursive: true });
for (const name of readdirSync(directory))
  if (/^[0-9a-f]{16}$/.test(name)) rmSync(join(directory, name), { recursive: true });
mkdirSync(join(directory, version));
for (const [name, path] of paths) copyFileSync(path, join(directory, version, name));
const index = html.replace(/(href|src)="(\w+\.(css|js|txt))"/g, `$1="${version}/$2"`);
writeFileSync(join(directory, "index.html"), index);

const files = Object.fromEntries([
  ["./", digest(index)],
  ...digests.map(([name, digest]) => [`${version}/${name}`, digest]),
]);
const offline = readFileSync(join(page, "offline.js"), "utf8");
writeFileSync(
  join(directory, "offline.js"),
  `const VERSION = "${version}";\nconst FILES = ${JSON.stringify(files, null, 2)};\n${offline}`,
);
