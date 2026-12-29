// Builds the module and the page that uses it into DIRECTORY, target/wasm by default:
//
//     node crates/wasm/build.mjs [DIRECTORY]
//
// CARGO and WASM_BINDGEN name other programs than those on PATH. The version of wasm-bindgen
// has to be the one in Cargo.lock.

import { execFileSync } from "node:child_process";
import { createHash } from "node:crypto";
import { copyFileSync, readFileSync, readdirSync, writeFileSync } from "node:fs";
import { homedir } from "node:os";
import { join } from "node:path";
import { fileURLToPath } from "node:url";

const root = fileURLToPath(new URL("../..", import.meta.url));
const target = join(root, "target");
const directory = process.argv[2] ?? join(target, "wasm");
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
run(process.env.WASM_BINDGEN ?? "wasm-bindgen", "--target", "web", "--out-dir", directory,
  join(target, "wasm32-unknown-unknown/release/vlk_wasm.wasm"));
const page = join(root, "web");
const names = readdirSync(page).filter((name) => /\.(html|css|js)$/.test(name));
for (const name of names) copyFileSync(join(page, name), join(directory, name));

const digest = (content) => `sha256-${createHash("sha256").update(content).digest("base64")}`;
const kept = [...names, "vlk_wasm.js", "vlk_wasm_bg.wasm"].filter((name) => name !== "offline.js");
const files = Object.fromEntries(
  kept.map((name) => [name === "index.html" ? "./" : name, digest(readFileSync(join(directory, name)))]),
);
const version = createHash("sha256").update(JSON.stringify(files)).digest("hex").slice(0, 16);
const offline = readFileSync(join(page, "offline.js"), "utf8");
writeFileSync(
  join(directory, "offline.js"),
  `const VERSION = "${version}";\nconst FILES = ${JSON.stringify(files, null, 2)};\n${offline}`,
);
