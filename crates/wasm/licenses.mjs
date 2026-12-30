// The license texts of all that the module and the page are made of.

import { existsSync, readFileSync, readdirSync, statSync } from "node:fs";
import { basename, dirname, join } from "node:path";
import { gunzipSync } from "node:zlib";

const NAMES = /^(licen[cs]es?|copying|copyright|notice|unlicense)\b/i;
const CHARACTERS = { lt: "<", gt: ">", amp: "&", quot: '"' };

const read = (path) => String(path.endsWith(".gz") ? gunzipSync(readFileSync(path)) : readFileSync(path));

/** The files at `path`, which may be a directory of them. */
const filesAt = (path) => (statSync(path).isDirectory() ? readdirSync(path).map((name) => join(path, name)) : [path]);

const plain = (html) =>
  html
    .replace(/<[^>]*>/g, "")
    .replace(/&(?:#(\d+)|(\w+));/g, (_, code, name) => (code ? String.fromCodePoint(code) : CHARACTERS[name]))
    .replace(/\n(\s*\n)+/g, "\n\n");

/**
 * Each text once, below the names of all it is for. A crate without one is an error.
 * @param {string} root the directory of the repository
 * @param {(program: string, ...args: string[]) => string} run gives what a program prints
 */
export function licenses(root, run) {
  const texts = new Map();
  const add = (name, text) => {
    const trimmed = text.replaceAll("\r", "").trim();
    texts.set(trimmed, (texts.get(trimmed) ?? new Set()).add(name));
  };
  /** What comes with the compiler about its library, and about those crates of all it names that are `used`. */
  const addRust = (html, library, used = () => true) => {
    const [own, ...crates] = html.split("<h3>📦 ");
    add(library, plain(own));
    for (const crate of crates) {
      const name = crate.slice(0, crate.indexOf("<"));
      if (!used(name)) continue;
      const found = [...crate.matchAll(/<pre>(.*?)<\/pre>/gs)].map(([, text]) => text);
      for (const text of found.length ? found : [crate]) add(`${name} in ${library}`, plain(text));
    }
  };

  add("vlk", read(join(root, "LICENSE")));

  const { packages } = JSON.parse(run("cargo", "metadata", "--format-version", "1",
    "--filter-platform", "wasm32-unknown-unknown", "--locked"));
  const directories = new Map(
    packages.map(({ name, version, manifest_path }) => [`${name} v${version}`, dirname(manifest_path)]),
  );
  const tree = run("cargo", "tree", "--package", "vlk-wasm", "--target", "wasm32-unknown-unknown",
    "--edges", "normal,no-proc-macro", "--prefix", "none", "--no-dedupe", "--locked");
  // Those of the repository are printed with their directory.
  const crates = new Set(tree.split("\n").filter((line) => line && !line.endsWith(")")));
  for (const crate of crates) {
    const directory = directories.get(crate);
    const given = join(root, "crates/wasm/licenses", `${crate.split(" ")[0]}.txt`);
    const paths = readdirSync(directory).filter((name) => NAMES.test(name)).map((name) => join(directory, name));
    if (!paths.length && existsSync(given)) paths.push(given);
    if (!paths.length) throw new Error(`${crate} comes without its license: write it to ${given}`);
    for (const path of paths.flatMap(filesAt)) add(crate, read(path));
  }

  const library = "the Rust standard library";
  const sysroot = run("rustc", "--print", "sysroot").trim();
  const parts = readdirSync(join(sysroot, "lib/rustlib/wasm32-unknown-unknown/lib"));
  const isPart = (name) => {
    const [crate] = name.replaceAll("-", "_").split(/_\d/);
    return parts.some((part) => part.startsWith(`lib${crate}-`));
  };
  addRust(read(join(sysroot, "share/doc/rust/COPYRIGHT-library.html")), library, isPart);

  // The data in the module: what recognizes the functions of libraries, and the declarations of Windows.
  for (const directory of ["crates/sigs/signatures", "crates/prototypes/src/prototypes"]) {
    const paths = filesAt(join(root, directory)).filter((path) => /\.(LICENSE|NOTICE)/.test(path));
    if (!paths.length) throw new Error(`${directory} has no license`);
    for (const path of paths) {
      const name = `data about ${basename(path).split(".")[0]}`;
      if (path.includes(".html")) addRust(read(path), name);
      else add(name, read(path));
    }
  }

  return [...texts].map(([text, names]) => `${[...names].join(", ")}\n\n${text}\n`).join(`\n${"=".repeat(80)}\n\n`);
}
