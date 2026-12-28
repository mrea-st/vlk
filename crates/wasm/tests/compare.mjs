// Compares what the WebAssembly build prints with what the native build does:
//
//     node compare.mjs [--functions N] VLK PACKAGE FILE...
//
// VLK is the native program, PACKAGE the directory wasm-bindgen wrote and N how many functions
// of each file to take, spread over all of them; without it all are. The native program reads a
// copy of each file that lies alone, since the other build sees no debug file beside it.

import { spawn } from "node:child_process";
import { copyFileSync, mkdtempSync, readFileSync, realpathSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import { basename, join } from "node:path";
import { createInterface } from "node:readline";
import { parseArgs } from "node:util";

const { values, positionals } = parseArgs({
  allowPositionals: true,
  options: { functions: { type: "string", default: "Infinity" } },
});
const [vlk, packageDirectory, ...files] = positionals;
const limit = Number(values.functions);

const module = new WebAssembly.Module(readFileSync(join(packageDirectory, "vlk_wasm_bg.wasm")));
const glue = readFileSync(join(packageDirectory, "vlk_wasm.js"), "utf8");
function instantiate() {
  const instance = new Function(`${glue}; return wasm_bindgen;`)();
  instance.initSync({ module });
  return instance.Binary;
}
let Binary = instantiate();

const native = spawn(vlk, ["--serve"], { stdio: ["pipe", "pipe", "inherit"] });
const replies = createInterface({ input: native.stdout })[Symbol.asyncIterator]();
async function ask(code) {
  native.stdin.write(`${JSON.stringify({ id: 1, code })}\n`);
  const { value } = await replies.next();
  const reply = JSON.parse(value);
  return reply.error ? { error: reply.error.message.replace(/^Error: /, "") } : reply.result;
}

function spread(items) {
  if (items.length <= limit) return items;
  return Array.from({ length: limit }, (_, at) => items[Math.floor((at * items.length) / limit)]);
}

/** What `work` returns or why it fails. A module that was stopped is replaced. */
function attempt(work) {
  try {
    return { code: work() };
  } catch (error) {
    if (error.constructor === Error) return { error: error.message };
    Binary = instantiate();
    return { error: `${error.name}: ${error.message}`, stopped: true };
  }
}

const directory = realpathSync(mkdtempSync(join(tmpdir(), "vlk-compare-")));
const count = { files: 0, unopened: 0, functions: 0, failed: 0, different: 0 };
const time = { native: 0, wasm: 0 };

function differs(file, address, expected, actual) {
  count.different += 1;
  console.log(`${file} ${address}: different`);
  const lines = [expected, actual].map((side) => (side.code ?? side.error).split("\n"));
  const at = lines[0].findIndex((line, index) => line !== lines[1][index]);
  console.log(`  native: ${lines[0][at]}\n  wasm:   ${lines[1][at]}`);
}

for (const file of files) {
  count.files += 1;
  const name = basename(file);
  const copy = join(directory, name);
  copyFileSync(file, copy);
  const path = JSON.stringify(copy);
  const bytes = readFileSync(copy);

  let start = performance.now();
  let binary;
  const opened = attempt(() => {
    binary = new Binary(copy, bytes);
    return "";
  });
  time.wasm += performance.now() - start;
  start = performance.now();
  const known = await ask(
    `globalThis.binary = vlk.open(${path}, {cache: false}); binary.functions().map((f) => f.addr)`,
  );
  time.native += performance.now() - start;
  if (known.error || opened.error) {
    count.unopened += 1;
    if (known.error !== opened.error) differs(file, "opening", known, opened);
    rmSync(copy);
    continue;
  }
  const listed = binary.functions();
  const addresses = listed.map((f) => `0x${f.address.toString(16)}`);
  if (known.join() !== addresses.join()) {
    differs(file, "functions", { code: known.join("\n") }, { code: addresses.join("\n") });
  }
  for (const address of spread(listed.filter((f) => f.hasCode).map((f) => f.address))) {
    count.functions += 1;
    const hex = `0x${address.toString(16)}`;
    start = performance.now();
    const actual = attempt(() => binary.decompile(address));
    time.wasm += performance.now() - start;
    start = performance.now();
    let expected = await ask(`binary.getFunction("${hex}").decompile()`);
    time.native += performance.now() - start;
    if (typeof expected === "string") expected = { code: expected };
    if (expected.error) count.failed += 1;
    if (expected.code !== actual.code || expected.error !== actual.error) {
      differs(file, hex, expected, actual);
    }
    if (actual.stopped) binary = new Binary(copy, bytes);
  }
  binary.free();
  rmSync(copy);
}
native.stdin.end();
rmSync(directory, { recursive: true });
console.log(JSON.stringify({ ...count, time }));
process.exitCode = count.different ? 1 : 0;
