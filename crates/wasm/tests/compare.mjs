// Compares what the WebAssembly build prints with what the native build does:
//
//     node compare.mjs [--functions N] [--instances N] [--kept BYTES] VLK PACKAGE FILE...
//
// VLK is the native program, PACKAGE the directory wasm-bindgen wrote and N how many functions
// of each file to take, spread over all of them; without it all are. Several instances divide
// between them what the first function waits for, and the first keeps up to BYTES of the
// analyses the others made, all unless told. The native program reads a copy of each
// file that lies alone, since the other build sees no debug file beside it.

import { spawn } from "node:child_process";
import { copyFileSync, mkdtempSync, readFileSync, realpathSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import { basename, join } from "node:path";
import { pathToFileURL } from "node:url";
import { createInterface } from "node:readline";
import { parseArgs } from "node:util";

const { values, positionals } = parseArgs({
  allowPositionals: true,
  options: {
    functions: { type: "string", default: "Infinity" },
    instances: { type: "string", default: "1" },
    kept: { type: "string", default: "Infinity" },
  },
});
const [vlk, packageDirectory, ...files] = positionals;
const limit = Number(values.functions);

const module = new WebAssembly.Module(readFileSync(join(packageDirectory, "vlk_wasm_bg.wasm")));
const glue = pathToFileURL(join(packageDirectory, "vlk_wasm.js"));
let loaded = 0;
/** A module of its own for each instance, as a worker has it. */
async function instantiate() {
  const instance = await import(`${glue}?${(loaded += 1)}`);
  instance.initSync({ module });
  return instance.Binary;
}
const Binaries = [];
for (let at = 0; at < Number(values.instances); at += 1) Binaries.push(await instantiate());

/** Has the instances do in turn what the first function waits for. */
function divide(binary, others) {
  const all = [binary, ...others];
  let room = Number(values.kept);
  for (let step = 0; ; step += 1) {
    const parts = binary.divide(step);
    if (!parts) break;
    const left = new Map(parts.entries());
    for (let turn = 0; left.size; turn += 1) {
      const [at, part] = [...left].find(([, part]) => part.after.every((before) => !left.has(before)));
      const result = all[turn % all.length].findPart(part.work, room > 0);
      const found = result.takeFound();
      const analyses = result.takeAnalyses();
      result.free();
      for (const instance of all) instance.addFound(found);
      if (analyses.length && analyses.length <= room) {
        room -= analyses.length;
        binary.addAnalyses(analyses);
      }
      left.delete(at);
    }
  }
  for (const instance of others) instance.free();
  binary.share();
}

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
async function attempt(work) {
  try {
    return { code: work() };
  } catch (error) {
    if (error.constructor === Error) return { error: error.message };
    for (const at of Binaries.keys()) Binaries[at] = await instantiate();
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
  const opened = await attempt(() => {
    const [first, ...others] = Binaries.map((Binary) => new Binary(copy, bytes));
    binary = first;
    if (others.length) divide(binary, others);
    return "";
  });
  time.wasm += performance.now() - start;
  start = performance.now();
  const known = await ask(
    `globalThis.binary = vlk.open(${path}, {cache: false});
    binary.functions().filter((f) => !f.nameSources.includes("plt")).map((f) => f.addr)`,
  );
  time.native += performance.now() - start;
  if (known.error || opened.error) {
    count.unopened += 1;
    if (known.error !== opened.error) differs(file, "opening", known, opened);
    rmSync(copy);
    continue;
  }
  // The index leaves out what the file has no code for, which has no C either.
  const listed = new Set(JSON.parse(binary.index()).functions.map(([address]) => address));
  const natives = new Set(known);
  for (const address of listed) {
    if (!natives.has(address)) differs(file, address, { error: "no function" }, { code: "a function" });
  }
  for (const hex of spread(known)) {
    count.functions += 1;
    start = performance.now();
    const actual = await attempt(() => binary.decompile(BigInt(hex)));
    time.wasm += performance.now() - start;
    start = performance.now();
    let expected = await ask(`binary.getFunction("${hex}").decompile()`);
    time.native += performance.now() - start;
    if (typeof expected === "string") expected = { code: expected };
    if (expected.error) count.failed += 1;
    if (
      expected.code !== actual.code ||
      expected.error !== actual.error ||
      (expected.code !== undefined && !listed.has(hex))
    ) {
      differs(file, hex, expected, actual);
    }
    if (actual.stopped) binary = new Binaries[0](copy, bytes);
  }
  binary.free();
  rmSync(copy);
}
native.stdin.end();
rmSync(directory, { recursive: true });
console.log(JSON.stringify({ ...count, time }));
process.exitCode = count.different ? 1 : 0;
