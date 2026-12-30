// Puts the version of the page that is published at URL beside the one build.mjs left in DIRECTORY,
// target/wasm by default, for the pages that are still open with it:
//
//     node crates/wasm/keep.mjs URL [DIRECTORY]

import { existsSync, mkdirSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { fileURLToPath } from "node:url";

const [url, directory = fileURLToPath(new URL("../../target/wasm", import.meta.url))] = process.argv.slice(2);

async function read(name, integrity) {
  const answer = await fetch(new URL(name, url), { integrity });
  if (!answer.ok) throw new Error(`${answer.url}: ${answer.status}`);
  return Buffer.from(await answer.arrayBuffer());
}

const { status } = await fetch(url);
if (status === 404) console.log(`Nothing is published at ${url}`);
else {
  const offline = String(await read("offline.js"));
  const [, version] = offline.match(/^const VERSION = "([0-9a-f]{16})";$/m);
  const files = Object.entries(JSON.parse(offline.match(/^const FILES = (\{.*?^\});$/ms)[1]));
  const own = files.filter(([name]) => /^[0-9a-f]{16}\/\w+\.\w+$/.test(name) && name.startsWith(version));
  if (existsSync(join(directory, version))) console.log(`Version ${version} is published already`);
  else {
    const contents = [];
    for (const [name, digest] of own) contents.push([name, await read(name, digest)]);
    mkdirSync(join(directory, version));
    for (const [name, content] of contents) writeFileSync(join(directory, name), content);
    console.log(`Kept version ${version}`);
  }
}
