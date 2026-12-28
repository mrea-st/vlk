// A static server as plain as any that may hold the page.
import { readFile } from "node:fs/promises";
import { createServer } from "node:http";
import { extname, join, normalize } from "node:path";
import { fileURLToPath } from "node:url";

const root = process.env.VLK_PAGE ?? fileURLToPath(new URL("../../target/wasm", import.meta.url));
const TYPES = {
  ".html": "text/html",
  ".css": "text/css",
  ".js": "text/javascript",
  ".json": "application/json",
  ".wasm": "application/wasm",
};

createServer(async ({ url }, answer) => {
  const path = normalize(new URL(url, "http://localhost").pathname);
  const file = join(root, path === "/" ? "index.html" : path);
  try {
    const content = await readFile(file);
    const type = TYPES[extname(file)] ?? "text/plain";
    answer.writeHead(200, { "content-type": type, "cache-control": "max-age=60" });
    answer.end(content);
  } catch {
    answer.writeHead(404).end();
  }
}).listen(Number(process.argv[2]), "127.0.0.1");
