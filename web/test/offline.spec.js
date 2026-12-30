// The page without a network, and a new version of it.
import { expect, test as base } from "@playwright/test";
import { execFileSync, fork } from "node:child_process";
import { createHash } from "node:crypto";
import { cpSync, mkdirSync, readFileSync, readdirSync, rmSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { fileURLToPath } from "node:url";
import { openFunction, openProgram } from "./page.js";

const BUILT = process.env.VLK_PAGE ?? fileURLToPath(new URL("../../target/wasm", import.meta.url));
const digest = (content) => `sha256-${createHash("sha256").update(content).digest("base64")}`;

/** A copy of the page on a server of its own, which can change and end. */
const test = base.extend({
  site: async ({}, use, info) => {
    const root = info.outputPath("site");
    cpSync(BUILT, root, { recursive: true });
    const port = 8800 + info.parallelIndex;
    const url = `http://127.0.0.1:${port}/`;
    const server = fork(fileURLToPath(new URL("serve.js", import.meta.url)), [String(port)], {
      env: { ...process.env, VLK_PAGE: root },
    });
    const ended = new Promise((resolve) => server.once("exit", resolve));
    await expect.poll(() => fetch(url).then(({ ok }) => ok, () => false)).toBe(true);
    const end = () => (server.kill(), ended);
    /** Publishes a version with its name in two files, or without one of them. */
    const publish = (name, { isWhole = true, keepsLast = false } = {}) => {
      let offline = readFileSync(join(BUILT, "offline.js"), "utf8");
      const [, last] = offline.match(/VERSION = "(\w+)"/);
      offline = offline.replaceAll(last, name);
      cpSync(join(BUILT, last), join(root, name), { recursive: true });
      if (!keepsLast) rmSync(join(root, last), { recursive: true });
      const change = (from, to, words, changed) => {
        const before = readFileSync(join(BUILT, from), "utf8");
        const after = before.replaceAll(last, name).replace(words, changed);
        offline = offline.replace(digest(before), digest(after));
        if (isWhole || to !== "index.html") writeFileSync(join(root, to), after);
      };
      change("index.html", "index.html", "<title>", `<meta name="version" content="${name}" /><title>`);
      change(`${last}/worker.js`, `${name}/worker.js`, /^/, `// version ${name}\n`);
      writeFileSync(join(root, "offline.js"), offline);
    };
    await use({ url, end, publish, root });
    await end();
    rmSync(root, { recursive: true });
  },
});

test.use({ serviceWorkers: "allow" });

/** Opens a program, and waits until what the page needs without a network is kept. */
async function visit(page, url) {
  await page.goto(url);
  await openProgram(page);
  await page.waitForFunction(() => navigator.serviceWorker.controller);
}
/** The version of the page, and of a file it asks for now. */
const versions = (page) =>
  page.evaluate(async () => {
    const { src } = document.querySelector("script[type=module]");
    const worker = await (await fetch(new URL("worker.js", src))).text();
    return [document.querySelector("meta[name=version]")?.content, worker.match(/^\/\/ version (\w+)/)?.[1]];
  });
const kept = (page) =>
  page.evaluate(async () => {
    const names = await caches.keys();
    const files = await Promise.all(names.map(async (name) => (await (await caches.open(name)).keys()).length));
    return { names, files };
  });
/** Looks for a new version, and waits until it is there or refused. */
const update = (page) =>
  page.evaluate(async () => {
    const registration = await navigator.serviceWorker.getRegistration();
    await registration.update().catch(() => {});
    const { installing } = registration;
    if (!installing) return registration.waiting?.state ?? "redundant";
    return new Promise((resolve) => {
      installing.onstatechange = () => resolve(installing.state);
    });
  });

test("the page keeps nothing before a program is opened", async ({ page, site }) => {
  await page.goto(site.url);
  await expect(page.getByRole("button", { name: "Choose a file" })).toBeVisible();
  expect(await page.evaluate(() => navigator.serviceWorker.getRegistrations().then(({ length }) => length))).toBe(0);
  expect((await kept(page)).names).toEqual([]);
});

test("the page works without a network once it has opened a program", async ({ page, site }) => {
  await visit(page, site.url);
  await site.end();
  await page.reload();
  await openProgram(page);
  await openFunction(page, "main");
  const { names, files } = await kept(page);
  expect(names).toHaveLength(1);
  const listed = readFileSync(join(BUILT, "offline.js"), "utf8").match(/"sha256-/g);
  expect(files).toEqual([listed.length]);
});

test("a new version replaces all files at once, and none of a page that is open", async ({ page, context, site }) => {
  await visit(page, site.url);
  site.publish("second");
  expect(await update(page)).toBe("installed");
  expect(await versions(page)).toEqual([undefined, undefined]);
  await page.reload();
  const [ofPage, ofWorker] = await versions(page);
  expect(ofPage).toBe(ofWorker);
  await page.close();
  await expect
    .poll(async () => {
      const next = await context.newPage();
      await next.goto(site.url);
      const found = [await versions(next), (await kept(next)).names];
      await next.close();
      return found;
    })
    .toEqual([["second", "second"], ["vlk-second"]]);
});

test("a page keeps to its own files when a version is published before it opens a program", async ({ page, site }) => {
  await page.goto(site.url);
  site.publish("second", { keepsLast: true });
  await openProgram(page);
  await page.waitForFunction(() => navigator.serviceWorker.controller);
  expect((await kept(page)).names).toEqual(["vlk-second"]);
  expect(await versions(page)).toEqual([undefined, undefined]);
  await openProgram(page);
  await openFunction(page, "main");
});

test("the version that is published is put beside a new one", async ({ site }, info) => {
  const directory = info.outputPath("new");
  mkdirSync(directory);
  const script = fileURLToPath(new URL("../../crates/wasm/keep.mjs", import.meta.url));
  const keep = () => execFileSync(process.execPath, [script, site.url, directory], { stdio: "pipe" });
  keep();
  const [version, ...others] = readdirSync(directory);
  expect(others).toEqual([]);
  const files = (root) => readdirSync(join(root, version)).map((name) => [name, digest(readFileSync(join(root, version, name)))]);
  expect(files(directory)).toEqual(files(BUILT));

  rmSync(join(directory, version), { recursive: true });
  writeFileSync(join(site.root, version, "text.js"), "// of another version");
  expect(keep).toThrow();
  expect(readdirSync(directory)).toEqual([]);
});

test("a page without one of its files says so", async ({ page, site }) => {
  await page.route("**/notes.js", (route) => route.abort());
  await page.goto(site.url);
  await expect(page.locator("#start h1")).toHaveText("The page could not be loaded");
  await expect(page.getByRole("button", { name: "Choose a file" })).toBeHidden();
});

test("a version that is published in part is not taken", async ({ page, site }) => {
  await visit(page, site.url);
  site.publish("second", { isWhole: false });
  expect(await update(page)).toBe("redundant");
  await site.end();
  await page.reload();
  await expect(page.getByRole("button", { name: "Choose a file" })).toBeVisible();
});
