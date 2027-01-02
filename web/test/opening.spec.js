// Opening a program: the order in which it appears, giving up, failing workers, and long functions.
import { readFileSync, rmSync, truncateSync, writeFileSync } from "node:fs";
import { chosenLine, drop, expect, find, fixture, line, openFunction } from "./page.js";
import { openProgram, PROGRAM, tab, test } from "./page.js";
import { limited } from "./limited.js";

/** Counts the workers, and can keep some from starting, hold back a question or have it break its worker. */
function watchWorkers() {
  const real = Worker;
  window.running = new Set();
  window.held = [];
  window.asked = [];
  window.answers = 0;
  window.Worker = class extends real {
    constructor(...from) {
      super(...from);
      running.add(this);
      this.open = 0;
      this.addEventListener("message", () => {
        window.answers++;
        this.open--;
      });
      if (window.unstarted-- > 0) queueMicrotask(() => this.dispatchEvent(new Event("error")));
    }
    postMessage(message) {
      asked.push(message.name);
      this.open++;
      if (message.name && message.name === window.breaking?.name && window.breaking.times-- > 0) {
        this.dispatchEvent(new ErrorEvent("error", { message: "out of memory" }));
      } else if (message.name && message.name === window.holding) held.push(() => super.postMessage(message));
      else super.postMessage(message);
    }
    terminate() {
      running.delete(this);
      super.terminate();
    }
  };
}
const hold = (page, name) => page.evaluate((name) => (window.holding = name), name);
const release = (page) =>
  page.evaluate(() => {
    window.holding = undefined;
    for (const send of held.splice(0)) send();
  });
const breaking = (page, name, times) =>
  page.evaluate((breaking) => (window.breaking = breaking), { name, times });
const unstarted = (page, times) => page.evaluate((times) => (window.unstarted = times), times);
const running = (page) => page.evaluate(() => window.running.size);
/** Waits for all answers, since a question that takes long is overtaken by one in another worker. */
const settled = (page) =>
  expect.poll(() => page.evaluate(() => [...window.running].every(({ open }) => open <= 0))).toBe(true);

test.beforeEach(async ({ page }) => {
  await page.addInitScript(watchWorkers);
  await page.reload();
});

test("a file is chosen with the button", async ({ page }) => {
  const choosing = page.waitForEvent("filechooser");
  await page.getByRole("button", { name: "Choose a file" }).click();
  await (await choosing).setFiles(fixture(PROGRAM));
  await expect(page.locator("#overview h2")).toHaveText(PROGRAM);
});

test("the licenses of what the page is made of are a click away", async ({ page, request }) => {
  await openProgram(page);
  await page.getByRole("button", { name: "Keys" }).click();
  const address = await page.getByRole("link", { name: "Licenses" }).evaluate(({ href }) => href);
  const text = await (await request.get(address)).text();
  for (const name of ["vlk", "iced-x86 v", "the Rust standard library", "data about musl"]) expect(text).toContain(name);
});

test("a worker that does not start is started once more", async ({ page }) => {
  await unstarted(page, 1);
  await openProgram(page);
  await openFunction(page, "main");
  await unstarted(page, 4);
  await openProgram(page);
  await expect(page.locator("#start p")).toHaveText("A worker could not be started.");
});

test("the instructions are there before the C", async ({ page }) => {
  await hold(page, "findPart");
  await openProgram(page);
  await find(page, "main");
  await expect(page.locator("#waiting")).toContainText("Preparing the C of all functions");
  await expect(page.locator("#assembly .line").first()).toBeVisible();
  await expect(page.locator("#caller")).toContainText("_start");
  await page.keyboard.press("n");
  await page.locator("#title .edit").fill("begin");
  await page.keyboard.press("Enter");
  await release(page);
  await expect(line(page, "begin(")).toBeVisible();
  await expect(page.locator("#waiting")).toBeHidden();
  await expect.poll(() => running(page)).toBe(2);
});

test("the place in the address waits for the C", async ({ page }) => {
  await openProgram(page);
  await openFunction(page, "main");
  await line(page, "file_size(").click({ position: { x: 90, y: 8 } });
  await expect(page).toHaveURL(/:\d+$/);
  const url = page.url();
  await page.reload();
  await hold(page, "findPart");
  await page.evaluate(() => {
    const title = document.getElementById("title");
    const read = () => document.body.matches(".start") || (window.first ??= title.textContent);
    new MutationObserver(read).observe(document.body, { attributeFilter: ["class"] });
  });
  await openProgram(page);
  await expect(page.locator("#waiting")).toBeVisible();
  expect(await page.evaluate(() => window.first)).toBe("main");
  expect(page.url()).toBe(url);
  await release(page);
  await expect(chosenLine(page)).toContainText("file_size(");
});

test("giving up ends the workers", async ({ page }) => {
  await hold(page, "index");
  await openProgram(page);
  await expect.poll(() => page.evaluate(() => held.length)).toBe(1);
  await page.getByRole("button", { name: "Cancel" }).click();
  await expect(page.getByRole("button", { name: "Choose a file" })).toBeVisible();
  expect(await running(page)).toBe(0);
});

test("a function that fails says so, and the others are shown", async ({ page }) => {
  await openProgram(page);
  await openFunction(page, "report");
  await breaking(page, "body", 2);
  await find(page, "main");
  await expect(page.locator("#code")).toContainText("out of memory");
  await tab(page, "Assembly").click();
  await expect(page.locator("#assembly .line").first()).toBeVisible();
  await openFunction(page, "file_size");
  await openFunction(page, "main");
});

test("C that is written anew waits until a click has ended", async ({ page }) => {
  await openProgram(page);
  await openFunction(page, "main");
  await line(page, "report(").locator(".call").click();
  await settled(page);
  await hold(page, "body");
  await page.keyboard.press("n");
  await page.locator("#code .edit").fill("tell");
  await page.keyboard.press("Enter");
  await expect.poll(() => page.evaluate(() => held.length)).toBe(1);
  const call = line(page, "file_size(").locator(".call", { hasText: "file_size" });
  const before = await call.elementHandle();
  const isShown = () => before.evaluate((item) => item.isConnected);
  await call.hover();
  await page.mouse.down();
  const answers = await page.evaluate(() => window.answers);
  await release(page);
  await expect.poll(() => page.evaluate(() => window.answers)).toBeGreaterThan(answers);
  await page.waitForTimeout(200);
  expect(await isShown()).toBe(true);
  await page.mouse.up();
  await expect.poll(isShown).toBe(false);
  await expect(page.locator("#chosen")).toHaveText("file_size");
  await expect(chosenLine(page)).toContainText("file_size(");
});

test("a function is tried again in a new worker", async ({ page }) => {
  await openProgram(page);
  await openFunction(page, "report");
  await breaking(page, "body", 1);
  await openFunction(page, "main");
  await expect(page.locator("#notice")).toBeHidden();
  expect(await page.evaluate(() => asked.filter((name) => name === "share").length)).toBe(2);
  await expect.poll(() => running(page)).toBe(2);
});

test("what needs no C does not wait for that of another function", async ({ page }) => {
  await openProgram(page);
  await openFunction(page, "report");
  await settled(page);
  await hold(page, "body");
  await find(page, "main");
  await expect(page.locator("#waiting")).toContainText("Writing this function as C");
  await expect.poll(() => page.evaluate(() => held.length)).toBe(1);
  await find(page, "file_size");
  await expect(page.locator("#title")).toHaveText("file_size");
  await expect(page.locator("#assembly .line").first()).toBeVisible();
  await expect(page.locator("#caller")).toContainText("main");
});

test("a function that nobody waits for any more is given up", async ({ page }) => {
  await openProgram(page);
  await openFunction(page, "report");
  await settled(page);
  await hold(page, "body");
  await find(page, "main");
  await expect.poll(() => page.evaluate(() => held.length)).toBe(1);
  await page.evaluate(() => (window.holding = undefined));
  await openFunction(page, "file_size");
  await openFunction(page, "main");
  await expect.poll(() => running(page)).toBe(2);
});

test("a function that nobody waits for any more may still end first", async ({ page }) => {
  await openProgram(page);
  await openFunction(page, "report");
  await settled(page);
  await hold(page, "body");
  await find(page, "main");
  await expect.poll(() => page.evaluate(() => held.length)).toBe(1);
  await hold(page, "share");
  await find(page, "file_size");
  await expect.poll(() => page.evaluate(() => held.length)).toBe(2);
  await page.evaluate(() => held.shift()());
  await expect(page.locator("#code")).toContainText("file_size(");
  await expect.poll(() => running(page)).toBe(2);
});

test("another name is chosen while the uses of one are found", async ({ page }) => {
  await openProgram(page);
  await openFunction(page, "report");
  await settled(page);
  await hold(page, "places");
  await find(page, "gettimeofday");
  await expect(page.locator("#uses .row.heading")).toHaveCount(2);
  await expect.poll(() => page.evaluate(() => held.length)).toBe(1);
  await hold(page, "users");
  await line(page, '"start"').getByText('"start"').click();
  await expect.poll(() => page.evaluate(() => held.length)).toBe(2);
  // The page still answers once the places of the first name are there.
  await page.evaluate(() => {
    held.shift()();
    return new Promise((resolve) => setTimeout(resolve, 300));
  });
  await release(page);
  await expect(page.locator("#uses")).toContainText('"start"');
});

for (const times of [1, 1000]) {
  test(`what a helper fails at is done without it, ${times} times`, async ({ page }) => {
    await breaking(page, "findPart", times);
    await openProgram(page);
    await openFunction(page, "main");
    await expect(page.locator("#notice")).toBeHidden();
    await expect.poll(() => running(page)).toBe(2);
  });
}

test("a file that no module has room for is refused with its size", async ({ page }, testInfo) => {
  const path = testInfo.outputPath("large");
  writeFileSync(path, "");
  truncateSync(path, 2 ** 31);
  const choosing = page.waitForEvent("filechooser");
  await page.getByRole("button", { name: "Choose a file" }).click();
  await (await choosing).setFiles(path);
  await expect(page.locator("#start h1")).toHaveText("This file cannot be shown");
  await expect(page.locator("#start p")).toHaveText(
    "There was not enough memory in the browser for a file of 2,148 MB.",
  );
  rmSync(path);
});

test("a large program says that it takes long", async ({ page }) => {
  await hold(page, "divide");
  await page.evaluate(() => Object.defineProperty(File.prototype, "size", { value: 500 << 20 }));
  await openProgram(page);
  await expect(page.locator("#notice")).toContainText("Preparing its C takes about 5 minutes");
  await release(page);
  await openFunction(page, "main");
  await expect(page.locator("#notice")).toBeHidden();
});

test("a program too large to compare all functions says so before it starts", async ({ page }) => {
  await hold(page, "divide");
  await page.evaluate(() => Object.defineProperty(File.prototype, "size", { value: 2 ** 32 }));
  await openProgram(page);
  await expect(page.locator("#notice")).toContainText("not enough memory to compare all functions");
  await release(page);
  await openFunction(page, "main");
  await expect.poll(() => running(page)).toBe(2);
});

test("a program is shown where the memory is not enough for all functions together", async ({ page }) => {
  await page.route("**/vlk_wasm_bg.wasm", async (route) => {
    const response = await route.fetch();
    await route.fulfill({ response, body: limited(await response.body(), 26 * 16) });
  });
  // All the work is left to the first worker, which the memory is enough for only without it.
  await breaking(page, "findPart", 1000);
  await openProgram(page, "go", "go_probe");
  await openFunction(page, "main::sumSlice", "main_sumSlice");
  await expect(page.locator("#notice")).toContainText("not enough memory to compare all functions");
  await expect(page.locator("#assembly .line").first()).toBeAttached();
  await openFunction(page, "main::add", "main_add");
  await expect.poll(() => running(page)).toBe(2);
});

test("a file with several programs asks for one", async ({ page }) => {
  const parts = [
    [0x0100000c, 0, readFileSync(fixture("universal_arm64.o"))],
    [0x01000007, 3, readFileSync(fixture("universal_x86_64.o"))],
  ];
  const bytes = Buffer.alloc(0x8000);
  bytes.writeUInt32BE(0xcafebabe, 0);
  bytes.writeUInt32BE(parts.length, 4);
  parts.forEach(([type, subtype, content], at) => {
    const from = 0x4000 * (at + 1) - (at ? 0x2000 : 0);
    [type, subtype, from, content.length, 12].forEach((value, field) =>
      bytes.writeUInt32BE(value, 8 + at * 20 + field * 4),
    );
    content.copy(bytes, from);
  });
  await drop(page, "universal.o", bytes);
  await expect(page.locator("#start h1")).toHaveText("This file holds several programs");
  await expect(page.locator("#programs button")).toHaveText(["arm64", "x86-64"]);
  await page.getByRole("button", { name: "x86-64" }).click();
  await expect(page.locator("#format")).toContainText(/x86.64/);
});

test("the example is the module, which is fetched once", async ({ page }) => {
  await page.getByRole("button", { name: "Try an example" }).click();
  await expect(page.locator("#overview h2")).toHaveText("vlk");
  const fetched = await page.evaluate(() => performance.getEntriesByType("resource").map(({ name }) => name));
  expect(fetched.filter((name) => name.endsWith(".wasm"))).toHaveLength(1);
});

test("a long function comes back to the same place", async ({ page }) => {
  await openProgram(page, "long", "rust_probe_stripped");
  const largest = page.getByRole("listbox", { name: "Largest functions" }).getByRole("option");
  await largest.first().click();
  await expect(page.locator("#code .line").first()).toBeAttached();
  // The first line on screen. Lines of a block that is not laid out reach beyond it, but are not painted.
  const place = () =>
    page.evaluate(() => {
      const { left, top, width } = document.getElementById("code").getBoundingClientRect();
      const first = document.elementFromPoint(left + width / 2, top + 2).closest(".line");
      return first && [first.dataset.line, Math.round(first.getBoundingClientRect().top - top)];
    });
  for (const part of [0.13, 0.52, 0.98]) {
    await page.locator("#code").evaluate((code, part) => (code.scrollTop = code.scrollHeight * part), part);
    await expect.poll(async () => String(await place()) === String(await place())).toBe(true);
    await page.waitForTimeout(300);
    const before = await place();
    expect(before).not.toBeNull();
    await page.locator("#file").click();
    await expect(page.locator("#title")).toHaveText("Overview");
    await page.goBack();
    await expect(page.locator("#code")).toBeVisible();
    await expect.poll(place).toEqual(before);
  }
});

test("the last place does not take the focus from what is typed at once", async ({ page }) => {
  await openProgram(page);
  await openFunction(page, "main");
  await page.evaluate(() => {
    let hasBegun = false;
    const watching = new MutationObserver(() => {
      const isOpening = document.body.classList.contains("start");
      hasBegun ||= isOpening;
      if (isOpening || !hasBegun) return;
      watching.disconnect();
      document.getElementById("query").focus();
    });
    watching.observe(document.body, { attributeFilter: ["class"] });
  });
  await openProgram(page);
  await expect(page.locator("#title")).toHaveText("main");
  await expect(page.locator("#code")).toContainText("main(");
  await expect(page.locator("#query")).toBeFocused();
});

test("another file leaves only its own workers", async ({ page }) => {
  await openProgram(page);
  await openFunction(page, "main");
  await openProgram(page);
  await openFunction(page, "report");
  await expect.poll(() => running(page)).toBe(2);
});
