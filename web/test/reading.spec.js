// Reading a program: finding, following, coming back, naming, commenting, copying.
import { chosenLine, drop, expect, find, line, openFunction, save } from "./page.js";
import { openProgram, PROGRAM, tab, test } from "./page.js";

/** The page puts signs without width where C may wrap. */
const plain = (text) => text.replace(/[\u200b\u2060]/g, "");

// Without one where a test begins anew: WebKit may fail when a page is left while it loads the module.
test.beforeEach(({ page }, { tags }) => tags.includes("@empty") || openProgram(page));

test("the overview says what the program is", async ({ page }) => {
  await expect(page.locator("#overview h2")).toHaveText(PROGRAM);
  await expect(page.locator("#format")).toContainText("ELF");
  await expect(page.locator("#overview")).toContainText("What it uses");
  await page.getByRole("button", { name: "Start at main" }).click();
  await expect(page.locator("#title")).toHaveText("main");
});

test("a text leads to the line that uses it", async ({ page }) => {
  await find(page, "%s: %s");
  await expect(page.locator("#title")).toHaveText("report");
  await expect(chosenLine(page)).toContainText("fprintf");
  await expect(chosenLine(page)).toBeInViewport();
});

test("an import leads to a call, not to its declaration", async ({ page }) => {
  await find(page, "gettimeofday");
  await expect(page.locator("#title")).not.toHaveText("Overview");
  await expect(chosenLine(page)).toContainText("gettimeofday(");
  await expect(chosenLine(page)).toContainText("struct timeval");
  await expect(tab(page, "Uses")).toHaveAttribute("aria-selected", "true");
  await expect(page.locator("#uses .row.heading")).toHaveCount(2);
  await expect(page.locator("#uses .row:not(.heading)")).toHaveCount(2);
});

test("a called function is looked at, opened and left again", async ({ page }) => {
  await openFunction(page, "main");
  const call = line(page, "report(").locator(".call", { hasText: "report" });
  await call.click();
  await expect(page.locator("#look")).toContainText("report(");
  await call.dblclick();
  await expect(page.locator("#title")).toHaveText("report");
  await expect(page.locator("#caller")).toContainText("main");
  await expect(page.locator("#caller .call-text")).toContainText("report(");
  await page.keyboard.press("Escape");
  await expect(page.locator("#title")).toHaveText("main");
  await expect(page.locator("#code .chosen")).toHaveText("report");
  await expect(page.locator("#visited .row")).toHaveCount(2);
});

test("instructions belong to lines", async ({ page }) => {
  await openFunction(page, "main");
  await line(page, "file_size(").click({ position: { x: 90, y: 8 } });
  await tab(page, "Assembly").click();
  await expect(page.locator("#assembly .current").first()).toBeInViewport();
  await page.locator("#assembly .line", { hasText: "report" }).click();
  await expect(chosenLine(page)).toContainText("report(");
});

test("a variable gets another name everywhere, and the old one back", async ({ page }) => {
  await openFunction(page, "main");
  const first = page.locator("#code .line:visible [data-ref^='{']", { hasText: /^v\d+$/ }).first();
  const ref = await first.getAttribute("data-ref");
  const name = await first.textContent();
  const places = page.locator(`#code [data-ref='${ref}']`);
  await first.click();
  await page.keyboard.press("n");
  await page.locator("#code .edit").fill("argv");
  await page.keyboard.press("Enter");
  await expect(page.locator("#code .edit")).toBeFocused();
  await page.locator("#code .edit").fill("message");
  await page.keyboard.press("Enter");
  await expect(places).toHaveText(Array(await places.count()).fill("message"));
  await page.keyboard.press("ControlOrMeta+z");
  await expect(places).toHaveText(Array(await places.count()).fill(name));
});

test("a name that vlk takes for no function or variable is refused", async ({ page }) => {
  await openFunction(page, "file_size");
  await page.keyboard.press("n");
  const field = page.locator("#title .edit");
  for (const name of ["_size", "sub_12", "int", "2nd", "a-b"]) {
    await field.fill(name);
    await page.keyboard.press("Enter");
    await expect(field).toBeFocused();
  }
  await field.fill("size_of_file");
  await page.keyboard.press("Enter");
  await expect(page.locator("#title")).toHaveText("size_of_file");
});

test("names and comments stay, are found and are saved", async ({ page }) => {
  await openFunction(page, "main");
  await line(page, "report(").locator(".call").click();
  await page.keyboard.press("n");
  await page.locator(".edit").fill("tell");
  await page.keyboard.press("Enter");
  await line(page, "file_size(").locator(".call", { hasText: "file_size" }).click();
  await page.keyboard.press(";");
  await page.locator("#code .edit").fill("of the program itself");
  await page.keyboard.press("Enter");
  await expect(page.locator("#code .comment")).toHaveText("of the program itself");

  const { text: saved } = await save(page, "This function as C");
  expect(saved).toContain("tell(");
  expect(saved).toMatch(/\/\* of the program itself \*\/\n.*file_size\(/);

  await page.reload();
  await openProgram(page);
  await expect(page.locator("#code .comment")).toHaveText("of the program itself");
  await expect(line(page, "tell(")).toBeVisible();
  await page.locator("#kinds").getByRole("tab", { name: "Notes" }).click();
  await expect(page.locator("#results .row:not(.heading)")).toHaveCount(2);
  await openFunction(page, "tell");
});

/** Opens the program again with what a browser kept before there were project files. */
async function keepAsBefore(page, notes) {
  await page.evaluate((notes) => {
    const [name] = Object.keys(localStorage).filter((name) => name.startsWith("vlk-program-"));
    localStorage.setItem(name, JSON.stringify({ notes }));
  }, notes);
  await page.reload();
  await openProgram(page);
}

test("what a browser kept before stays", async ({ page }) => {
  await openFunction(page, "main");
  await expect(line(page, "uint32_t v4")).toBeVisible();
  await keepAsBefore(page, {
    "0x16d0": "tell",
    "0x1240/v4": "size",
    "0x1240/v99": "gone",
    ";0x1240": "where it begins",
  });
  await openFunction(page, "main");
  await expect(line(page, "uint32_t size = file_size(")).toBeVisible();
  await expect(line(page, "tell(")).toBeVisible();
  await expect(page.locator("#code .comment")).toHaveText("where it begins; v99 was named gone");
  await page.reload();
  await openProgram(page);
  await openFunction(page, "main");
  await expect(line(page, "uint32_t size = file_size(")).toBeVisible();
});

test("lines from one instruction share its comment", async ({ page }) => {
  await openFunction(page, "same_file");
  const comments = page.locator("#code .comment");
  const last = page.locator("#code .line", { hasText: "return 0;" }).last();
  const write = async (text) => {
    await last.click({ position: { x: 90, y: 8 } });
    await page.keyboard.press(";");
    const field = page.locator("#code .edit");
    const before = await field.inputValue();
    await field.fill(text);
    await page.keyboard.press("Enter");
    await expect(comments).toHaveText(text);
    return before;
  };
  expect(await write("nothing found")).toBe("");
  await expect(comments.locator("+ .line")).toHaveText("return 0;");
  const lastLine = await last.getAttribute("data-line");
  await expect(comments.locator("+ .line")).not.toHaveAttribute("data-line", lastLine);
  expect(await write("not the same")).toBe("nothing found");

  // Each of these lines once had a comment of its own.
  await keepAsBefore(page, { ";0x149b": "the first", ";0x149b.2": "the last" });
  await openFunction(page, "same_file");
  await expect(comments).toHaveText("the first; the last");
});

/** Gives the function that main calls first another name. */
async function rename(page, name) {
  await openFunction(page, "report");
  await page.keyboard.press("n");
  await page.locator("#title .edit").fill(name);
  await page.keyboard.press("Enter");
  await expect(page.locator("#title")).toHaveText(name);
}

test("names belong to the content of a file, not to its name", async ({ page }) => {
  await rename(page, "tell");
  await page.reload();
  await openProgram(page, "another name");
  await expect(page.locator("#title")).toHaveText("tell");
  await openProgram(page, "another name", "cold_gcc");
  await expect(page.locator("#title")).toHaveText("Overview");
  await page.locator("#kinds").getByRole("tab", { name: "Notes" }).click();
  await expect(page.locator("#results .row")).toHaveCount(0);
  await openProgram(page);
  await expect(page.locator("#title")).toHaveText("tell");
});

test("two tabs with one program keep the names of both", async ({ page, context }) => {
  await openFunction(page, "main");
  const other = await context.newPage();
  await other.goto("/");
  await openProgram(other);
  await expect(other.locator("#title")).toHaveText("main");
  await rename(other, "tell");
  await openFunction(page, "file_size");
  await page.keyboard.press("n");
  await page.locator("#title .edit").fill("length_of");
  await page.keyboard.press("Enter");
  await expect(page.locator("#title")).toHaveText("length_of");
  await page.reload();
  await openProgram(page);
  await expect(page.locator("#title")).toHaveText("length_of");
  await openFunction(page, "tell");
  await openFunction(page, "length_of");
});

test("the page says where names are not kept", { tag: "@empty" }, async ({ page }) => {
  await page.addInitScript(() => Object.defineProperty(crypto, "subtle", { value: undefined }));
  await page.reload();
  await openProgram(page);
  await rename(page, "tell");
  await expect(page.locator("#unkept")).toBeVisible();
  await openFunction(page, "main");
  await expect(line(page, "tell(")).toBeVisible();
});

test("a member is marked and has uses, but no other name", async ({ page }) => {
  await openProgram(page, "members", "member_types_x64.elf");
  await expect(page.locator("#file")).toHaveText("members");
  await openFunction(page, "read_outer");
  await line(page, "return").locator("[data-ref='.count']").click();
  await expect(page.locator("#kind")).toHaveText("Member");
  await expect(page.locator("#chosen")).toHaveText("count");
  await expect(page.locator("#code .same")).toHaveCount(2);
  await expect(page.locator("#uses .row")).toHaveCount(2);
  await expect(page.locator("#actions [data-action=rename]")).toBeDisabled();
  await page.keyboard.press("n");
  await expect(page.locator(".edit")).toHaveCount(0);
  await page.keyboard.press(";");
  await page.locator("#code .edit").fill("how many");
  await page.keyboard.press("Enter");
  await expect(page.locator("#code .comment")).toHaveText("how many");
});

test("the address of the page is the place", async ({ page, browserName }) => {
  await openFunction(page, "main");
  const address = await page.locator("#address").textContent();
  await line(page, "file_size(").click({ position: { x: 90, y: 8 } });
  const number = await chosenLine(page).getAttribute("data-line");
  await expect(page).toHaveURL(`/#${address}:${number}`);
  await openFunction(page, "report");
  await page.goBack();
  await expect(chosenLine(page)).toContainText("file_size(");
  await page.reload();
  await openProgram(page);
  await expect(chosenLine(page)).toContainText("file_size(");
  await page.goBack();
  // Past a reload Firefox loads the page anew, and no page gets a file back.
  if (browserName === "firefox") return expect(page.locator("#choose")).toBeVisible();
  await expect(page.locator("#title")).toHaveText("Overview");
  await page.goForward();
  await expect(page.locator("#title")).toHaveText("main");
});

test("an address without a function changes nothing", async ({ page }) => {
  await openFunction(page, "main");
  await expect(page).toHaveURL(/#0x/);
  const url = page.url();
  await page.evaluate(() => (location.hash = "#0x99999999"));
  await expect(page).toHaveURL(url);
  await expect(page.locator("#title")).toHaveText("main");
});

test("an address within a function is found in a kernel too", async ({ page }) => {
  // Three functions so near to each other that their addresses are the same as numbers of 53 bits.
  const base = 0xffffffff81000000n;
  const header = [0x10102464c457fn, 0n, 0x1003e0002n, base + 0x80n, 64n, 0n, 0x38004000000000n, 0x400001n];
  const segment = [0x500000001n, 0n, base, base, 0x100n, 0x100n, 0x1000n, 0n];
  const bytes = Buffer.alloc(0x100, 0xcc);
  bytes.set(Buffer.from(new BigUint64Array([...header, ...segment]).buffer));
  bytes.set([0xe8, 0x1b, 0, 0, 0, 0xe8, 0x26, 0, 0, 0, 0xc3], 0x80);
  bytes.set([0x8d, 0x47, 0x01, 0xc3], 0xa0);
  bytes.set([0x8d, 0x47, 0x02, 0xc3], 0xb0);
  await drop(page, "kernel", bytes);
  await expect(page.locator("#file")).toHaveText("kernel");
  await find(page, "ffffffff810000b2");
  await expect(page.locator("#title")).toHaveText("sub_ffffffff810000b0");
});

test("a program may use any number of libraries", async ({ page }) => {
  await page.evaluate(() => {
    const parse = JSON.parse;
    const libraries = Array.from({ length: 300_000 }, (_, at) => [`library ${at}`, 0, []]);
    JSON.parse = (text) => {
      const value = parse(text);
      return value?.libraries ? { ...value, libraries } : value;
    };
  });
  await openProgram(page, "many");
  await expect(page.locator("#overview h2")).toHaveText("many");
  await expect(page.locator("#overview")).toContainText("Show all 300000");
});

test("the search finds lines of the open function", async ({ page }) => {
  await openFunction(page, "main");
  await page.locator("#query").fill("file_size(");
  await expect(page.locator("#results .row").first()).toContainText("In this function");
  await page.locator("#query").press("Enter");
  // The declaration is folded away and comes last.
  await expect(chosenLine(page)).toContainText("argv");
  const found = await page.evaluate(() => [...CSS.highlights.get("found")].map(String));
  expect(found.map(plain)).toEqual(["file_size("]);
  await page.locator("#query").fill("report");
  await expect(page.locator("#results .row").first()).toContainText("Functions");
});

test("what is selected is copied as plain C", async ({ page, browserName }) => {
  await openFunction(page, "main");
  await line(page, "argc > 1").click({ position: { x: 90, y: 8 } });
  await page.keyboard.press(";");
  await page.locator("#code .edit").fill("a note");
  await page.keyboard.press("Enter");
  await page.evaluate(() => {
    addEventListener("copy", (event) => (window.copied = event.clipboardData.getData("text/plain")));
    getSelection().selectAllChildren(document.getElementById("code"));
  });
  // In WebKit on Linux the keys copy only what can be edited: https://bugs.webkit.org/show_bug.cgi?id=322012
  if (browserName === "webkit") await page.evaluate(() => document.execCommand("copy"));
  else await page.keyboard.press("ControlOrMeta+c");
  const copied = await page.evaluate(() => window.copied);
  expect(copied).toMatch(/^int main\(int argc, char \*\*argv\) \{\n {4}\S/);
  expect(copied).toMatch(/\n {4}if \(argc > 1\) \{\n {8}\S.*\n {4}\}\n/);
  expect(copied).toMatch(/\n\}$/);
  expect(copied).not.toMatch(/a note|Declarations|[\u200b\u2060]/);
});

test("the keys reach everything", async ({ page }) => {
  await openFunction(page, "main");
  await page.keyboard.press("ArrowDown");
  await expect(chosenLine(page)).toHaveCount(1);
  await page.keyboard.press("Tab");
  await expect(tab(page, "Assembly")).toHaveAttribute("aria-selected", "true");
  await line(page, "report(").locator(".call").click();
  await page.keyboard.press("x");
  await expect(tab(page, "Callers")).toHaveAttribute("aria-selected", "true");
  await expect(page.locator("#uses .row:not(.heading)")).toContainText("report(");
  await page.keyboard.press("Enter");
  await expect(page.locator("#title")).toHaveText("report");
  await page.keyboard.press("g");
  await expect(page.locator("#query")).toBeFocused();
});

test("widths, theme and closed sides stay", async ({ page }) => {
  await expect(page.locator("#overview h2")).toBeVisible();
  await page.locator("[data-size=list]").focus();
  await page.keyboard.press("ArrowRight");
  await page.locator("[data-pane=about]").click();
  const theme = await page.locator("#theme").getAttribute("aria-label");
  await page.locator("#theme").click();
  await page.reload();
  await openProgram(page);
  await openFunction(page, "main");
  await expect(page.locator("#list")).toHaveCSS("width", "296px");
  await expect(page.locator("#about")).toBeHidden();
  await expect(page.locator("#theme")).not.toHaveAttribute("aria-label", theme);
});

for (const [width, height] of [
  [400, 800],
  [1024, 700],
])
  test(`nothing is cut off at ${width}x${height}`, async ({ page }) => {
    await page.setViewportSize({ width, height });
    await openProgram(page);
    await expect(page.locator("#overview h2")).toBeVisible();
    await page.keyboard.press("g");
    await openFunction(page, "main");
    await line(page, "report(").locator(".call").click();
    await expect(page.locator("#look")).toContainText("report(");
    await expect(page.locator("#code .chosen")).toBeInViewport();
    const wide = await page.evaluate(() =>
      [...document.querySelectorAll("#code, #look, #results, body")]
        .filter((item) => item.scrollWidth > item.clientWidth)
        .map((item) => item.id || item.tagName),
    );
    expect(wide).toEqual([]);
  });

test("a file that is no program is told, and the program is still there", async ({ page }) => {
  await openFunction(page, "main");
  await drop(page, "notes.txt", "Not a program.");
  await expect(page.locator("#start h1")).toHaveText("This file cannot be shown");
  await page.getByRole("button", { name: "Back to the program" }).click();
  await openFunction(page, "report");
});

test("the menu of actions stays open and does what is chosen", async ({ page }) => {
  await openFunction(page, "main");
  await line(page, "uint32_t v4").getByText("v4", { exact: true }).click({ button: "right" });
  await expect(page.locator("#menu")).toBeVisible();
  await page.getByRole("menuitem", { name: "Type" }).click();
  await expect(page.locator("#code .edit")).toHaveValue("uint32_t");
});
