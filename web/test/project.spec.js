// Names and comments as a file, which the command line reads and writes too.
import { drop, expect, find, line, openFunction, openProgram, PROGRAM, save, tab, test } from "./page.js";

const SHA = "37180339d6fc1c509ad539985341896fe35a39325900a3bf877ce0e74767ff38";
const FUNCTION = { kind: "function", address: "0x16d0" };
const COMMENT = { kind: "comment", address: "0x1450" };

/** As the command line writes the file. */
const project = (...annotations) =>
  JSON.stringify({ version: 1, binary_sha256: SHA, annotations }, undefined, 2);

const openProject = (page, text, name = `${PROGRAM}.vlk.json`) => drop(page, name, text);
const told = (page) => page.locator("#told [role=status]");
const comments = (page) => page.locator("#code .comment");

async function write(page, key, text) {
  await page.keyboard.press(key);
  await page.locator(".edit").fill(text);
  await page.keyboard.press("Enter");
}
/** Gives what is chosen another name. */
const rename = (page, name) => write(page, "n", name);

// Without one where a test begins anew: WebKit may fail when a page is left while it loads the module.
test.beforeEach(({ page }, { tags }) => tags.includes("@empty") || openProgram(page));

test("what is saved gives another browser the same names", async ({ page }) => {
  await openFunction(page, "main");
  await line(page, "report(").locator(".call").click();
  await rename(page, "tell");
  await line(page, "uint32_t v4").getByText("v4", { exact: true }).click();
  await rename(page, "size");
  await page.keyboard.press(";");
  await page.locator("#code .edit").fill("in bytes");
  await page.keyboard.press("Enter");
  await expect(comments(page)).toHaveText("in bytes");
  await expect(line(page, "uint32_t size = file_size(")).toBeVisible();
  const code = await page.locator("#code").textContent();
  const saved = await save(page, "Names and comments");
  expect(saved.name).toBe(`${PROGRAM}.vlk.json`);

  await page.evaluate(() => localStorage.clear());
  await page.reload();
  await openProgram(page);
  await openFunction(page, "main");
  await expect(line(page, "uint32_t v4")).toBeVisible();
  await openProject(page, saved.text);
  await expect(told(page)).toHaveText("Added 3 names and comments, replaced 0.");
  await expect(line(page, "uint32_t size = file_size(")).toBeVisible();
  expect(await page.locator("#code").textContent()).toBe(code);
});

test("a file of the command line is opened and written alike", async ({ page }) => {
  const text = project({ target: FUNCTION, name: "announce" }, { target: COMMENT, text: "compares both" });
  await openFunction(page, "same_file");
  await openProject(page, text);
  await expect(comments(page)).toHaveText("compares both");
  expect((await save(page, "Names and comments")).text).toBe(text);
  await openFunction(page, "announce");
});

test("a file replaces what it has too, and Undo brings all of it back", async ({ page }) => {
  await openFunction(page, "report");
  await rename(page, "tell");
  await openFunction(page, "file_size");
  await rename(page, "size_of");
  const before = (await save(page, "Names and comments")).text;
  const text = project({ target: FUNCTION, name: "announce" }, { target: COMMENT, text: "compares both" });
  await openProject(page, text);
  await expect(told(page)).toHaveText("Added 1 name or comment, replaced 1.");
  await openFunction(page, "main");
  await expect(line(page, "announce(")).toBeVisible();
  await expect(line(page, "size_of(")).toBeVisible();

  await page.locator("#told").getByRole("button", { name: "Undo" }).click();
  await expect(line(page, "tell(")).toBeVisible();
  await expect(page.locator("#told")).toBeHidden();
  expect((await save(page, "Names and comments")).text).toBe(before);

  await openProject(page, before);
  await expect(told(page)).toHaveText("All names and comments in this file were here already.");
});

test("a file that does not fit is refused and changes nothing", async ({ page }) => {
  await openFunction(page, "report");
  await rename(page, "tell");
  const before = (await save(page, "Names and comments")).text;
  const named = project({ target: FUNCTION, name: "announce" });
  const files = {
    "These names and comments belong to another program.": named.replace(SHA, "0".repeat(64)),
    "This file holds no names and comments of vlk.": '{ "name": "announce" }',
    "This file cannot be used: invalid C identifier: no name.": named.replace("announce", "no name"),
  };
  for (const [reason, text] of Object.entries(files)) {
    await openProject(page, text, "notes.json");
    await expect(told(page)).toHaveText(reason);
    await expect(page.locator("#told button")).toBeHidden();
    await expect(page.locator("#title")).toHaveText("tell");
    expect((await save(page, "Names and comments")).text).toBe(before);
  }
});

test("a file opened right after its program waits for it", { tag: "@empty" }, async ({ page }) => {
  await openProgram(page);
  await openProject(page, project({ target: FUNCTION, name: "announce" }));
  await expect(told(page)).toHaveText("Added 1 name or comment, replaced 0.");
  await openFunction(page, "announce");
});

test("names without their program tell what is missing", { tag: "@empty" }, async ({ page }) => {
  await openProject(page, project({ target: FUNCTION, name: "announce" }));
  await expect(page.getByText("Open their program first.")).toBeVisible();
});

test("a file that changes what is code finds the functions again", async ({ page }) => {
  await openFunction(page, "main");
  await line(page, "report(").click();
  const chosen = await page.locator("#code .current").innerText();
  const waited = page.evaluate(() => {
    const waiting = document.getElementById("waiting");
    return new Promise((resolve) => {
      new MutationObserver(() => !waiting.hidden && resolve(waiting.checkVisibility())).observe(waiting, {
        attributeFilter: ["hidden"],
      });
    });
  });
  await openProject(page, project({ target: { ...COMMENT, kind: "classification" }, text: "data" }));
  await expect(told(page)).toHaveText("Added 1 name or comment, replaced 0.");
  expect(await waited).toBe(true);
  await expect(page.locator("#code .current")).toHaveText(chosen);
  await expect(line(page, "report(")).toBeVisible();
  await find(page, "same_file");
  const listed = page.locator("#results .row", { hasText: /^same_file$/ });
  await expect(listed).toHaveCount(0);
  await page.locator("#told").getByRole("button", { name: "Undo" }).click();
  await expect(listed).toHaveCount(1);
  await openFunction(page, "same_file");
});

test("a structure and a member get names", { tag: "@empty" }, async ({ page }) => {
  await openProgram(page, "structs", "metrics/structs.x86_64.O0.stripped.elf");
  await openFunction(page, "sub_201240");
  await line(page, "sub_201240(").getByText("S_201240_a0", { exact: true }).click();
  await expect(page.locator("#kind")).toHaveText("Structure");
  await tab(page, "Uses").click();
  await expect(page.locator("#uses")).toContainText("sub_201240");
  await rename(page, "rectangle");
  await expect(line(page, "struct rectangle *a0)")).toBeVisible();
  await page.locator("#code summary", { hasText: "Declarations" }).click();
  await line(page, "struct rectangle {").getByText("f_8", { exact: true }).click();
  await rename(page, "right");
  await expect(line(page, "right - a0")).toBeVisible();
});

test("a variable gets another type, one that is refused stays to be corrected", async ({ page }) => {
  await openFunction(page, "main");
  await line(page, "uint32_t v4").getByText("v4", { exact: true }).click();
  await page.keyboard.press("t");
  const field = page.locator("#code .edit");
  await expect(field).toHaveValue("uint32_t");
  await field.fill("quaternion");
  await page.keyboard.press("Enter");
  const reason = () => field.evaluate((input) => input.validationMessage);
  await expect.poll(reason).toBe("Unsupported C type: quaternion.");
  await expect(field).toHaveValue("quaternion");
  await expect(field).toBeFocused();
  await field.fill("int16_t");
  await page.keyboard.press("Enter");
  await expect.poll(reason).toMatch(/^`int16_t` is not applied: .*`v4`, which is `uint32_t`\.$/);
  await field.fill("int32_t");
  await page.keyboard.press("Enter");
  await expect(line(page, "int32_t v4 = ")).not.toContainText("uint32_t v4");
  await expect(field).toHaveCount(0);

  const { text } = await save(page, "Names and comments");
  expect(JSON.parse(text).annotations.map(({ c_type }) => c_type)).toEqual(["int32_t"]);
  await line(page, "int32_t v4").getByText("v4", { exact: true }).click();
  await write(page, "t", "");
  await expect(line(page, "uint32_t v4")).toBeVisible();
  await openProject(page, text);
  await expect(line(page, "uint32_t v4")).toHaveCount(0);
  await page.locator("#told").getByRole("button", { name: "Undo" }).click();
  await expect(line(page, "uint32_t v4")).toBeVisible();
});

test("a comment of an instruction stands at the line read from it", async ({ page }) => {
  await openFunction(page, "same_file");
  // One of the instructions that `return 0;` is read from, and not the last, which gives it its address.
  await openProject(page, project({ target: { ...COMMENT, address: "0x1480" }, text: "the same" }));
  await expect(comments(page)).toHaveText("the same");
  await expect(comments(page).locator("+ .line")).toHaveAttribute("data-line", "8");
  const { text: code } = await save(page, "This function as C");
  expect(code).toContain("\n        /* the same */\n        return 0;\n");

  // Taken away, it can be written again at the same place.
  await comments(page).click();
  await page.locator("#code .edit").fill("");
  await page.keyboard.press("Enter");
  await expect(comments(page)).toHaveCount(0);
  await write(page, ";", "once more");
  await expect(comments(page)).toHaveText("once more");
  const { text } = await save(page, "Names and comments");
  expect(JSON.parse(text).annotations.map(({ target }) => target.address)).toEqual(["0x1480"]);
});

test("a comment without a line stands above the function with its address", async ({ page }) => {
  await openFunction(page, "same_file");
  await openProject(page, project({ target: { ...COMMENT, address: "0x14b4" }, text: "never */ *\\\n/ shown" }));
  await expect(comments(page)).toHaveText("0x14b4never */ *\\\n/ shown");
  await expect(comments(page).locator("+ .line")).toContainText("same_file(");
  const { text } = await save(page, "This function as C");
  expect(text).toMatch(/\/\* 0x14b4: never \* \/ \* \\\n   \/ shown \*\/\n.*same_file\(/);
  await comments(page).click();
  await write(page, ";", "not read");
  await expect(comments(page)).toHaveText("0x14b4not read");
});
