// What the tests do with the page.
import { test as base, expect } from "@playwright/test";
import { readFileSync } from "node:fs";
import { fileURLToPath } from "node:url";

export { expect };

/** A small C program with names, imports, two texts and a main function that calls most of the others. */
export const PROGRAM = "library_types_gcc";
export const fixture = (name) => fileURLToPath(new URL(`../../tests/fixtures/${name}`, import.meta.url));

/**
 * What WebKit says of a file that was still loading when the page was left, all of which are of the page's own
 * origin, and where a worker was ended while it loaded what the next one needs too, which is started again.
 */
const LEFT = [
  /^Cannot load .* due to access control checks\.$/,
  // The same where Playwright took what is before the first colon for the name of an error.
  /^\/\S+ due to access control checks\.$/,
  /^Failed to load resource: WebKit encountered an internal error$/,
  /^Importing a module script failed\.$/,
];

/** No test may leave an error in the page. */
export const test = base.extend({
  page: async ({ page }, use) => {
    const errors = [];
    const add = (text) => LEFT.some((known) => known.test(text)) || errors.push(text);
    page.on("pageerror", (error) => add(error.message));
    page.on("console", (message) => message.type() === "error" && add(message.text()));
    await page.goto("/");
    await use(page);
    expect(errors).toEqual([]);
  },
});

/** Drops a file on the page. */
export function drop(page, name, bytes) {
  return page.evaluate(
    ([name, bytes]) => {
      const data = new DataTransfer();
      data.items.add(new File([Uint8Array.from(atob(bytes), (letter) => letter.charCodeAt(0))], name));
      dispatchEvent(new DragEvent("drop", { dataTransfer: data }));
    },
    [name, Buffer.from(bytes).toString("base64")],
  );
}

export const openProgram = (page, name = PROGRAM, content = PROGRAM) =>
  drop(page, name, readFileSync(fixture(content)));

/** Saves what an entry of the menu says. */
export async function save(page, entry) {
  const waiting = page.waitForEvent("download");
  await page.locator("#save").click();
  await page.getByRole("menuitem", { name: entry }).click();
  const file = await waiting;
  return { name: file.suggestedFilename(), text: readFileSync(await file.path(), "utf8") };
}

export async function find(page, words) {
  await page.locator("#query").fill(words);
  await page.locator("#query").press("Enter");
}

/** Opens a function of the program by its name and waits for its C, which may write the name otherwise. */
export async function openFunction(page, name, printed = name) {
  await find(page, name);
  await expect(page.locator("#title")).toHaveText(name);
  await expect(page.locator("#code")).toContainText(`${printed}(`);
}

/** The line of C with the words, outside of what is folded. */
export const line = (page, words) => page.locator("#code .line:visible").filter({ hasText: words }).first();
export const chosenLine = (page) => page.locator("#code .line.current");
export const tab = (page, name) => page.locator("#tabs").getByRole("tab", { name, exact: true });
