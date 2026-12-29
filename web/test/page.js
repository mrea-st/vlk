// What the tests do with the page.
import { test as base, expect } from "@playwright/test";
import { readFileSync } from "node:fs";
import { fileURLToPath } from "node:url";

export { expect };

/** A small C program with names, imports, two texts and a main function that calls most of the others. */
export const PROGRAM = "library_types_gcc";
export const fixture = (name) => fileURLToPath(new URL(`../../tests/fixtures/${name}`, import.meta.url));

/** What WebKit says of a file that was still loading when the page was left: all are of the page's own origin. */
const LEFT = /^Cannot load .* due to access control checks\.$/;

/** No test may leave an error in the page. */
export const test = base.extend({
  page: async ({ page }, use) => {
    const errors = [];
    page.on("pageerror", (error) => errors.push(error.message));
    page.on("console", (message) => {
      if (message.type() === "error" && !LEFT.test(message.text())) errors.push(message.text());
    });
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
