// Scrollbars that take up width, which Chromium has outside of macOS and hides in tests.
import { expect, line, openFunction, openProgram, test } from "./page.js";

test.use({ launchOptions: { ignoreDefaultArgs: ["--hide-scrollbars"] } });

test("a list keeps its width when its rows wrap otherwise", async ({ page }) => {
  await page.evaluate(() => {
    const box = document.getElementById("uses");
    const sizes = [];
    new ResizeObserver(([{ contentRect: { width, height } }]) => sizes.push(`${width}x${height}`)).observe(box);
    const now = () => `${box.clientWidth}x${box.clientHeight}`;
    addEventListener("error", ({ message }) => console.error(message, `Told ${sizes.join(", ")}; now ${now()}`));
    const style = document.createElement("style");
    style.textContent = "::-webkit-scrollbar { width: 15px }";
    document.head.append(style);
  });
  await openProgram(page);
  await openFunction(page, "main");
  await line(page, "uint32_t v4").getByText("v4", { exact: true }).click();
  const uses = page.locator("#uses");
  await expect(uses.locator(".row").first()).toBeVisible();
  // The rows just fit. Without a width they are as high as they can be.
  const spare = await uses.evaluate((box) => box.clientHeight - box.lastElementChild.clientHeight);
  await page.setViewportSize({ width: 1470, height: 800 - spare });
  const button = page.locator("[data-pane=about]");
  const nextFrames = () => page.evaluate(() => new Promise((done) => requestAnimationFrame(() => setTimeout(done))));
  await button.click();
  await expect(uses).toBeHidden();
  await nextFrames();
  await button.click();
  await expect(uses).toBeVisible();
  await nextFrames();
});
