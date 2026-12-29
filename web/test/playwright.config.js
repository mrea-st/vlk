import { defineConfig } from "@playwright/test";

// The page as crates/wasm/build.mjs leaves it, or the one in the directory that VLK_PAGE names.
const PORT = 8791;

export default defineConfig({
  outputDir: "../../target/page-tests",
  forbidOnly: Boolean(process.env.CI),
  // Every page runs several workers of its own.
  workers: process.env.CI ? 2 : 1,
  timeout: 120_000,
  expect: { timeout: 60_000 },
  use: {
    baseURL: `http://127.0.0.1:${PORT}`,
    viewport: { width: 1470, height: 800 },
    // Only the tests of the page without a network let it keep its files.
    serviceWorkers: "block",
  },
  webServer: { command: `node serve.js ${PORT}`, port: PORT },
  projects: [
    { name: "chromium", use: { browserName: "chromium" } },
    { name: "firefox", use: { browserName: "firefox" } },
    { name: "webkit", use: { browserName: "webkit" } },
  ],
});
