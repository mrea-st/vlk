// A classic script in the head, so that the chosen theme is there before the first paint.
try {
  document.documentElement.dataset.theme = JSON.parse(localStorage.getItem("vlk-theme"))?.chosen ?? "";
} catch {
  // The page follows the system.
}
