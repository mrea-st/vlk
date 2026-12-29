// A classic script in the head, so that the chosen theme is there before the first paint.
try {
  document.documentElement.dataset.theme = JSON.parse(localStorage.getItem("vlk-theme"))?.chosen ?? "";
} catch {
  // The page follows the system.
}

// Where one of its modules cannot be loaded, the page is not there to say so.
const tell = () => {
  document.querySelector("#start h1").textContent = "The page could not be loaded";
  document.querySelector("#start p").textContent = "Load it again.";
  document.querySelector("#start div").hidden = true;
};
addEventListener("error", ({ target }) => target instanceof HTMLScriptElement && addEventListener("load", tell), true);
