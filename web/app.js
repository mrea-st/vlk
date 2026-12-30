// @ts-check
import "./overview.js";
import { lineOfRow } from "./about.js";
import { openMenu, run } from "./actions.js";
import { open } from "./engine.js";
import { note } from "./notes.js";
import { pass } from "./panes.js";
import { drawWaiting, pick, reveal, step } from "./reader.js";
import { choose, go, kind, start, state, view } from "./state.js";
import { keep } from "./storage.js";
import { element, get, plain } from "./text.js";

const page = document.body;

// Start

const FIRST = { title: "Open a program to read it as C", text: "Drop a file here, or choose one." };

/** @param {{ title: string, text: string, busy?: boolean }} screen */
function showStart({ title, text, busy = false }) {
  page.classList.add("start");
  get("start").classList.toggle("busy", busy);
  get("start").querySelector("h1").textContent = title;
  get("start").querySelector("p").textContent = text;
  get("programs").replaceChildren();
  get("choose").hidden = get("example").hidden = busy;
  get("cancel").hidden = !busy && !state.program;
  get("cancel").textContent = busy ? "Cancel" : "Back to the program";
  document.title = "vlk";
}

/** One file can hold the same program for several processors. */
function chooseProgram(architectures, signal) {
  showStart({ title: "This file holds several programs", text: "Choose the one to open.", busy: true });
  return new Promise((resolve, reject) => {
    signal.onabort = () => reject(signal.reason);
    const buttons = architectures.map((name) => {
      const button = element("button", "framed", name.replace("_", "-"));
      button.onclick = () => resolve(name);
      return button;
    });
    get("programs").replaceChildren(...buttons);
    buttons[0].focus();
  });
}

/** The opening under way, which ends when it is given up or another file is opened. */
let opening = new AbortController();

async function openFile(file) {
  opening.abort();
  opening = new AbortController();
  const { signal } = opening;
  const showReading = () =>
    showStart({ title: `Reading ${file?.name ?? "the example"}`, text: "Finding its functions", busy: true });
  const choose = async (architectures) => {
    const chosen = await chooseProgram(architectures, signal);
    showReading();
    return chosen;
  };
  showReading();
  try {
    const program = await open(file, choose, signal);
    program.onprogress = drawWaiting;
    state.program?.close();
    await start(program, () => signal.aborted || showProgram());
    // From now on the page opens without a network, where the browser and the server allow it.
    navigator.serviceWorker?.register("offline.js").catch(() => {});
  } catch (error) {
    if (!signal.aborted) showStart({ title: "This file cannot be shown", text: error.message });
  }
}

function showProgram() {
  page.classList.remove("start");
  document.title = `${state.program.name} - vlk`;
}

showStart(FIRST);

function chooseFile() {
  const input = document.createElement("input");
  input.type = "file";
  input.onchange = () => openFile(input.files[0]);
  input.click();
}
get("open").onclick = get("choose").onclick = chooseFile;
get("example").onclick = () => openFile();
get("cancel").onclick = () => {
  opening.abort();
  if (state.program) showProgram();
  else showStart(FIRST);
};
addEventListener("dragover", (event) => {
  event.preventDefault();
  page.classList.add("over");
});
addEventListener("dragleave", () => page.classList.remove("over"));
addEventListener("drop", (event) => {
  event.preventDefault();
  page.classList.remove("over");
  if (event.dataTransfer.files.length) openFile(event.dataTransfer.files[0]);
});

// Top

get("file").onclick = () => go(null);
view(() => {
  get("file").textContent = state.program.name;
  get("format").textContent = state.program.format;
  get("save").toggleAttribute("disabled", !state.here || state.here.isWaiting);
});

const root = document.documentElement;
const system = matchMedia("(prefers-color-scheme: dark)");
const isDark = () => (root.dataset.theme || (system.matches ? "dark" : "light")) === "dark";

/** The button shows what it leads to. */
function showTheme() {
  const button = get("theme");
  button.querySelector("use").setAttribute("href", isDark() ? "#i-sun" : "#i-moon");
  button.title = button.ariaLabel = isDark() ? "Light theme" : "Dark theme";
}
get("theme").onclick = () => {
  root.dataset.theme = isDark() ? "light" : "dark";
  keep("vlk-theme", { chosen: root.dataset.theme });
  showTheme();
};
system.onchange = showTheme;
showTheme();

get("save").onclick = () => {
  const { address, lines } = state.here;
  const text = lines.flatMap((line) => {
    const [mark, indent] = line;
    const written = mark && note(`;${mark}`);
    const code = plain(line, address);
    return written ? [`${" ".repeat(indent)}/* ${written.replaceAll("*/", "* /")} */`, code] : [code];
  });
  const link = document.createElement("a");
  link.href = URL.createObjectURL(new Blob([`${text.join("\n")}\n`], { type: "text/x-c" }));
  link.download = `${state.program.name}-${address}.c`;
  link.click();
  URL.revokeObjectURL(link.href);
};

// The code

const code = get("code");

function chooseIn(event) {
  const chosen = pick(event);
  if (!chosen || !getSelection().isCollapsed) return false;
  pass("about", true);
  choose(chosen);
  if (page.classList.contains("about")) reveal();
  return true;
}

code.onclick = (event) => {
  const comment = event.target.closest(".comment");
  if (comment && !event.target.matches("input")) {
    choose({ line: Number(comment.dataset.for) });
    run("comment");
  } else chooseIn(event);
};
code.onmousedown = (event) => {
  if (event.detail > 1) event.preventDefault();
};
code.ondblclick = ({ target }) => {
  if (target.closest("[data-ref]")) run(kind() === "function" ? "open" : "rename");
};
code.oncontextmenu = (event) => {
  if (!chooseIn(event)) return;
  event.preventDefault();
  openMenu(event);
};
const ARROWS = { ArrowDown: [1, 0], ArrowUp: [-1, 0], ArrowRight: [0, 1], ArrowLeft: [0, -1] };
code.onkeydown = (event) => {
  const arrow = ARROWS[event.key];
  if (!arrow || event.altKey || event.metaKey) return;
  event.preventDefault();
  step(...arrow);
};

get("look").onclick = get("look").ondblclick = ({ type, target }) => {
  const ref = target.closest("[data-ref^='0x']")?.dataset.ref;
  if (!ref) return;
  if (type === "click") choose({ ref, line: state.chosen.line });
  else run("open");
};

get("assembly").onclick = ({ target }) => {
  const row = target.closest(".line");
  const line = row && lineOfRow(row);
  if (!line) return;
  choose({ line });
  reveal();
};
