// @ts-check
// Everything that can be done with what is chosen: one table for buttons, menu, keys and the list of keys.
import { showUses, switchAssembly, usesTab } from "./about.js";
import { startSearch } from "./find.js";
import { canUndo, setNote, undo } from "./notes.js";
import { closePassing } from "./panes.js";
import { canComment, comment, rename } from "./reader.js";
import { go, kind, state, update, view } from "./state.js";
import { element, get } from "./text.js";

const mac = navigator.platform.startsWith("Mac");

const write = async (written) => {
  const { key, text } = await written;
  if (text === undefined) return;
  await state.program.identity;
  get("unkept").hidden = setNote(key, text);
  update({ changed: key });
};

/**
 * `key` is the name of the key in events, `shown` how it is written where that is not the same.
 * @typedef {{ label: string, key?: string, shown?: string, can: () => boolean, run: () => void }} Action
 * @type {Record<string, Action>}
 */
export const actions = {
  open: {
    label: "Open",
    key: "Enter",
    shown: "↩",
    can: () => kind() === "function",
    run: () => go(state.chosen.ref, { follows: true }),
  },
  rename: {
    label: "Rename",
    key: "n",
    can: () => ["open", "function", "variable", "global"].includes(kind()),
    run: () => write(rename()),
  },
  comment: { label: "Comment", key: ";", can: canComment, run: () => write(comment()) },
  callers: {
    get label() {
      return usesTab();
    },
    key: "x",
    can: () => kind() !== "nothing",
    run: showUses,
  },
  assembly: { label: "Assembly", key: "Tab", can: () => Boolean(state.here), run: switchAssembly },
  search: { label: "Search", key: "g", can: () => true, run: startSearch },
  back: {
    label: "Back",
    key: "Escape",
    shown: "Esc",
    can: () => state.at > 0,
    run: () => history.back(),
  },
  forward: {
    label: "Forward",
    can: () => state.at < state.stops.length - 1,
    run: () => history.forward(),
  },
  undo: {
    label: "Undo",
    shown: mac ? "⌘Z" : "Ctrl Z",
    can: canUndo,
    run: () => update({ changed: undo() }),
  },
};
const inMenu = ["open", "rename", "comment", "callers", "assembly"];
const keyText = ({ key, shown }) => shown ?? (key?.length === 1 ? key.toUpperCase() : key);

export function run(name) {
  if (actions[name].can()) actions[name].run();
}

function fill(button, name) {
  const action = actions[name];
  if (button.classList.contains("icon")) {
    button.ariaLabel = action.label;
    button.title = [action.label, keyText(action)].filter(Boolean).join("  ");
  } else button.append(action.label, element("kbd", "", keyText(action)));
  button.onclick = () => run(name);
}

const buttons = /** @type {NodeListOf<HTMLButtonElement>} */ (document.querySelectorAll("[data-action]"));
for (const button of buttons) fill(button, button.dataset.action);
view(() => {
  for (const button of buttons) button.disabled = !actions[button.dataset.action].can();
});

// Keys

document.addEventListener("keydown", (event) => {
  const target = /** @type {HTMLElement} */ (event.target);
  if (document.body.classList.contains("start") || target.matches("input")) return;
  const modified = event.metaKey || event.ctrlKey || event.altKey;
  if (event.key === "z" && (event.metaKey || event.ctrlKey) && !event.shiftKey) run("undo");
  else if (modified || (event.key === "Enter" && target.matches("button, summary"))) return;
  // Tab moves the focus as everywhere, except out of the text, where it switches to the assembly.
  else if (event.key === "Tab" && (event.shiftKey || !target.matches("body, .text"))) return;
  else if (event.key === "Escape" && document.querySelector(":popover-open")) return;
  else if (event.key === "Escape" && closePassing()) get("code").focus();
  else {
    const key = event.key.length === 1 ? event.key.toLowerCase() : event.key;
    const name = Object.keys(actions).find((name) => actions[name].key === key);
    if (!name) return;
    menu.hidePopover();
    run(name);
  }
  event.preventDefault();
});

// Menu

const menu = get("menu");
export function openMenu({ clientX, clientY }) {
  menu.replaceChildren(
    ...inMenu.map((name) => {
      const button = /** @type {HTMLButtonElement} */ (element("button", ""));
      fill(button, name);
      button.role = "menuitem";
      button.disabled = !actions[name].can();
      return button;
    }),
  );
  menu.showPopover();
  menu.style.left = `${Math.min(clientX, innerWidth - menu.offsetWidth - 8)}px`;
  menu.style.top = `${Math.min(clientY, innerHeight - menu.offsetHeight - 8)}px`;
  menu.querySelector("button:enabled")?.focus();
}
menu.onclick = () => menu.hidePopover();
menu.onkeydown = ({ key }) => {
  const step = { ArrowDown: 1, ArrowUp: -1 }[key];
  if (!step) return;
  const items = [...menu.querySelectorAll("button:enabled")];
  const next = (items.indexOf(document.activeElement) + step) % items.length;
  /** @type {HTMLElement} */ (items.at(next)).focus();
};

// The list of keys

const help = [
  ["Choose a name or a line", "Click"],
  ["Open a function, rename a variable", "Double click"],
  ["All actions for a name", "Right click"],
  ["Next line, next name", "Arrows"],
  ...Object.values(actions)
    .filter(keyText)
    .map((action) => [action.label, keyText(action)]),
];
const list = document.querySelector("#help dl");
for (const [what, key] of help) list.append(element("dt", "", what), element("dd", "", key));
