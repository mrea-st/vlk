// @ts-check
// Everything that can be done with what is chosen: one table for buttons, menu, keys and the list of keys.
import { showUses, switchAssembly, usesTab } from "./about.js";
import { startSearch } from "./find.js";
import { canUndo, change, changeOf, undo } from "./notes.js";
import { closePassing } from "./panes.js";
import { canComment, canRename, canType, comment, rename, retype } from "./reader.js";
import { go, kind, renew, state, view } from "./state.js";
import { element, get } from "./text.js";

const mac = navigator.platform.startsWith("Mac");

/** @param {Promise<{ target: any, field: string, text?: string, changed: string }>} writing */
const write = async (writing) => {
  const { program } = state;
  const { target, field, text, changed } = await writing;
  if (text === undefined) return;
  await program.begun;
  // Another program may have been opened while it was written.
  if (state.program !== program) return;
  get("unkept").hidden = change([changeOf(target, field, text)]);
  renew(changed);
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
    can: canRename,
    run: () => write(rename()),
  },
  type: { label: "Type", key: "t", can: canType, run: () => write(retype()) },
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
    run: () => {
      undo();
      renew("all");
    },
  },
};
const inMenu = ["open", "rename", "type", "comment", "callers", "assembly"];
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
export async function openMenu({ clientX, clientY, buttons }) {
  // On some systems it is asked for when the button goes down, and going up would close it again.
  if (buttons) await new Promise((next) => addEventListener("mouseup", next, { once: true }));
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
for (const menu of /** @type {NodeListOf<HTMLElement>} */ (document.querySelectorAll("[role=menu]"))) {
  menu.onclick = () => menu.hidePopover();
  menu.onkeydown = ({ key }) => {
    const step = { ArrowDown: 1, ArrowUp: -1 }[key];
    if (!step) return;
    const items = [...menu.querySelectorAll("button:enabled")];
    const next = (items.indexOf(document.activeElement) + step) % items.length;
    /** @type {HTMLElement} */ (items.at(next)).focus();
  };
}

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
