// @ts-check
// The two sides of the page: their width, and whether they are open.
import { kind, view } from "./state.js";
import { keep, kept } from "./storage.js";

const LIMITS = { list: [200, 560], about: [280, 900] };
/** What a border that is dragged leaves for the code. */
const CODE = 320;
const narrow = matchMedia("(max-width: 1100px)");
const phone = matchMedia("(max-width: 700px)");
/** Where a side lies over or under the code, it is open only while it is needed. */
const passing = { list: () => narrow.matches, about: () => phone.matches };
const shown = { list: false, about: false };

/** @type {{ list?: number, about?: number, closed: string[] }} */
const sizes = { closed: [], ...kept("vlk-panes") };

function setWidth(name) {
  document.body.style.setProperty(`--${name}`, sizes[name] ? `min(${sizes[name]}px, 100vw - ${CODE}px)` : "");
}

function apply() {
  for (const name of ["list", "about"]) {
    document.body.classList.toggle(name, isOpen(name));
    setWidth(name);
  }
}

function save() {
  apply();
  keep("vlk-panes", sizes);
}

export function isOpen(name) {
  return passing[name]() ? shown[name] : !sizes.closed.includes(name);
}

export function setOpen(name, open) {
  if (isOpen(name) === open) return;
  if (passing[name]()) shown[name] = open;
  else sizes.closed = open ? sizes.closed.filter((other) => other !== name) : [...sizes.closed, name];
  save();
}

/** Opens or closes a side only where it comes and goes; one that was closed on purpose stays closed. */
export function pass(name, open) {
  if (passing[name]()) setOpen(name, open);
}

/** Closes the sides that lie over the code, and tells whether there were any. */
export function closePassing() {
  const over = ["list", "about"].filter((name) => passing[name]() && shown[name]);
  for (const name of over) setOpen(name, false);
  return over.length > 0;
}

for (const button of /** @type {NodeListOf<HTMLElement>} */ (document.querySelectorAll("[data-pane]")))
  button.onclick = () => setOpen(button.dataset.pane, !isOpen(button.dataset.pane));

for (const bar of /** @type {NodeListOf<HTMLElement>} */ (document.querySelectorAll("[role=separator]"))) {
  const name = bar.dataset.size;
  const pane = document.getElementById(name);
  const direction = name === "list" ? 1 : -1;
  const resize = (width) => {
    const [least, most] = LIMITS[name];
    const other = document.getElementById(name === "list" ? "about" : "list").offsetWidth;
    sizes[name] = Math.max(Math.min(width, most, innerWidth - other - CODE), least);
    setWidth(name);
  };
  bar.onpointerdown = (event) => {
    bar.setPointerCapture(event.pointerId);
    const [from, before] = [event.clientX, pane.offsetWidth];
    bar.onpointermove = (move) => resize(before + (move.clientX - from) * direction);
  };
  bar.onlostpointercapture = () => {
    bar.onpointermove = null;
    save();
  };
  bar.ondblclick = () => {
    delete sizes[name];
    save();
  };
  bar.onkeydown = ({ key }) => {
    const step = { ArrowLeft: -16, ArrowRight: 16 }[key];
    if (!step) return;
    resize(pane.offsetWidth + step * direction);
    save();
  };
}
// A function that was opened is read first. With nothing chosen the right side has nothing to say.
view(({ arrived }) => {
  if (arrived) pass("about", false);
  document.body.classList.toggle("bare", kind() === "nothing");
});

narrow.onchange = phone.onchange = apply;
apply();
