// @ts-check
import { nameOfRef } from "./notes.js";
import { state } from "./state.js";

const BLOCK = 64;
const size = (name) => parseFloat(getComputedStyle(document.documentElement).getPropertyValue(name));
/** The heights that the styles set. */
export const LINE = size("--line");
export const ROW = size("--row");
const KINDS = { k: "keyword", t: "type", f: "call", s: "string", n: "number", c: "quiet" };

export const get = (id) => document.getElementById(id);
export const count = (number, one) => `${number.toLocaleString("en")} ${number === 1 ? one : `${one}s`}`;

/** @returns {HTMLElement} */
export function element(tag, className, ...content) {
  const made = document.createElement(tag);
  if (className) made.className = className;
  made.append(...content.filter((part) => part !== undefined));
  return made;
}

/** A variable, and a global that the file does not name, have a name only in the C. A member is .name. */
function nameInCode(ref) {
  if (ref.startsWith(".")) return ref.slice(1);
  const tokens = state.here?.lines.flatMap(([, , tokens]) => tokens);
  return tokens?.find(([, , target]) => target === ref)?.[1] ?? ref;
}

/** The type that a variable or a global is declared with in the C. An array has none that could be given. */
export function typeInCode(ref) {
  for (const [, , tokens] of state.here?.lines ?? []) {
    const at = tokens.findIndex(([, , target]) => target === ref);
    if (at < 0) continue;
    const before = tokens.slice(0, at);
    const end = before.findLastIndex(([kind, text]) => (kind ? !/[kt]/.test(kind) : /[^\s*]/.test(text)));
    const type = before.slice(end + 1);
    if (!type.some(([kind]) => kind === "t")) continue;
    const isArray = tokens[at + 1]?.[1].startsWith("[");
    return isArray ? "" : type.map(([, text]) => text).join("").trim();
  }
  return "";
}

/** Scope, own name or the one given by the reader, and what tells functions of the same name apart. */
export function nameOf(ref) {
  const own = nameOfRef(ref);
  if (own) return { scope: "", own, more: "", given: true };
  const thing = state.program.things.get(ref) ?? { own: nameInCode(ref) };
  return { scope: "", more: "", given: false, ...thing };
}

/** The parts of a name in their order; where there is no room for all of them, the own name stays. */
export function fullName(ref, order = ["scope", "own", "more"]) {
  const { given, ...parts } = nameOf(ref);
  const made = element("span", "full");
  for (const part of order) {
    if (!parts[part]) continue;
    const text = part === "scope" && part === order[0] ? `${parts.scope}::` : parts[part];
    made.append(element("span", part, element("bdi", "", text)));
    if (part === "own") made.lastChild.classList.toggle("mine", given);
  }
  return made;
}

/** Where C may wrap besides its spaces: after the bracket of a call, before a cast, before a member. */
const BREAKS = /(?<=(?<![\s()*])\()(?!\))|(?<=\))(?=\()|(?<!\.)(?=->|\.)/g;
/** Signs without width, which cost no element: here C may wrap, and here not. What is copied has none. */
export const BREAK = "\u200b";
const JOIN = "\u2060";
export const HIDDEN = new RegExp(`[${BREAK}${JOIN}]`, "g");
const breakable = (text) => text.replace(BREAKS, BREAK);
/** The browser would wrap after every hyphen, also within -> and before a name. */
const joined = (text) => text.replace(/-(?! )/g, `-${JOIN}`);

/** A name just given is not in the C yet. In it, vlk may write name_2 or name.low for one. */
const written = (text, given) =>
  given && !(text.startsWith(given) && /^(_\d+$|\.|$)/.test(text.slice(given.length))) ? given : text;

/** One token of C. */
export function tokenOf([kind, text, ref]) {
  if (!kind) return joined(breakable(text));
  const given = ref && nameOfRef(ref);
  const made = document.createElement("span");
  if (KINDS[kind]) made.className = KINDS[kind];
  made.textContent = written(text, given);
  if (ref) made.setAttribute("data-ref", ref);
  if (given) made.classList.add("mine");
  return made;
}

/** The text of the tokens as they are shown, with the places where it may wrap. */
export const textOf = (tokens) =>
  tokens.map(([kind, text, ref]) => (kind ? written(text, ref && nameOfRef(ref)) : breakable(text))).join("");

/** A line of C as text. */
export const plain = ([, indent, tokens]) => " ".repeat(indent) + textOf(tokens).replaceAll(BREAK, "");

/** Lines in blocks that the browser lays out only when they come into view. */
export function blocks(lines) {
  const made = [];
  for (let at = 0; at < lines.length; at += BLOCK) {
    const part = lines.slice(at, at + BLOCK);
    const block = element("div", "block", ...part);
    block.style.containIntrinsicHeight = `auto ${part.length * LINE}px`;
    made.push(block);
  }
  return made;
}

/** Many elements are made in parts, so that the page answers meanwhile. */
const PART = 2000;
export async function inParts(items, make) {
  const made = [];
  for (let at = 0; at < items.length; at++) {
    if (at % PART === 0 && items.length > PART) await new Promise((next) => setTimeout(next));
    made.push(make(items[at], at));
  }
  return made;
}

/** A line of C as an element. */
export function lineElement([, indent, tokens], at) {
  const line = document.createElement("div");
  line.className = "line";
  line.setAttribute("data-line", String(at + 1));
  for (const token of tokens) line.append(tokenOf(token));
  if (indent) line.style.setProperty("--in", String(indent));
  return line;
}

/** The lines of a function, or the first of them, in blocks and folds. */
export function folded(lines, { folds }) {
  const content = [];
  let at = 0;
  for (const [from, to, name] of folds.filter(([from]) => from < lines.length)) {
    content.push(...blocks(lines.slice(at, from)));
    const summary = element("summary", "", name, element("small", "", count(to - from, "line")));
    content.push(element("details", "", summary, ...blocks(lines.slice(from, to))));
    at = to;
  }
  content.push(...blocks(lines.slice(at)));
  return content;
}
