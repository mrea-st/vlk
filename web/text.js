// @ts-check
import { keyOf, note } from "./notes.js";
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

/** A global that the file does not name has a name only in the C. A member is written as .name. */
function nameInCode(ref) {
  if (ref.startsWith(".")) return ref.slice(1);
  const tokens = ref.startsWith("0x") ? state.here?.lines.flatMap(([, , tokens]) => tokens) : undefined;
  return tokens?.find(([, , target]) => target === ref)?.[1] ?? ref;
}

/** Scope, own name or the one given by the reader, and what tells functions of the same name apart. */
export function nameOf(ref, inside = state.here?.address) {
  const { scope = "", own = nameInCode(ref), more = "" } = state.program.things.get(ref) ?? {};
  const given = note(keyOf(ref, inside));
  return { scope, own: given ?? own, more, given: given !== undefined };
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

/** One token of C, with the reader's name in place of the original. */
export function tokenOf([kind, text, ref], inside) {
  if (!kind) return joined(breakable(text));
  const given = ref && note(keyOf(ref, inside));
  const made = document.createElement("span");
  if (KINDS[kind]) made.className = KINDS[kind];
  made.textContent = given ?? text;
  if (ref) made.setAttribute("data-ref", ref);
  if (given) made.classList.add("mine");
  return made;
}

/** The text of the tokens as they are shown, with the places where it may wrap. */
export const textOf = (tokens, inside) =>
  tokens
    .map(([kind, text, ref]) => (kind ? ((ref && note(keyOf(ref, inside))) ?? text) : breakable(text)))
    .join("");

/** A line of C as text, with the names of the reader. */
export const plain = ([, indent, tokens], inside) =>
  " ".repeat(indent) + textOf(tokens, inside).replaceAll(BREAK, "");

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

/** A line of C as an element, for the function around it. */
export const lineIn =
  (address) =>
  ([, indent, tokens], at) => {
    const line = document.createElement("div");
    line.className = "line";
    line.setAttribute("data-line", String(at + 1));
    for (const token of tokens) line.append(tokenOf(token, address));
    if (indent) line.style.setProperty("--in", String(indent));
    return line;
  };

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
