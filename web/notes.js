// @ts-check
// The names and comments of the reader and the last place, for each program. Another tab may have the same
// program open, so what is kept is read again before each change.
// They are the entries of a project file of vlk, each by its target.
import { keep, kept } from "./storage.js";

/** @typedef {{ target: any, name?: string, c_type?: string, text?: string }} Note */

/** The fields of a target, so that the same target is always the same text. */
const FIELDS = [
  "kind",
  "address",
  "function",
  "name",
  "storage",
  "register",
  "offset",
  "block",
  "statement",
  "place",
  "element",
];
/** What a note may say of its target. */
const SAID = ["name", "c_type", "text"];
export const keyOf = (target) => JSON.stringify(target, FIELDS);

/** @type {string | undefined} nothing until the hash of the file is known, or where it cannot be */
let store;
/** @type {Record<string, Note>} */
let notes = {};
/** The names by what they are the names of: an address, or the target of a variable. */
let names = new Map();
/** The comments by their addresses. */
let comments = new Map();
/** Names of variables that a browser kept by how each was printed, function/v7, until its target is known. */
let printed = {};
/** What each change replaced. */
let past = [];
/** How many changes were made and taken back. */
export let changed = 0;

const refOf = (key, { kind, address }) => (["function", "global"].includes(kind) ? address : key);

function take(some) {
  notes = some;
  const all = Object.entries(notes);
  names = new Map(all.flatMap(([key, { target, name }]) => (name ? [[refOf(key, target), name]] : [])));
  const isComment = ([, { target }]) => target.kind === "comment";
  comments = new Map(all.filter(isComment).map(([, { target, text }]) => [target.address, text]));
}

export const nameOfRef = (ref) => names.get(ref);
/** @returns {string | undefined} the type the reader gave */
export const typeOfTarget = (target) => notes[keyOf(target)]?.c_type;
export const commentAt = (address) => comments.get(address);
export const everyComment = () => [...comments];
export const everyNote = (changes = []) =>
  Object.values({ ...notes, ...Object.fromEntries(changes) }).filter(Boolean);
export const canUndo = () => past.length > 0;

const byTarget = (list) => Object.fromEntries(list.map((note) => [keyOf(note.target), note]));

/** Another tab may have written since. */
const read = () => take({ ...notes, ...byTarget((store && kept(store).annotations) ?? []) });

/** @returns {boolean} whether the browser keeps it */
function put(changes) {
  read();
  const next = { ...notes };
  for (const [key, note] of changes) {
    if (note) next[key] = note;
    else delete next[key];
  }
  take(next);
  const annotations = Object.values(notes);
  return Boolean(store) && keep(store, { ...kept(store), annotations, notes: printed });
}

/** A name kept before vlk was asked whether it takes it. */
const fitting = (name, isName) => {
  const words = name.replace(/\W/g, "_");
  return isName(words) ? words : `name_${words}`;
};

/**
 * @param {string} [identity] of the program; without it, nothing is known of it yet
 * @param {{ isFunction: (address: string) => boolean, isName: (name: string) => boolean }} [program]
 */
export function load(identity, program) {
  store = identity && `vlk-program-${identity}`;
  past = [];
  printed = {};
  const { annotations = [], notes: before = {}, last } = store ? kept(store) : {};
  take(byTarget(annotations));
  // Before there were project files, a name was kept by its address and a comment by the mark of its line:
  // ;address, and ;address.1 for the second line from the same instruction.
  const moved = {};
  for (const [key, text] of Object.entries(before).sort()) {
    const address = key.replace(/^;|\..*/g, "");
    if (key.startsWith(";")) {
      const target = { kind: "comment", address };
      const old = moved[keyOf(target)]?.text;
      moved[keyOf(target)] = { target, text: old ? `${old}; ${text}` : text };
    } else if (key.includes("/")) printed[key] = text;
    else {
      const target = { kind: program.isFunction(address) ? "function" : "global", address };
      moved[keyOf(target)] = { target, name: fitting(text, program.isName) };
    }
  }
  if (Object.keys(moved).length) put(Object.entries(moved));
  return last;
}

/** The functions with variables whose names were kept by how they were printed. */
export const functionsToMove = () => [...new Set(Object.keys(printed).map((key) => key.split("/")[0]))];

/**
 * Moves the names of variables to their targets. One that no target stands for any more stays as a comment.
 * @param {Map<string, string>} variables the target of each printed name
 */
export function moveVariables(address, variables, isName) {
  const changes = new Map();
  for (const [key, text] of Object.entries(printed)) {
    const [inside, name] = key.split("/");
    if (inside !== address) continue;
    delete printed[key];
    const target = variables.get(name);
    // A project file opened meanwhile goes before it.
    if (target && notes[target]) continue;
    if (target) changes.set(target, { target: JSON.parse(target), name: fitting(text, isName) });
    else {
      const comment = { kind: "comment", address };
      const old = changes.get(keyOf(comment))?.text ?? commentAt(address);
      const words = `${name} was named ${text}`;
      changes.set(keyOf(comment), { target: comment, text: old ? `${old}; ${words}` : words });
    }
  }
  put([...changes]);
}

export function moveTo(address, line) {
  if (store) keep(store, { ...kept(store), last: address ? { address, line } : undefined });
}

/** @param {[key: string, note: Note | undefined][]} changes nothing takes the note away */
export function change(changes) {
  changed++;
  read();
  past.push(changes.map(([key]) => [key, notes[key]]));
  return put(changes);
}

/**
 * The changes that a project file makes. What it has for a target is taken in place of what was there.
 * @param {Note[]} list
 */
export function changesOf(list) {
  read();
  const isNew = ([key, note]) => SAID.some((field) => note[field] !== notes[key]?.[field]);
  const changes = Object.entries(byTarget(list)).filter(isNew);
  const replaced = changes.filter(([key]) => notes[key]).length;
  return { changes, added: changes.length - replaced, replaced };
}

/**
 * The change that gives a target a name, a type or a text; an empty one takes it away.
 * @returns {[key: string, note: Note | undefined]}
 */
export function changeOf(target, field, text) {
  const { name, c_type, text: words } = notes[keyOf(target)] ?? {};
  const note = { target, name, c_type, text: words, [field]: text || undefined };
  return [keyOf(target), note.name || note.c_type || note.text ? note : undefined];
}

export function undo() {
  changed++;
  put(past.pop());
}
