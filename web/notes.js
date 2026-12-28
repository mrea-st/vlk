// @ts-check
// The names and comments of the reader and the last place, for each program. Another tab may have the same
// program open, so what is kept is read again before each change.
// Keys: an address for what has one, function/v7 for a variable, ;mark for the comment of a line.
import { keep, kept } from "./storage.js";

/** @type {string | undefined} nothing until the hash of the file is known, or where it cannot be */
let store;
/** @type {Record<string, string>} */
let notes = {};
let past = [];

/** @param {string} [identity] of the program; without it, nothing is known of it yet */
export function load(identity) {
  store = identity && `vlk-program-${identity}`;
  past = [];
  const { notes: written = {}, last } = store ? kept(store) : {};
  notes = written;
  return last;
}

export function moveTo(address, line) {
  if (store) keep(store, { ...kept(store), last: address ? { address, line } : undefined });
}

export const keyOf = (ref, inside) => (ref.startsWith("0x") ? ref : `${inside}/${ref}`);
export const note = (key) => notes[key];
export const everyNote = () => Object.entries(notes);
export const canUndo = () => past.length > 0;

/** @returns {boolean} whether the browser keeps it */
function put(key, text) {
  const before = store ? kept(store) : {};
  notes = { ...notes, ...before.notes };
  if (text) notes[key] = text;
  else delete notes[key];
  return Boolean(store) && keep(store, { ...before, notes });
}

export function setNote(key, text) {
  past.push([key, notes[key]]);
  return put(key, text);
}

export function undo() {
  const [key, text] = past.pop();
  put(key, text);
  return key;
}
