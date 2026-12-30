// @ts-check
import { everyNote, load, moveTo } from "./notes.js";

/**
 * What is chosen: a name, a line, or a name on a line.
 * `nth` tells which of several places on the line was clicked, `found` the words that were looked for.
 * @typedef {{ ref?: string, line?: number, nth?: number, found?: string }} Chosen
 * `find` tells what is chosen at a stop, once its code is there.
 * @typedef {{ address: string | null, chosen: Chosen, place?: object, find?: (body: object) => Chosen }} Stop
 */

export const state = {
  /** @type {import("./engine.js").Program} */ program: null,
  /** @type {import("./engine.js").Body} the function on screen, nothing on the overview */ here: null,
  /** @type {Chosen} */ chosen: {},
  /** @type {Stop[]} */ stops: [],
  at: -1,
  /** @type {{ address: string, depth: number }[]} */ visited: [],
};

const views = [];
/**
 * Every part of the page draws itself from the state. A change says what is new: `opened` that the program
 * is, `arrived` is the stop just reached, `isLate` that only its code is new, `isElsewhere` that the reader
 * went on to type or to choose something before it was reached, `changed` the key of a note, or "all".
 */
export const view = (draw) => views.push(draw);
export const update = (change = {}) => views.forEach((draw) => draw(change));

/** The reader tells where it stands, so that coming back is exact, and writes a function ahead. */
export const reader = { place: () => undefined, write: async (body) => {} };

/** What the program does not list: a global without a name, .name for a member, or a variable. */
function kindOf(ref) {
  if (ref.startsWith("0x")) return "global";
  return ref.startsWith(".") ? "member" : "variable";
}

/** What the right side is about: the open function where nothing else is chosen. */
export function kind() {
  const { ref, line } = state.chosen;
  if (ref && ref !== state.here?.address) return state.program.things.get(ref)?.kind ?? kindOf(ref);
  if (line && !ref) return "line";
  return state.here ? "open" : "nothing";
}

/** Going through lines with the arrows writes the place only where it ends. */
export function choose(chosen) {
  state.chosen = chosen;
  clearTimeout(writing);
  writing = setTimeout(write, 200);
  update();
}

/** The number of the line that an instruction belongs to. */
export const lineOf = (body, instruction) =>
  body.lines.findIndex(([, , , range]) => range && range[0] <= instruction && instruction < range[1]) + 1;

/** A use comes before what is folded away, such as the declaration. */
function firstLineWith(ref, { lines, folds }) {
  const isIn = ([, , tokens]) => tokens.some(([, , target]) => target === ref);
  const isFolded = (at) => folds.some(([from, to]) => from <= at && at < to);
  const used = lines.findIndex((line, at) => isIn(line) && !isFolded(at));
  return (used < 0 ? lines.findIndex(isIn) : used) + 1;
}

/** A function without its C. */
const without = (address, rest) => ({ address, lines: [], folds: [], calls: [], assembly: [], ...rest });

/** Where there is no code to show: the instructions, and the reason in its place. */
export const bodyOf = (address) =>
  state.program.code(address).catch(async ({ message }) => {
    const assembly = await state.program.assembly(address).catch(() => []);
    return without(address, { lines: [[null, 0, [["c", message]]]], assembly });
  });

/** The last stop that was asked for, so that a slow answer never replaces a later one. */
let wanted = {};
let writing;

/** What the page shows, or is about to show. */
const isWanted = (address) => [wanted.address, state.here?.address, state.chosen.ref].includes(address);

/** Puts a program that was just opened on the page, together with its first stop. */
let present;
function arrive(change) {
  present?.();
  update({ ...change, opened: Boolean(present) });
  present = undefined;
}

/** The address of the page names the function and the line; nothing names the overview. */
const urlOf = (address, line) =>
  address ? `#${address}${line ? `:${line}` : ""}` : location.pathname + location.search;

/** @returns {Stop | undefined} nothing where the program has no such place */
function placeInUrl() {
  if (!location.hash) return { address: null, chosen: {} };
  const [, address, line] = location.hash.match(/^#(0x[0-9a-f]+)(?::(\d+))?$/) ?? [];
  if (state.program.things.get(address)?.kind !== "function") return undefined;
  return { address, chosen: { line: Number(line) || undefined } };
}

/** The place in the address of the page, and for the next opening of the same program. */
function write() {
  clearTimeout(writing);
  const { here, chosen, at } = state;
  if (here?.isWaiting) return;
  history.replaceState({ at }, "", urlOf(here?.address, chosen.line));
  moveTo(here?.address, chosen.line);
}

function leave() {
  const stop = state.stops[state.at];
  if (stop && !state.here?.isWaiting) Object.assign(stop, { chosen: state.chosen, place: reader.place() });
}

/** Code that takes longer than this is waited for with the instructions on show. */
const SOON = 100;

/**
 * Shows a stop. A new one follows the present one.
 * @param {Stop} stop
 * @param {{ isNew?: boolean, follows?: boolean, from?: Element | null }} [how] `from` had the focus when it
 *   was asked for
 */
async function show(at, stop, { isNew = false, follows = false, from = document.activeElement } = {}) {
  const { address } = stop;
  const mine = (wanted = { address });
  clearTimeout(writing);
  const code = address ? bodyOf(address) : null;
  const soon = new Promise((resolve) => setTimeout(resolve, SOON));
  let body = await Promise.race([code, soon]);
  const isLate = body === undefined;
  if (body) await reader.write(body);
  if (isLate) body = without(address, { isWaiting: true });
  if (mine !== wanted) return;
  leave();
  if (address) visit(address, follows ? state.here?.address : undefined);
  if (isNew) {
    write();
    state.stops.length = at;
    history.pushState({ at }, "", urlOf(address, stop.chosen.line));
  }
  state.stops[at] = stop;
  const isElsewhere = ![from, document.body].includes(document.activeElement);
  if (isLate) {
    Object.assign(state, { at, here: body, chosen: {} });
    arrive({ arrived: stop, isElsewhere });
    showAssembly(body);
    body = await code;
    await reader.write(body);
    if (mine !== wanted) return;
  }
  if (stop.find) stop.chosen = stop.find(body);
  delete stop.find;
  if (body && stop.chosen.line > body.lines.length) stop.chosen = {};
  Object.assign(state, { at, here: body, chosen: stop.chosen });
  write();
  arrive({ arrived: stop, isLate, isElsewhere });
}

/** The instructions of a function that waits for its C. */
async function showAssembly(body) {
  body.assembly = await state.program.assembly(body.address).catch(() => []);
  if (state.here === body) update();
}

/**
 * Opens a function, or the overview without one. The place is a name, a line, a mark that a line carries, or
 * the address of an instruction. What is opened from the code of a function follows it in the visited ones.
 */
export function go(address, { ref, line, mark, instruction, found, follows = false, from } = {}) {
  const find = (body) => {
    if (instruction) line = lineOf(body, body.assembly.findIndex(([at]) => at === instruction));
    else if (mark) line = body.lines.findIndex(([own]) => own === mark) + 1;
    else if (ref) line ??= firstLineWith(ref, body);
    return { ref, line: line || undefined, found };
  };
  return show(state.at + 1, { address, chosen: { line }, find }, { isNew: true, follows, from });
}

function visit(address, before) {
  if (state.visited.some((item) => item.address === address)) return;
  const parent = state.visited.findIndex((item) => item.address === before);
  const depth = parent < 0 ? 0 : state.visited[parent].depth + 1;
  let at = parent < 0 ? state.visited.length : parent + 1;
  while (parent >= 0 && state.visited[at]?.depth >= depth) at++;
  state.visited.splice(at, 0, { address, depth });
}

addEventListener("popstate", ({ state: entry }) => {
  if (!state.program) return;
  const at = entry?.at ?? state.at + 1;
  const stop = state.stops[at] ?? placeInUrl();
  if (stop) show(at, stop);
  else write();
});

/** @param {() => unknown} makeVisible called before it is drawn: only what is on the page can be measured */
export async function start(program, makeVisible) {
  const isFirst = !state.program;
  present = makeVisible;
  program.isWanted = isWanted;
  const at = isFirst ? (history.state?.at ?? 0) : state.at;
  Object.assign(state, { program, here: null, chosen: {}, stops: [], at, visited: [] });
  load();
  // The address of the page was written for the program that was open before.
  const place = isFirst ? placeInUrl() : undefined;
  const shown = show(at, place ?? { address: null, chosen: {} });
  const mine = wanted;
  const identity = await program.identity;
  if (state.program !== program) return;
  const last = load(identity);
  if (everyNote().length) update({ changed: "all" });
  await shown;
  if (mine !== wanted) return;
  // The reader may have begun to look for something else by now.
  const from = document.body;
  if (!place?.address && program.things.has(last?.address)) await go(last.address, { line: last.line, from });
  else write();
}
