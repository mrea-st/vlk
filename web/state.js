// @ts-check
import { isName } from "./engine.js";
import { everyComment, everyNote, functionsToMove, load, moveTo, moveVariables } from "./notes.js";

/**
 * What is chosen: a name, a line, or a name on a line.
 * `nth` tells which of several places on the line was clicked, `found` the words that were looked for, and
 * `comment` the address of a comment above the line.
 * @typedef {{ ref?: string, line?: number, nth?: number, found?: string, comment?: string }} Chosen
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
 * went on to type or to choose something before it was reached, `changed` the key of a note, or "all",
 * `isRelisted` that what there is in the program is new.
 */
export const view = (draw) => views.push(draw);
export const update = (change = {}) => views.forEach((draw) => draw(change));

/**
 * The reader tells where it stands, so that coming back is exact, writes a function ahead, and waits until
 * no name or comment is being written.
 */
export const reader = { place: () => undefined, write: async (body) => {}, free: async () => {} };

/** What the program does not list: a global without a name, .name for a member, a target, or a word of C. */
export function kindOf(ref) {
  if (ref.startsWith("0x")) return "global";
  if (ref.startsWith(".")) return "member";
  const { kind } = ref.startsWith("{") ? JSON.parse(ref) : {};
  return ["structure", "member"].includes(kind) ? kind : "variable";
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

/** The first line read from the instruction at an address, 0 where there is none. */
const lineAt = (body, address) =>
  lineOf(body, body.assembly.findIndex(([own]) => own === address));

/** Where a comment stands. One whose address belongs to no line is above the function. */
export function commentPlace(body, address) {
  const line = lineAt(body, address);
  const heading = body.lines.findIndex(([mark]) => mark === body.address) + 1;
  return { address, line: line || heading, isAbove: !line };
}

/** The comments in a function, each with its place. */
export function commentsIn(body) {
  const from = BigInt(body.address);
  const to = from + BigInt(state.program.things.get(body.address)?.size || 1);
  const isInside = (address) => from <= BigInt(address) && BigInt(address) < to;
  return everyComment()
    .map(([address, text]) => ({ ...commentPlace(body, address), text }))
    .filter(({ address, line, isAbove }) => line && (!isAbove || isInside(address)));
}

/** The line that another one became when C was written anew, nothing where it is gone. */
export function sameLine(line, before, after) {
  const mark = before.lines[line - 1]?.[0];
  return (mark && after.lines.findIndex(([own]) => own === mark) + 1) || (after.lines[line - 1] && line);
}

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
/** The function whose old names of variables are being moved to their targets. */
let moving;

/** What the page shows, or is about to show. */
const isWanted = (address) =>
  [wanted.address, state.here?.address, state.chosen.ref, moving].includes(address);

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
  // Names may have been given while its lines were made.
  if (body && state.program.isOld(body)) refresh();
}

/** The instructions of a function that waits for its C. */
async function showAssembly(body) {
  body.assembly = await state.program.assembly(body.address).catch(() => []);
  if (state.here === body) update();
}

/**
 * Opens a function, or the overview without one. The place is a name, a line, or the address of an
 * instruction. What is opened from the code of a function follows it in the visited ones.
 */
export function go(address, { ref, line, instruction, found, follows = false, from } = {}) {
  const find = (body) => {
    if (instruction) line = lineAt(body, instruction);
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
  const is = () => state.program === program;
  program.onlisted = () => is() && update({ changed: "all", isRelisted: true });
  const at = isFirst ? (history.state?.at ?? 0) : state.at;
  Object.assign(state, { program, here: null, chosen: {}, stops: [], at, visited: [] });
  load();
  const listed = { isName, isFunction: (address) => program.things.get(address)?.kind === "function" };
  const known = program.identity.then((identity) => (is() ? load(identity, listed) : undefined));
  program.begin(known.then(() => everyNote()));
  // The address of the page was written for the program that was open before.
  const place = isFirst ? placeInUrl() : undefined;
  const shown = show(at, place ?? { address: null, chosen: {} });
  const mine = wanted;
  const last = await known;
  if (!is()) return;
  if (everyNote().length) update({ changed: "all" });
  moveAll();
  await shown;
  if (mine !== wanted) return;
  // The reader may have begun to look for something else by now.
  const from = document.body;
  if (!place?.address && program.things.has(last?.address)) await go(last.address, { line: last.line, from });
  else write();
}

/**
 * After a change of the names, types and comments. A new name is on the page at once, and the C that vlk
 * writes with it follows.
 * @param {string} changed what is drawn at once: the name, ;address for a comment, or "all"
 */
export async function renew(changed) {
  const { program } = state;
  const news = program.setNotes(everyNote());
  update({ changed });
  if (!news) return;
  await reader.free();
  const { here, chosen } = state;
  // A function that is waited for comes with the new names.
  if (state.program !== program || !here || (here.isWaiting && news !== "code")) return;
  if (news !== "code") return refresh();
  const { address, assembly } = here;
  Object.assign(state, { here: without(address, { isWaiting: true, assembly }), chosen: {} });
  update({ changed: "all" });
  refresh(here, chosen);
}

/**
 * Puts the C of the open function as it is now in place of the one on show.
 * @param {import("./engine.js").Body} [before] the C that `chosen` is about, where it is not on show any more
 * @param {Chosen} [chosen]
 */
async function refresh(before, chosen) {
  const { program, here } = state;
  const body = await bodyOf(here.address);
  await reader.write(body);
  await reader.free();
  if (state.here !== here) return;
  if (program.isOld(body)) return refresh(before, chosen);
  chosen ??= state.chosen;
  const line = sameLine(chosen.line, before ?? here, body);
  Object.assign(state, { here: body, chosen: chosen.line && !line ? {} : { ...chosen, line } });
  update({ changed: "all" });
}

/** Whether all that is kept can be saved. */
export const isWhole = () => !moving;

/** The targets of variables whose names were kept by how they were printed are known with the C. */
async function moveAll() {
  const { program } = state;
  for (moving of functionsToMove()) {
    const body = await program.code(moving).catch(() => {});
    if (state.program !== program) return;
    if (body) moveVariables(moving, body.targets, isName);
  }
  if (moving) renew("all");
  moving = undefined;
}
