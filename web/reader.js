// @ts-check
// The middle: the C of the open function, its marks, and the names and comments written into it.
import { showCallersHere } from "./about.js";
import { isName } from "./engine.js";
import { changeOf, commentAt, everyNote, typeOfTarget } from "./notes.js";
import { setOpen } from "./panes.js";
import { choose, commentPlace, commentsIn, go, kind, kindOf } from "./state.js";
import { reader, sameLine, state, view } from "./state.js";
import { HIDDEN, count, element, folded, fullName, get, inParts, lineElement } from "./text.js";
import { nameOf, textOf, tokenOf, typeInCode } from "./text.js";

const code = get("code");

/** @type {import("./engine.js").Body} the function whose code is drawn, also while the overview is on show */
let drawn;
/** @type {HTMLElement[]} */
let lines = [];
/** @type {HTMLElement[]} */
let marked = [];

view(({ opened, arrived, isLate, isElsewhere, changed }) => {
  const { here } = state;
  if (opened) {
    draw({ lines: [], folds: [] });
    near = [];
    get("caller").replaceChildren();
  }
  get("caller").hidden = get("address").hidden = !here;
  code.hidden = !here || here.isWaiting;
  drawWaiting();
  if (changed) written = undefined;
  if (changed && drawn) patch(changed);
  if (!here) get("title").replaceChildren("Overview");
  else if (arrived || changed) {
    if (drawn !== here) draw(here);
    get("title").replaceChildren(fullName(here.address));
    get("title").title = get("title").textContent;
    get("address").textContent = here.address;
    drawCaller(here);
  }
  mark();
  if (!arrived || !here) return;
  if (!here.isWaiting) arrive(arrived.place, isLate || isElsewhere);
  else if (!isElsewhere) /** @type {HTMLElement} */ (document.activeElement).blur();
});

const large = (minutes) =>
  `This is a large program. Preparing its C takes about ${minutes} minutes and a lot of memory.`;
const ALONE =
  "There is not enough memory to compare all functions. The C of each has only the types it shows itself.";

/** What is done before the first function can be shown, and then the function itself. */
export function drawWaiting() {
  const { here, program } = state;
  const isPrepared = program.progress === 1;
  let notice = "";
  if (program.isAlone) notice = ALONE;
  else if (program.isLarge && !isPrepared) notice = large(program.minutes);
  if (get("notice").textContent !== notice) get("notice").textContent = notice;
  get("notice").hidden = !notice;
  get("waiting").hidden = !here?.isWaiting;
  if (!here?.isWaiting) return;
  const words = isPrepared ? "Writing this function as C" : "Preparing the C of all functions";
  const [text, bar] = get("waiting").children;
  if (text.textContent !== words) text.textContent = words;
  /** @type {HTMLElement} */ (bar).hidden = isPrepared;
  /** @type {HTMLProgressElement} */ (bar).value = program.progress;
}

/** Lines made for the function that is shown next. */
let written;
reader.write = async (body) => {
  if (body !== drawn) written = { body, lines: await inParts(body.lines, lineElement) };
};

function draw(body) {
  drawn = body;
  sizes.disconnect();
  lines = written?.body === body ? written.lines : body.lines.map(lineElement);
  written = undefined;
  code.replaceChildren(...folded(lines, body));
  comments = body.address ? commentsIn(body) : [];
  for (const { line } of comments) drawComments(line);
  watch();
}

/** Only the lines that show the name or carry the comment are drawn again. */
function patch(changed) {
  if (changed === "all") {
    const { here } = state;
    if (here && here.address !== drawn.address) return;
    const place = reader.place();
    const body = here && !here.isWaiting ? here : drawn;
    if (body !== drawn) place.line = sameLine(place.line, drawn, body) ?? 1;
    draw(body);
    if (!code.hidden) arrive(place, true);
  } else if (changed.startsWith(";")) {
    const lineOf = () => comments.find(({ address }) => `;${address}` === changed)?.line;
    const before = lineOf();
    comments = commentsIn(drawn);
    const line = before ?? lineOf();
    if (line) steady(lines[line - 1], () => drawComments(line));
  } else
    drawn.lines.forEach(([, , tokens], at) => {
      if (tokens.some(([, , ref]) => ref === changed)) lines[at].replaceChildren(...tokens.map(tokenOf));
    });
}

/** The call one came from, or the first one. */
async function drawCaller(body) {
  const box = get("caller");
  const say = (text) => box.replaceChildren(element("small"), element("small", "none", text));
  const { program } = state;
  const users = await program.users(body.address).catch((error) => error);
  if (state.here !== body) return;
  if (users instanceof Error) return say(users.message);
  if (!users.length) return say("No callers were found in this program");
  const before = state.stops[state.at - 1];
  const [user] = users.find(([address]) => address === before?.address) ?? users[0];
  let line;
  const caller = element("button", "from", fullName(user));
  caller.onclick = () => go(user, { ref: body.address, line, follows: true });
  const all = element("button", "", count(users.length, "caller"));
  all.onclick = showCallersHere;
  const call = element("span", "call-text", "\u00a0");
  box.replaceChildren(element("small", "", "Called by"), caller, call, all);
  const places = await program.places(body.address, user).catch(() => []);
  const [at, tokens] = places.find(([line]) => line === before?.chosen.line) ?? places[0] ?? [];
  if (!tokens) return;
  line = at;
  call.replaceChildren(...tokens.map(tokenOf));
}

// Marks

const sameNames = (within, ref) => [...within.querySelectorAll(`[data-ref="${CSS.escape(ref)}"]`)];

function chosenToken() {
  const { ref, line, nth = 0 } = state.chosen;
  return ref && line ? sameNames(lines[line - 1], ref)[nth] : undefined;
}

/** Marks words within a line, wherever the line is divided into elements. */
const found = new Highlight();
CSS.highlights.set("found", found);

function markWords(line, words) {
  const letters = [];
  const texts = document.createTreeWalker(line, NodeFilter.SHOW_TEXT);
  for (let node = texts.nextNode(); node; node = texts.nextNode())
    for (let at = 0; at < node.data.length; at++) if (!node.data[at].match(HIDDEN)) letters.push([node, at]);
  const text = letters.map(([node, at]) => node.data[at].toLowerCase()).join("");
  for (let at = text.indexOf(words); at >= 0; at = text.indexOf(words, at + words.length)) {
    const [end, last] = letters[at + words.length - 1];
    const range = new Range();
    range.setStart(...letters[at]);
    range.setEnd(end, last + 1);
    found.add(range);
  }
}

function mark() {
  found.clear();
  for (const item of marked) item.classList.remove("same", "chosen", "current");
  marked = [];
  if (!state.here) return;
  const { ref, line } = state.chosen;
  const put = (item, name) => {
    item.classList.add(name);
    marked.push(item);
  };
  if (line) put(lines[line - 1], "current");
  if (state.chosen.found) markWords(lines[line - 1], state.chosen.found);
  if (ref) sameNames(code, ref).forEach((item) => put(item, "same"));
  const token = chosenToken();
  if (token) put(token, "chosen");
}

// Position. Lines wrap, and a block gets its true height only when it comes near the view. So a place is a
// line and its distance from the top, and that line is held whenever a block changes its height.

const top = (item) => item.getBoundingClientRect().top - code.getBoundingClientRect().top;

let held = { line: 1, offset: 0 };
let placed = 0;
/** @type {HTMLElement[]} */
let near = [];

function hold(place = held) {
  const line = lines[place.line - 1];
  if (!line || code.hidden) return;
  held = place;
  code.scrollTop += top(line) - place.offset;
  placed = code.scrollTop;
}

/** @type {WeakMap<Element, number>} */
const heights = new WeakMap();
const watch = () => code.querySelectorAll(".block").forEach((block) => sizes.observe(block));

/** To hold a line may bring other blocks near the view, whose heights are seen in the next frame. */
const sizes = new ResizeObserver((entries) => {
  const changed = entries.filter(({ target, contentRect }) => heights.get(target) !== contentRect.height);
  if (!changed.length) return;
  for (const { target, contentRect } of changed) heights.set(target, contentRect.height);
  sizes.disconnect();
  hold();
  requestAnimationFrame(watch);
});

/** The first line in view; closed folds have no height. */
function firstLine() {
  const inView = (item) => {
    const { bottom, height } = item.getBoundingClientRect();
    return height && bottom > code.getBoundingClientRect().top + 1;
  };
  const block = [...code.querySelectorAll(".block")].find(inView);
  const line = block && [...block.querySelectorAll(".line")].find(inView);
  return line && { line: Number(line.dataset.line), offset: top(line) };
}

code.onscroll = () => {
  if (Math.abs(code.scrollTop - placed) >= 1) held = firstLine() ?? held;
};

reader.place = () => ({ ...held, open: [...code.querySelectorAll("details")].map((fold) => fold.open) });

/** @param {boolean} isBehind the focus stays where the reader has put it since */
function arrive(place, isBehind) {
  if (!isBehind || document.activeElement === document.body) code.focus({ preventScroll: true });
  if (place) {
    code.querySelectorAll("details").forEach((fold, at) => (fold.open = place.open[at]));
    return bring(place);
  }
  code.scrollTop = placed = 0;
  held = firstLine() ?? { line: 1, offset: 0 };
  reveal();
}

/** Puts a line at a distance from the top, with the blocks around it laid out so that it is exact. */
function bring(place) {
  for (const block of near) block.style.contentVisibility = "";
  const block = lines[place.line - 1]?.closest(".block");
  const around = [block?.previousElementSibling, block, block?.nextElementSibling];
  near = around.filter((item) => item?.matches(".block"));
  for (const block of near) block.style.contentVisibility = "visible";
  hold(place);
}

/** Moves the code only when the chosen line is out of view. */
export function reveal() {
  const line = lines[state.chosen.line - 1];
  if (!line || !state.here) return;
  const fold = line.closest("details");
  if (fold) fold.open = true;
  const above = top(line);
  if (above >= 0 && above + line.offsetHeight <= code.clientHeight) return;
  bring({ line: state.chosen.line, offset: Math.max((code.clientHeight - line.offsetHeight) / 2, 0) });
  const first = firstLine();
  if (first.offset < 0) hold({ line: state.chosen.line, offset: held.offset - first.offset });
}

/** Keeps a line where it is on the screen while something above it changes. */
function steady(line, change) {
  const offset = top(line);
  const made = change();
  hold({ line: Number(line.dataset.line), offset });
  return made;
}

// Choosing

/** What an event in C is about. */
export function pick({ target }) {
  const line = target.closest(".line");
  if (!line) return undefined;
  const token = target.closest("[data-ref]");
  if (!token) return { line: Number(line.dataset.line) };
  const { ref } = token.dataset;
  return { ref, line: Number(line.dataset.line), nth: sameNames(line, ref).indexOf(token) };
}

/** Steps to the next line, or to the next name on the line. */
export function step(down, across) {
  const { line = firstLine()?.line } = state.chosen;
  if (!line) return;
  if (across) {
    const names = /** @type {HTMLElement[]} */ ([...lines[line - 1].querySelectorAll("[data-ref]")]);
    const at = names.indexOf(chosenToken());
    const next = names[at < 0 && across < 0 ? names.length - 1 : at + across];
    if (next) choose(pick({ target: next }));
  } else {
    let next = state.chosen.line ? line + down : line;
    while (lines[next - 1] && !lines[next - 1].checkVisibility()) next += down;
    if (lines[next - 1]) choose({ line: next });
  }
  reveal();
}

/** Lines are taken out as C: what is seen of them, with their indentation, without the notes of the page. */
document.oncopy = (event) => {
  if (event.target.matches("input")) return;
  const range = getSelection().getRangeAt(0);
  const taken = [...range.cloneContents().querySelectorAll(".line:not(details:not([open]) *)")];
  const first = range.startContainer.parentElement.closest(".line");
  const text = taken.map((line, at) => {
    const isWhole = at || !first || first.textContent.startsWith(line.textContent);
    return (isWhole ? " ".repeat(line.style.getPropertyValue("--in")) : "") + line.textContent;
  });
  const copied = text.join("\n") || getSelection().toString();
  event.clipboardData.setData("text/plain", copied.replace(HIDDEN, ""));
  event.preventDefault();
};

// Writing

/** What is being written is not taken away by C that comes anew, nor the line that is being clicked. */
let field, writing, pressed;
reader.free = async () => {
  while (pressed || field?.isConnected) await (pressed?.promise ?? writing);
};
code.onpointerdown = ({ button }) => {
  if (!button) pressed ??= Promise.withResolvers();
};
/** The click comes after the release, before anything else. */
const letGo = () =>
  setTimeout(() => {
    pressed?.resolve();
    pressed = undefined;
  });
for (const name of ["pointerup", "pointercancel", "contextmenu"]) addEventListener(name, letGo);

/**
 * A field in the place of the text. Resolves to the new text, or to nothing when it was given up.
 * @param {(text: string) => string} [check] tells while it is written what is wrong
 * @param {(text: string) => Promise<string>} [accept] tells what is wrong with all of it
 */
function edit(box, value, label, check = () => "", accept) {
  const before = [...box.childNodes];
  const input = /** @type {HTMLInputElement} */ (element("input", "edit"));
  input.value = value;
  input.ariaLabel = label;
  input.spellcheck = false;
  box.replaceChildren(input);
  input.focus({ preventScroll: true });
  input.select();
  const { promise, resolve } = Promise.withResolvers();
  field = input;
  writing = promise;
  value = input.value;
  const end = (text) => {
    const isLeft = input !== document.activeElement;
    input.onblur = null;
    box.replaceChildren(...before);
    if (!isLeft) code.focus({ preventScroll: true });
    resolve(text === value ? undefined : text);
  };
  const submit = async () => {
    const text = input.value.trim();
    if (input.readOnly) return;
    if (accept && text && text !== value) {
      input.readOnly = true;
      const wrong = await accept(text);
      input.readOnly = false;
      if (!input.isConnected) return end(undefined);
      input.setCustomValidity(wrong);
      if (!input.reportValidity()) return;
    }
    end(text);
  };
  input.oninput = () => input.setCustomValidity(check(input.value.trim()));
  input.onblur = () => (input.validity.valid ? submit() : end(undefined));
  input.onkeydown = (event) => {
    event.stopPropagation();
    if (event.key === "Enter" && input.reportValidity()) submit();
    if (event.key === "Escape") end(undefined);
  };
  return promise;
}

/** Its names are apart from those of variables and functions. */
const isOfStructure = (ref) => ["structure", "member"].includes(kindOf(ref));

function wrongName(ref, name) {
  if (name && !isName(name))
    return "Use letters, digits and _, a letter first, and no word of C or name like sub_12.";
  if (isOfStructure(ref)) return "";
  const taken = drawn?.lines.some(([, , tokens]) =>
    tokens.some((token) => {
      const [, , target] = token;
      return target && target !== ref && !isOfStructure(target) && textOf([token]) === name;
    }),
  );
  return taken ? "Another name in this function is the same." : "";
}

const targetOf = (ref) => {
  if (!ref.startsWith("0x")) return JSON.parse(ref);
  return { kind: state.program.things.get(ref)?.kind === "function" ? "function" : "global", address: ref };
};

/** Some words of C are no variables, and a few variables have nothing that a name could be kept for. */
export const canType = () =>
  kind() === "global" || (kind() === "variable" && state.chosen.ref.startsWith("{"));
/** A member can be named where it is known of which structure it is. */
export const canRename = () =>
  ["open", "function", "structure"].includes(kind()) ||
  canType() ||
  (kind() === "member" && state.chosen.ref.startsWith("{"));

/** Where the name was chosen: in the code, in the title, or at the right. */
function chosenName() {
  const token = chosenToken();
  if (!token && kind() !== "open") setOpen("about", true);
  return token ?? get(kind() === "open" ? "title" : "chosen").querySelector(".own");
}

export async function rename() {
  const ref = state.chosen.ref ?? state.here.address;
  const box = chosenName();
  const name = nameOf(ref).own.replace(/\W+/g, "_");
  const target = targetOf(ref);
  const { program, here } = state;
  const accept = (text) => program.against(everyNote([changeOf(target, "name", text)]), target, here.address);
  const check = (name) => wrongName(ref, name);
  const text = await edit(box, name, "New name", check, isOfStructure(ref) ? accept : undefined);
  return { target, field: "name", text, changed: ref };
}

/** The field stands before the name, as the type does in a declaration. */
export async function retype() {
  const { program, here, chosen } = state;
  const { ref } = chosen;
  const target = targetOf(ref);
  const given = typeOfTarget(target);
  // A type of data concerns every function alike.
  const inside = target.function ?? here?.address ?? program.functions[0]?.address;
  const accept = async (text) => {
    const notes = everyNote([changeOf(target, "c_type", text)]);
    return inside ? program.against(notes, target, inside) : "";
  };
  const box = element("span", "before");
  chosenName().before(box);
  const text = await edit(box, given ?? typeInCode(ref), "Type", undefined, accept);
  box.remove();
  return { target, field: "c_type", text: text || given ? text : undefined, changed: ref };
}

const commentLine = () => state.chosen.line ?? drawn.lines.findIndex(([mark]) => mark === drawn.address) + 1;

/** Lines without an address of their own, such as a closing brace, have no place to keep a comment. */
export const canComment = () =>
  Boolean(state.here && (state.chosen.line || kind() === "open") && drawn.lines[commentLine() - 1]?.[0]);

/** Lines from one instruction share its comment, which stands at the first of them. */
export async function comment() {
  const address = state.chosen.comment ?? drawn.lines[commentLine() - 1][0].split(".")[0];
  const place = commentPlace(drawn, address);
  const { line } = place;
  if (state.chosen.line && state.chosen.line !== line) {
    choose({ line });
    reveal();
  }
  const box = steady(lines[line - 1], () => drawComments(line, place));
  const text = await edit(box, commentAt(address) ?? "", "Comment");
  if (text === undefined && box.isConnected) steady(lines[line - 1], () => drawComments(line));
  return { target: { kind: "comment", address }, field: "text", text, changed: `;${address}` };
}

/** @type {ReturnType<typeof commentsIn>} those of the function that is drawn */
let comments = [];

/**
 * The comments above their line, at the indentation of the line.
 * @param {ReturnType<typeof commentPlace>} [written] where one is being written, which may have no text yet
 * @returns {HTMLElement | undefined} that one
 */
function drawComments(line, written) {
  const below = lines[line - 1];
  while (below.previousElementSibling?.classList.contains("comment")) below.previousElementSibling.remove();
  const here = comments.filter((comment) => comment.line === line);
  const isNew = written && !here.some(({ address }) => address === written.address);
  if (isNew) here.push({ ...written, text: "" });
  let box;
  for (const { address, text, isAbove } of here) {
    const own = element("span", "", text);
    const made = element("div", "comment", isAbove ? element("small", "", address) : undefined, own);
    made.style.setProperty("--in", String(drawn.lines[line - 1][1]));
    made.dataset.for = String(line);
    made.dataset.address = address;
    below.before(made);
    if (address === written?.address) box = own;
  }
  return box;
}
