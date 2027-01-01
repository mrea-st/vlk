// @ts-check
// The right side: what is chosen, and one answer about it.
import { linesWith } from "./engine.js";
import { List } from "./list.js";
import { setOpen } from "./panes.js";
import { bodyOf, choose, go, kind, lineOf, state, view } from "./state.js";
import { blocks, count, element, folded, fullName, get, inParts } from "./text.js";
import { lineElement, textOf, tokenOf } from "./text.js";

const TABS = {
  open: ["Callers", "Calls", "Assembly"],
  function: ["Code", "Callers", "Calls", "Assembly"],
  line: ["Assembly"],
  nothing: [],
};
/** Whatever is chosen, the assembly is that of the open function, with the chosen line marked. */
const tabsOf = (kind) =>
  (TABS[kind] ?? ["Uses", "Assembly"]).filter((name) => state.here || name !== "Assembly");

/** A longer function is opened to be read, not looked at from the side. */
const LOOK = 400;

/**
 * The tab last used for each kind of thing, and the one before. An open function without callers is one, and
 * one whose C is not there yet.
 */
const last = { alone: "Calls", waiting: "Assembly" };
const before = {};
const hasCallers = () => state.program.things.get(state.here.address).count > 0;
function memory() {
  if (state.here?.isWaiting) return "waiting";
  return kind() === "open" && !hasCallers() ? "alone" : kind();
}
const tab = () => last[memory()] ?? tabsOf(kind())[0];

function showTab(name) {
  if (!tabsOf(kind()).includes(name) || name === tab()) return;
  before[memory()] = tab();
  last[memory()] = name;
  draw();
}

/** To the assembly and back. */
export function switchAssembly() {
  setOpen("about", true);
  showTab(tab() === "Assembly" ? before[memory()] : "Assembly");
}

/** The callers of the open function, whatever is chosen in it. */
export function showCallersHere() {
  setOpen("about", true);
  choose({ ref: state.here.address, line: state.chosen.line });
  showTab("Callers");
}

export const usesTab = () => (kind() in TABS ? "Callers" : "Uses");

/** Callers of the chosen function, uses of the chosen name; for a line, callers of the open function. */
export function showUses() {
  if (["line", "open"].includes(kind())) return showCallersHere();
  setOpen("about", true);
  showTab(usesTab());
}

// Drawing

/** The chosen thing and what it is. */
function describe() {
  const { ref, line } = state.chosen;
  switch (kind()) {
    case "nothing":
      return ["", ""];
    case "open":
      return [fullName(state.here.address), "Open function"];
    case "line": {
      const [mark, , , range] = state.here.lines[line - 1];
      const own = mark && `${mark.split(".")[0]}, ${count(range[1] - range[0], "instruction")}`;
      return [`Line ${line}`, own ?? "No instructions of its own"];
    }
    case "import": {
      const { library } = state.program.things.get(ref);
      return [fullName(ref), library ? `From ${library}` : "Import"];
    }
    default:
      return [fullName(ref), kind()[0].toUpperCase() + kind().slice(1)];
  }
}

function drawTabs() {
  const names = tabsOf(kind());
  const shown = [...get("tabs").children].map((button) => button.textContent);
  if (names.join() !== shown.join())
    get("tabs").replaceChildren(
      ...names.map((name) => {
        const button = element("button", "", name);
        button.role = "tab";
        button.onclick = () => showTab(name);
        return button;
      }),
    );
  for (const button of get("tabs").children) button.ariaSelected = String(button.textContent === tab());
}

let drawn = "";
let asked = 0;
async function draw({ opened, changed, isRelisted } = {}) {
  if (opened) forget();
  if (isRelisted) uses = { ref: undefined, users: [] };
  // Those on show stay until they are found with the new names.
  if (changed) for (const user of uses.users) user.isOld = true;
  const [name, what] = describe();
  get("chosen").replaceChildren(name);
  get("chosen").title = get("chosen").textContent;
  get("kind").textContent = what;
  drawTabs();
  const shown = tab();
  const mine = ++asked;
  if (!shown) return;

  const ref = state.chosen.ref ?? state.here?.address;
  const key = `${shown} ${ref} ${state.here?.address}`;
  let body = state.here;
  let items;
  let empty = EMPTY[shown];
  try {
    if (kind() === "function" && ["Code", "Calls"].includes(shown)) body = await bodyOf(ref);
    if (shown === "Calls") items = called(body);
    if (shown === "Callers" || shown === "Uses")
      items = ["variable", "member"].includes(kind()) ? usesHere(ref, body) : await usersOf(ref);
    if (body?.isWaiting && shown === "Calls") empty = "Shown as soon as the C is there";
  } catch (error) {
    items = [];
    empty = error.message;
  }
  if (mine !== asked) return;
  const same = drawn === key;
  drawn = key;
  get("uses").hidden = !items;
  get("look").hidden = shown !== "Code";
  get("assembly").hidden = shown !== "Assembly";
  if (items) {
    places.set(items, same, empty);
    findPlaces();
  }
  if (shown === "Code" && (!same || changed)) drawLook(body, same);
  if (shown === "Assembly") drawAssembly(body);
}
view(draw);

// Places: rows of a function, of a line in it, and of a function that is called

const EMPTY = {
  Callers: "No callers were found in this program",
  Uses: "No uses were found in this program",
  Calls: "This function calls no other",
};

const places = new List(get("uses"), {
  draw: ({ user, line, tokens, times, heading }) => ({
    heading,
    lead: line,
    main: tokens ? tokens.map(tokenOf) : [fullName(user)],
    tail: times > 1 ? `${times} times` : undefined,
    chosen: tokens && user === state.here?.address && line === state.chosen.line,
  }),
  textOf: ({ tokens = [] }) => textOf(tokens),
  open: ({ user, from = user, place }) => go(from, { ...place, follows: true }),
});

/** A long line begins shortly before the name, so that the name is in view. */
function excerpt(tokens, ref) {
  let from = tokens.findIndex(([, , target]) => target === ref);
  for (let before = 0; from > 0; from--) {
    before += tokens[from - 1][1].length;
    if (before > 60) return [["", "… "], ...tokens.slice(from)];
  }
  return tokens;
}

/** The functions that use a name, each with its places as far as they are found. */
let uses = { ref: undefined, users: [] };
const rowsOfUses = () => uses.users.flatMap((user) => [user, ...(user.rows ?? [])]);

async function usersOf(ref) {
  if (uses.ref !== ref) {
    const known = state.here?.usersOf?.get(ref);
    const users = known ?? (await state.program.users(ref)).map(([user]) => user);
    uses = { ref, users: users.map((user) => ({ heading: true, user, place: { ref } })) };
  }
  return rowsOfUses();
}

/** The places need the C of each function that uses the name, so they are found for those in view. */
let isFinding = false;
let isAsked = false;
async function findPlaces() {
  isAsked = true;
  if (isFinding) return;
  isFinding = true;
  while (isAsked) {
    isAsked = false;
    await findInView();
  }
  isFinding = false;
}

async function findInView() {
  for (;;) {
    const { ref, users } = uses;
    const next = places.inView().find((item) => users.includes(item) && (!item.rows || item.isOld));
    if (!next) return;
    const { user } = next;
    next.isOld = false;
    const failed = ({ name, message }) => name !== "AbortError" && [[undefined, [["c", message]]]];
    const found = await state.program.places(ref, user).catch(failed);
    if (!found) {
      next.isOld = true;
      return;
    }
    // Rows that appear above the view would move it.
    if (!places.inView().includes(next)) continue;
    next.rows = found.map(([line, tokens]) => ({
      user,
      line,
      tokens: excerpt(tokens, ref),
      place: { ref, line },
    }));
    places.set(rowsOfUses(), true);
  }
}
get("uses").addEventListener("scroll", findPlaces);
new ResizeObserver(findPlaces).observe(get("uses"));

const usesHere = (ref, body) =>
  linesWith(ref, body).map(([line, tokens]) => ({
    user: body.address,
    line,
    tokens: excerpt(tokens, ref),
    place: { ref, line },
  }));

/** An import has no code to go to; its row leads to the first call. */
const called = ({ address: from, calls }) =>
  calls.map(([address, times]) =>
    state.program.things.get(address)?.kind === "function"
      ? { user: address, times }
      : { user: address, times, place: { ref: address }, from },
  );

// Code of a called function

function drawLook(body, same) {
  const look = get("look");
  const content = folded(body.lines.slice(0, LOOK).map(lineElement), body);
  if (body.lines.length > LOOK) {
    const more = element("button", "framed", `Open all ${count(body.lines.length, "line")}`);
    more.onclick = () => go(body.address, { follows: true });
    content.push(more);
  }
  look.replaceChildren(...content);
  if (!same) look.scrollTop = 0;
}

// Assembly

/** @type {{ of?: object, rows: HTMLElement[], marked: HTMLElement[] }} */
const assembly = { rows: [], marked: [] };

/** Nothing of the program that was open before stays. */
function forget() {
  drawn = "";
  uses = { ref: undefined, users: [] };
  places.set([]);
  Object.assign(assembly, { of: undefined, rows: [], marked: [] });
  get("look").replaceChildren();
  get("assembly").replaceChildren();
}

function assemblyRow([address, operation, operands, comment], at) {
  const row = element(
    "div",
    "line",
    element("span", "quiet", address.slice(2)),
    element("span", "operation", operation),
    operands,
  );
  if (comment) row.append(element("span", "quiet", `  ; ${comment}`));
  row.dataset.at = String(at);
  return row;
}

async function drawAssembly({ assembly: of }) {
  const box = get("assembly");
  if (assembly.of !== of) {
    const isSame = assembly.of?.[0]?.[0] === of[0]?.[0];
    Object.assign(assembly, { of, rows: isSame ? assembly.rows : [], marked: isSame ? assembly.marked : [] });
    if (!isSame) box.replaceChildren();
    // The code is painted first; the instructions of a long function follow.
    await new Promise((painted) => requestAnimationFrame(() => setTimeout(painted)));
    const rows = await inParts(of, assemblyRow);
    if (assembly.of !== of) return;
    assembly.rows = rows;
    const { scrollTop } = box;
    box.replaceChildren(...blocks(assembly.rows));
    box.scrollTop = isSame ? scrollTop : 0;
  }
  for (const row of assembly.marked) row.classList.remove("current");
  const range = state.here?.lines[state.chosen.line - 1]?.[3];
  assembly.marked = range ? assembly.rows.slice(...range) : [];
  for (const row of assembly.marked) row.classList.add("current");
  if (assembly.marked[0]) bringUp(box, assembly.marked[0]);
}

function bringUp(box, row) {
  const top = row.getBoundingClientRect().top - box.getBoundingClientRect().top;
  if (top < 0 || top > box.clientHeight - 3 * row.offsetHeight) box.scrollTop += top - box.clientHeight / 3;
}

/** The line of C that a row of the assembly belongs to. */
export const lineOfRow = (row) => lineOf(state.here, Number(row.dataset.at)) || undefined;
