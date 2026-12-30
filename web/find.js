// @ts-check
// The left side: everything the program contains, search, and the functions visited.
import { List } from "./list.js";
import { everyNote, keyOf } from "./notes.js";
import { pass, setOpen } from "./panes.js";
import { choose, go, state, view } from "./state.js";
import { element, fullName, get, nameOf, plain } from "./text.js";

const query = /** @type {HTMLInputElement} */ (get("query"));
const wanted = () => query.value.trim().toLowerCase();

// What there is of each kind: all of it, how well one fits the words looked for, and how it is grouped.
// Lines of the open function come after a name that is the same as the words, and before all others. Those
// that are folded away come last among them.

const GROUPS = ["", "Library code", "Compiler code"];
const unfolded = new Set();

const spelled = (ref) => {
  const { scope, own } = nameOf(ref);
  return scope ? `${scope}::${own}` : own;
};
/** The heading is a name, or words where there is none. */
const heading = (name, items, words) => ({
  heading: true,
  name,
  words: name ? undefined : words,
  number: items.length,
});
const grouped = (items, titleOf, words) =>
  [...Map.groupBy(items, titleOf)].flatMap(([name, found]) => [heading(name, found, words), ...found]);

/** 0 the same, 1 begins with the words, 2 contains them, 3 contains them only together with its scope. */
function fit(own, words, scope = "") {
  const at = own.toLowerCase().indexOf(words);
  if (at === 0) return own.length === words.length ? 0 : 1;
  if (at > 0) return 2;
  return `${scope}::${own}`.toLowerCase().includes(words) ? 3 : Infinity;
}

function fitName({ address }, words) {
  const { scope, own } = nameOf(address);
  return fit(own, words, scope);
}

const KINDS = {
  Functions: {
    all: () => state.program.functions,
    fit: fitName,
    arrange: (items) =>
      [...Map.groupBy(items, ({ group }) => group)].flatMap(([group, items]) => {
        const scopes = () => grouped(items, ({ scope }) => scope, "In no class or module");
        if (!group) return scopes();
        const open = unfolded.has(group);
        return [{ ...heading("", items, GROUPS[group]), group, open }, ...(open ? scopes() : [])];
      }),
  },
  Strings: {
    all: () => state.program.texts,
    fit: ({ own }, words) => fit(own.slice(1, -1), words),
    arrange: (items) => items,
  },
  Imports: {
    all: () => state.program.imports,
    fit: fitName,
    arrange: (items) => grouped(items, ({ library }) => library, "No library named"),
  },
  Lines: {
    all: linesHere,
    fit({ text, isFolded }, words) {
      if (!text.toLowerCase().includes(words)) return Infinity;
      return isFolded ? 0.6 : 0.5;
    },
  },
  Notes: {
    all: () => everyNote().flatMap(noteOf),
    fit: ({ text }, words) => fit(text, words),
    arrange: (items) => grouped(items, ({ inside }) => inside && spelled(inside), "Globals"),
  },
};

/** The lines of the open function as they are shown, made once for each function and each new name. */
let written = { body: undefined, lines: [] };
function linesHere() {
  const { here } = state;
  if (written.body !== here)
    written = {
      body: here,
      lines: (here?.lines ?? []).map((line, at) => ({
        kind: "line",
        inside: here.address,
        line: at + 1,
        text: plain(line).trim(),
        isFolded: here.folds.some(([from, to]) => from <= at && at < to),
      })),
    };
  return written.lines;
}

/** A note inside of a function that this program does not have is left out. */
function noteOf({ target, name, c_type, text }) {
  const { kind, address, function: around } = target;
  const { things } = state.program;
  if (kind === "comment") {
    const inside = state.program.functionAt(address)?.address;
    return inside ? { kind: "note", text, inside, place: { instruction: address } } : [];
  }
  const said = name ?? c_type;
  if (!said || (around && !things.has(around))) return [];
  const before = name ? "was" : "type of";
  if (around)
    return {
      kind: "note",
      text: said,
      inside: around,
      place: { ref: keyOf(target) },
      was: `${name ? "" : "type of a "}${kind === "parameter" ? "parameter" : "variable"}`,
    };
  const inside = kind === "function" ? address : undefined;
  const was = `${before} ${things.get(address)?.own ?? address}`;
  return { kind: "note", text: said, inside, place: { ref: address }, was };
}

// Search

const FIRST = 6;

function search(kind, words) {
  const fitting = KINDS[kind]
    .all()
    .map((item) => ({ item, how: KINDS[kind].fit(item, words) }))
    .filter(({ how }) => how < Infinity)
    .sort((a, b) => a.how - b.how);
  return { kind, items: fitting.map(({ item }) => item), best: fitting[0]?.how };
}

/** An address finds what begins there, or the line of the function around it. */
function searchAddress(words) {
  if (!/^(0x)?[0-9a-f]{5,}$/.test(words)) return undefined;
  const instruction = `0x${words.replace(/^(0x)?0*/, "")}`;
  const thing = state.program.things.get(instruction);
  if (thing) return [thing];
  const item = state.program.functionAt(instruction);
  return item && [{ ...item, instruction }];
}

/** The best kind comes first, so that Enter takes what fits best. */
const searchAll = (words) =>
  Object.keys(KINDS)
    .map((kind) => search(kind, words))
    .filter(({ items }) => items.length)
    .sort((a, b) => a.best - b.best)
    .flatMap(({ kind, items }) => [
      { ...heading("", items, kind), inside: items[0].inside },
      ...items.slice(0, FIRST),
      ...(items.length > FIRST ? [{ all: kind, number: items.length }] : []),
    ]);

// Rows

function rowOf(item) {
  if (item.all) return { words: `Show all ${item.number.toLocaleString("en")}` };
  if (item.heading && item.words === "Lines") {
    const words = item.inside === state.here?.address ? "In this function" : `In ${nameOf(item.inside).own}`;
    return { heading: true, words, tail: item.number };
  }
  if (item.heading) return { ...item, main: item.name ? [item.name] : [], tail: item.number };
  const depth = query.value ? 0 : 1;
  if (item.kind === "note") return { main: [element("span", "mine", item.text)], more: item.was, depth };
  if (item.kind === "line") {
    const from = item.text.toLowerCase().indexOf(searched) - 12;
    return {
      lead: item.line,
      main: [from > 0 ? `… ${item.text.slice(from)}` : item.text],
      chosen: item.inside === state.here?.address && item.line === state.chosen.line,
    };
  }
  if (item.kind === "text") {
    const others = item.count > 1 ? ` +${item.count - 1}` : "";
    return {
      main: [item.own],
      tail: item.user ? element("span", "name", nameOf(item.user).own + others) : "not used",
      chosen: item.address === state.chosen.ref,
    };
  }
  if (item.kind === "import")
    return {
      main: [spelled(item.address)],
      tail: item.count,
      depth,
      chosen: item.address === state.chosen.ref,
    };
  return {
    main: [fullName(item.address, query.value ? ["own", "scope", "more"] : ["own", "more"])],
    depth,
    chosen: item.address === state.here?.address,
  };
}

function use(item) {
  if (item.all) {
    shown = item.all;
    return draw();
  }
  if (item.heading) {
    if (!item.group) return;
    if (!unfolded.delete(item.group)) unfolded.add(item.group);
    return draw(true);
  }
  pass("list", false);
  if (item.kind === "line") go(item.inside, { line: item.line, found: searched });
  else if (item.kind === "function") go(item.address, { instruction: item.instruction });
  else if (item.inside) go(item.inside, item.place);
  else goToFirstUse(item.address ?? item.place.ref);
}

async function goToFirstUse(ref) {
  const [first] = await state.program.users(ref).catch(() => []);
  if (first) go(first[0], { ref });
  else choose({ ref });
}

// Drawing

const results = new List(get("results"), { draw: rowOf, open: use });

/** The kind on show. While something is looked for, none means all of them together. */
let shown = "Functions";
let searched = "";

const tabs = ["Functions", "Strings", "Imports", "Notes"].map((kind) => {
  const button = element("button", "", kind, element("small"));
  button.role = "tab";
  button.onclick = () => {
    shown = shown === kind && searched ? undefined : kind;
    draw();
  };
  return button;
});
get("kinds").append(...tabs);

function draw(same = false) {
  const words = wanted();
  // Other words are looked for everywhere, whatever kind was on show.
  if (words !== searched) shown = words ? undefined : "Functions";
  searched = words;
  const found = !shown ? searchAll(words) : words ? search(shown, words).items : KINDS[shown].all();
  for (const button of tabs) {
    const chosen = button.firstChild.textContent === shown;
    button.ariaSelected = String(chosen);
    button.lastChild.textContent = chosen ? found.length.toLocaleString("en") : "";
  }
  const items = searchAddress(words) ?? (words ? found : KINDS[shown].arrange(found));
  results.set(items, same, words ? "Nothing found" : "Names and comments you write are listed here");
}

query.oninput = () => draw();
/** The function on screen may be another one than when the words were written. */
query.onfocus = () => searched && written.body !== state.here && draw(true);
query.onkeydown = ({ key }) => {
  if (key === "Enter") results.useFirst();
  if (key === "ArrowDown") results.box.focus();
  if (key !== "Escape") return;
  if (!query.value) get("code").focus();
  query.value = "";
  draw();
};

export function startSearch() {
  setOpen("list", true);
  query.focus();
  query.select();
}

export function showImportsOf(library) {
  setOpen("list", true);
  query.value = searched = "";
  shown = "Imports";
  draw();
  results.find((item) => item.heading && item.name === library);
}

// Visited

const MOST = 8;
const visited = get("visited");
const path = new List(visited.querySelector(".rows"), {
  draw: ({ address, depth }) => ({
    main: [fullName(address, ["own", "scope"])],
    depth,
    chosen: address === state.here?.address,
  }),
  open: ({ address }) => {
    pass("list", false);
    go(address);
  },
});

view(({ opened, arrived, isLate, changed }) => {
  if (opened || changed) written.body = undefined;
  const isOpen = (item) => item.address === state.here?.address;
  if (opened) {
    query.value = "";
    draw();
  } else if (changed || (isLate && searched)) draw(true);
  else results.show();
  if (arrived && shown === "Functions" && !searched) results.find(isOpen);
  visited.hidden = state.visited.length < 2;
  path.box.style.height = `${Math.min(state.visited.length, MOST) * path.rowHeight}px`;
  path.set(state.visited, true);
  path.find(isOpen);
});
