// @ts-check
// The first page of a program: what it is, and where to begin.
import { List } from "./list.js";
import { showImportsOf } from "./find.js";
import { go, state, view } from "./state.js";
import { element, fullName, get, nameOf } from "./text.js";

const box = get("overview");
const FEW = 10;
const ALL = {};
let isDrawn = false;

view(({ opened, changed }) => {
  if (opened || changed) isDrawn = false;
  if (opened) box.replaceChildren();
  box.hidden = Boolean(state.here);
  if (state.here || isDrawn) return;
  isDrawn = true;
  const { name, start, functions, exports, libraries, largest } = state.program;
  const [own, library, compiler] = [0, 1, 2].map((group) =>
    functions.filter((item) => item.group === group).length.toLocaleString("en"),
  );
  const sizeOf = (address) => `${Math.round(state.program.things.get(address).size / 1024) || "< 1"} KB`;
  const named = (library) => library || "No library named";
  const longest = libraries.reduce((most, [library]) => Math.max(most, named(library).length), 0);
  const parts = [
    element("h2", "", name),
    element(
      "p",
      "",
      `${own} functions of its own, ${library} from libraries built in, ${compiler} made by the compiler.`,
    ),
  ];
  if (start) {
    const button = element("button", "primary", "Start at", element("span", "name", nameOf(start).own));
    button.onclick = () => go(start);
    parts.push(button);
  }
  const openFunction = (address) => go(address);
  const functionRow = (address) => ({ main: [fullName(address)], tail: sizeOf(address) });
  parts.push(
    section("Exported functions", "what it offers to others", exports, openFunction, functionRow),
    section(
      "What it uses",
      "names it takes from each library",
      libraries,
      ([library]) => showImportsOf(library),
      ([library, number, names]) => ({
        main: [named(library).padEnd(longest + 1)],
        more: names.join(", "),
        tail: number,
      }),
    ),
    section("Largest functions", "of its own", largest, openFunction, functionRow),
  );
  box.replaceChildren(...parts);
});

function section(title, about, items, open, draw) {
  if (!items.length) return "";
  const rows = element("div", "rows");
  rows.ariaLabel = title;
  const list = new List(rows, {
    draw: (item) => (item === ALL ? { words: `Show all ${items.length}` } : draw(item)),
    open: (item) => (item === ALL ? show(items) : open(item)),
  });
  const show = (some) => {
    rows.style.height = `${some.length * list.rowHeight}px`;
    list.set(some);
  };
  show(items.length > FEW ? [...items.slice(0, FEW), ALL] : items);
  return element("section", "", element("h3", "", title, element("small", "", about)), rows);
}
