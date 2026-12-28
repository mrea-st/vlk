// @ts-check
import { BREAK, element, LINE, ROW } from "./text.js";

/** A row that wraps has its text between a number and the edge, and at most so many lines. */
const BESIDE = 72;
const MOST = 4;
let lists = 0;

/**
 * @typedef {object} Row
 * @property {(string | Node)[]} [main] a name or code
 * @property {string} [words] words of the page in its place
 * @property {string | number} [lead] number before the text
 * @property {string} [more] quiet text after it
 * @property {string | number | Node} [tail] at the right edge
 * @property {number} [depth]
 * @property {boolean} [heading]
 * @property {boolean} [open] a heading that folds
 * @property {boolean} [chosen]
 */

/** @param {Row} row */
function rowOf({ main = [], words, lead, more, tail, depth = 0, heading, open, chosen }) {
  const row = element("div", "row");
  row.classList.toggle("heading", Boolean(heading));
  row.classList.toggle("words", words !== undefined);
  if (open !== undefined) row.ariaExpanded = String(open);
  if (lead !== undefined) row.append(element("small", "lead", String(lead)));
  const text = element("span", "main", words, ...main);
  if (more) text.append(element("span", "quiet", ` ${more}`));
  row.append(text);
  if (tail !== undefined)
    row.append(element("small", "", tail instanceof Node ? tail : tail.toLocaleString("en")));
  if (depth) row.style.paddingLeft = `${16 + depth * 12}px`;
  row.role = "option";
  row.ariaSelected = String(Boolean(chosen));
  row.title = text.textContent;
  return row;
}

/** A list of any length that holds only the rows on screen. The heading of the first one stays in view. */
export class List {
  #items = [];
  /** @type {string[]} */
  #texts = [];
  /** Where each row begins, and where the last one ends. */
  #tops = [0];
  #at = -1;
  #body = element("div");
  #top = element("div", "sticky");
  #id = `list-${++lists}`;
  rowHeight = ROW;

  /**
   * @param {HTMLElement} box
   * @param {{ draw: (item: any) => Row, open: (item: any) => void, textOf?: (item: any) => string }} does
   *   `textOf` tells the text of a row where rows wrap
   */
  constructor(box, { draw, open, textOf }) {
    this.box = box;
    this.draw = draw;
    this.open = open;
    this.textOf = textOf;
    box.tabIndex = 0;
    box.role = "listbox";
    box.classList.toggle("wrapping", Boolean(textOf));
    box.append(this.#top, this.#body);
    box.addEventListener("scroll", () => this.show(), { passive: true });
    new ResizeObserver(() => {
      if (textOf) this.#place();
      this.show();
    }).observe(box);
    box.addEventListener("click", ({ target }) => {
      const row = /** @type {HTMLElement} */ (target).closest(".row");
      if (row) this.#use(Number(/** @type {HTMLElement} */ (row).dataset.at));
    });
    box.addEventListener("keydown", (event) => {
      const step = { ArrowDown: 1, ArrowUp: -1 }[event.key];
      if (step) this.move(step);
      else if (event.key === "Enter" && this.#items[this.#at]) this.#use(this.#at);
      else return;
      event.preventDefault();
      event.stopPropagation();
    });
  }

  /** Rows of the same list keep the scroll position, those of another start at the top. */
  set(items, same = false, empty = "") {
    this.#body.dataset.empty = empty;
    this.#at = same ? items.indexOf(this.#items[this.#at]) : -1;
    this.#items = items;
    if (this.textOf) this.#texts = items.map(this.textOf);
    this.#place();
    if (!same) this.box.scrollTop = 0;
    this.show();
  }

  /** The letters are equally wide, so the lines of a row are known before it is drawn. */
  #place() {
    const columns = this.textOf && Math.max(Math.floor((this.box.clientWidth - BESIDE) / letterWidth()), 1);
    let top = 0;
    this.#tops = [0];
    for (let at = 0; at < this.#items.length; at++) {
      const lines = columns ? Math.min(linesOf(this.#texts[at], columns), MOST) : 1;
      this.#tops.push((top += ROW + (lines - 1) * LINE));
    }
    this.#body.style.height = `${top}px`;
  }

  inView() {
    const { scrollTop, clientHeight } = this.box;
    const isIn = (_, at) => this.#tops[at + 1] > scrollTop && this.#tops[at] < scrollTop + clientHeight;
    return this.#items.filter(isIn);
  }

  move(step) {
    this.#at = Math.min(Math.max(this.#at + step, 0), this.#items.length - 1);
    this.#reveal();
  }

  /** Brings the first row that fits into view without choosing it. */
  find(test) {
    const at = this.#items.findIndex(test);
    if (at < 0) return;
    this.#at = at;
    this.#reveal();
  }

  useFirst() {
    const at = this.#items.findIndex((item) => !item.heading);
    if (at >= 0) this.#use(at);
  }

  #use(at) {
    this.#at = at;
    this.open(this.#items[at]);
    this.show();
  }

  #reveal() {
    const [top, end] = this.#tops.slice(this.#at);
    const { scrollTop, clientHeight } = this.box;
    if (top < scrollTop + ROW || end > scrollTop + clientHeight)
      this.box.scrollTop = top - Math.floor(clientHeight / ROW / 2) * ROW;
    this.show();
  }

  #row(at) {
    const row = rowOf(this.draw(this.#items[at]));
    row.dataset.at = String(at);
    row.classList.toggle("current", at === this.#at);
    row.ariaSetSize = String(this.#items.length);
    row.ariaPosInSet = String(at + 1);
    return row;
  }

  show() {
    const { scrollTop, clientHeight } = this.box;
    const first = this.#tops.findLastIndex((top) => top <= scrollTop);
    const rows = [];
    const below = scrollTop + clientHeight;
    for (let at = Math.max(first - 4, 0); at < this.#items.length && this.#tops[at] < below; at++) {
      const row = this.#row(at);
      row.style.top = `${this.#tops[at]}px`;
      row.style.height = `${this.#tops[at + 1] - this.#tops[at]}px`;
      row.id = `${this.#id}-${at}`;
      rows.push(row);
    }
    this.#body.replaceChildren(...rows);
    if (this.#at < 0) this.box.removeAttribute("aria-activedescendant");
    else this.box.setAttribute("aria-activedescendant", `${this.#id}-${this.#at}`);
    const heading = this.#items.findLastIndex((item, at) => at <= first && item.heading);
    this.#top.replaceChildren(...(heading < 0 || scrollTop === 0 ? [] : [this.#row(heading)]));
  }
}

const WORDS = new RegExp(`(?<= )|${BREAK}`);

/** How many lines a text takes that wraps between words, and within a word that is longer than a line. */
function linesOf(text, columns) {
  if (text.length <= columns) return 1;
  let lines = 1;
  let used = 0;
  for (const word of text.split(WORDS)) {
    const length = word.trimEnd().length;
    if (used && used + length > columns) {
      lines++;
      used = 0;
    }
    lines += Math.max(Math.ceil(length / columns) - 1, 0);
    used = length > columns ? word.length % columns : used + word.length;
  }
  return lines;
}

let width = 0;
function letterWidth() {
  if (width) return width;
  const sample = element("span", "sample", "0".repeat(100));
  document.body.append(sample);
  width = sample.getBoundingClientRect().width / 100;
  sample.remove();
  return width;
}
