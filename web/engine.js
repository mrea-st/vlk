// @ts-check
// A program as the page knows it, and the questions the page has about it.
import { keyOf } from "./notes.js";
import { Workers, isLarge, load, minutesFor } from "./workers.js";

/**
 * Whether vlk takes a name, known once a program is open. The page asks it itself, as the worker may be busy
 * with a long function.
 * @type {(name: string) => boolean}
 */
export let isName;

/** @typedef {[kind: string, text: string, ref?: string]} Token */
/** @typedef {[mark: string | null, indent: number, tokens: Token[], instructions?: [number, number]]} Line */
/** @typedef {[address: string, operation: string, operands: string, comment: string | null]} Instruction */
/**
 * Folds are ranges of lines with a name.
 * @typedef {object} Body
 * @property {string} address
 * @property {Line[]} lines
 * @property {[from: number, to: number, name: string][]} folds
 * @property {Instruction[]} assembly
 * @property {[address: string, times: number][]} calls
 * @property {Map<string, string>} [targets] what the tokens of variables, structures and members refer to
 * @property {Map<string, string[]>} [usersOf] the functions that use each structure
 * @property {string} [names] the names and types it was written with
 * @property {boolean} [isWaiting] only the instructions are there so far
 */

/**
 * @param {File | undefined} file nothing opens the example, the module itself
 * @param {(architectures: string[]) => Promise<string>} choose asked where a file holds several programs
 * @param {AbortSignal} signal ends the work before the program is open
 */
export async function open(file, choose, signal) {
  file ??= new File([(await load()).bytes], "vlk");
  signal.throwIfAborted();
  let workers = new Workers(file);
  let arch;
  const end = () => workers.end();
  signal.addEventListener("abort", end);
  try {
    const architectures = await workers.opened;
    if (architectures) {
      end();
      arch = await choose(architectures);
      signal.throwIfAborted();
      workers = new Workers(file, arch);
    }
    const { module } = await load();
    const vlk = await import("./vlk_wasm.js");
    await vlk.default({ module_or_path: module });
    isName = vlk.isName;
    return new Program(JSON.parse(await workers.ask({ name: "index" })), file, arch, workers);
  } catch (error) {
    end();
    throw error;
  } finally {
    signal.removeEventListener("abort", end);
  }
}

/** As vlk writes it into its project files. Only a page with https or on this computer has crypto.subtle. */
async function hashOf(file) {
  const bytes = await file.arrayBuffer();
  const hash = await crypto.subtle.digest("SHA-256", bytes);
  // Frees it at once.
  bytes.transfer(0);
  return Array.from(new Uint8Array(hash), (byte) => byte.toString(16).padStart(2, "0")).join("");
}

/** Tokens refer to targets, which stay where what they stand for gets another name. */
function withTargets(body) {
  if (body.targets) return;
  const { variables, structures, members, users } = body;
  const all = Object.entries({ ...variables, ...structures, ...members });
  body.targets = new Map(all.map(([name, target]) => [name, keyOf(target)]));
  body.usersOf = new Map(Object.entries(users).map(([name, users]) => [body.targets.get(name), users]));
  for (const [, , tokens] of body.lines)
    for (const token of tokens) token[2] = body.targets.get(token[2]) ?? token[2];
}

/** @returns {[line: number, tokens: Token[]][]} */
export const linesWith = (ref, { lines }) =>
  lines.flatMap(([, , tokens], at) => (tokens.some(([, , target]) => target === ref) ? [[at + 1, tokens]] : []));

/** The page shows the comments itself, each at its line. */
const isShown = ({ target }) => target.kind !== "comment";

export class Program {
  #file;
  #arch;
  #workers;
  #answers = new Map();
  #prepared;
  /** As a project file names the file. */
  #hash;
  /** The names and types that C is written with, and those of them that tell what is code, as text. */
  #shown = "[]";
  #code = "[]";
  /** How much of what the C of every function needs is found, up to 1. */
  progress = 0;
  onprogress = () => {};
  /** Called where what is code was changed and the lists are new. */
  onlisted = () => {};
  /** Whether what is on the page still waits for the C that is about an address. */
  isWanted = (address) => true;

  constructor(index, file, arch, workers) {
    this.name = index.name;
    this.format = index.format;
    this.#file = file;
    this.#arch = arch;
    /** As the command line calls it, which has one for each program of a file. */
    this.projectName = [index.name, "vlk", arch, "json"].filter(Boolean).join(".");
    this.#workers = workers;
    this.#list(index);
    const hash = hashOf(file);
    /** The same for the same content, whatever the file is called; nothing where it cannot be told. */
    this.identity = hash.then(
      (hash) => `${hash} ${index.format}`,
      () => undefined,
    );
    this.#hash = hash.catch(async () => {
      const project = await workers.ask({ name: "project" });
      return JSON.parse(project).binary_sha256;
    });
    this.#hash.catch(() => {});
  }

  /** Takes in what there is in the program. */
  #list(index) {
    this.start = index.start;
    this.functions = index.functions.map(([address, scope, own, more, size, group, count]) => ({
      kind: "function",
      address,
      scope,
      own,
      more,
      size,
      group,
      count,
    }));
    this.texts = index.texts.map(([own, address, count, user]) => ({
      kind: "text",
      address,
      own,
      count,
      user,
    }));
    this.imports = index.imports.map(([scope, own, library, address, count]) => ({
      kind: "import",
      address,
      scope,
      own,
      library,
      count,
    }));
    this.exports = index.exports;
    this.libraries = index.libraries;
    this.largest = index.largest;
    const globals = index.globals.map(([address, scope, own]) => ({ kind: "global", address, scope, own }));
    const things = [...globals, ...this.functions, ...this.texts, ...this.imports];
    this.things = new Map(things.map((item) => [item.address, item]));
    this.isLarge = isLarge(this.#file.size, this.functions.length);
    this.minutes = minutesFor(this.#file.size, this.functions.length);
  }

  /** Finds what the C of every function needs. */
  #prepare() {
    const workers = this.#workers;
    const tell = (done) => {
      if (workers !== this.#workers) return;
      this.progress = done;
      this.onprogress();
    };
    const prepared = workers.prepare(this.functions.length, tell);
    tell(0);
    // Where this fails, the first function that is asked for finds it, or tells what is wrong.
    this.#prepared = prepared.catch(() => {}).then(() => tell(1));
  }

  /** Until the C can be asked for, which may begin anew meanwhile. */
  async #ready() {
    let prepared;
    do await (prepared = this.#prepared);
    while (prepared !== this.#prepared);
  }

  /** @param {Promise<import("./notes.js").Note[]>} notes what is kept for the program */
  begin(notes) {
    const workers = this.#workers;
    const take = ([notes, hash]) => {
      this.#hash = hash;
      this.setNotes(notes);
    };
    /** Whether names can be given. */
    this.begun = Promise.all([notes, this.#hash]).then(take);
    this.#prepared = this.begun.catch(() => {}).then(() => workers === this.#workers && this.#prepare());
  }

  /**
   * What vlk has against what these names and types say of a target in the C of a function, nothing where
   * it takes them.
   * @param {import("./notes.js").Note[]} notes
   */
  async against(notes, target, address) {
    await this.#ready();
    const workers = this.#workers;
    let reason;
    try {
      const { unapplied } = await this.#ask("body", [address], true, notes.filter(isShown));
      reason = unapplied.find(([other]) => keyOf(other) === keyOf(target))?.[1];
    } catch ({ code, message }) {
      if (workers !== this.#workers) return this.against(notes, target, address);
      // Without a code it is not about them.
      reason = code && message;
    }
    return reason ? `${reason[0].toUpperCase()}${reason.slice(1)}.` : "";
  }

  #projectOf = (notes) => JSON.stringify({ version: 1, binary_sha256: this.#hash, annotations: notes });

  /**
   * Writes C with these names and types from now on.
   * @param {import("./notes.js").Note[]} notes
   * @returns {"" | "names" | "code"} what is new; with other code, all that functions share is found again
   */
  setNotes(notes) {
    const shown = notes.filter(isShown);
    const text = JSON.stringify(shown);
    if (text === this.#shown) return "";
    this.#shown = text;
    for (const key of this.#answers.keys()) if (!key.endsWith(`,${text}`)) this.#answers.delete(key);
    const code = shown.filter(({ target }) => target.kind === "classification");
    const isCodeNew = JSON.stringify(code) !== this.#code;
    // What was found so far is of other functions.
    if (isCodeNew) {
      this.#workers.end();
      this.#workers = new Workers(this.#file, this.#arch);
    }
    this.#workers.project = this.#projectOf(shown);
    if (!isCodeNew) return "names";
    this.#code = JSON.stringify(code);
    this.#prepare();
    // The lists have the names of the file, to which those of the reader come on the page.
    const index = this.#workers.ask({ name: "index", project: this.#projectOf(code) });
    const list = (index) => {
      this.#list(JSON.parse(index));
      this.onlisted();
    };
    index.then(list).catch(() => {});
    return "code";
  }

  /** Whether other names were given since a function was written. */
  isOld({ names = this.#shown }) {
    return names !== this.#shown;
  }

  /**
   * A project file as vlk writes it.
   * @param {string | import("./notes.js").Note[]} project the contents of one, or what it is to hold
   * @returns {Promise<string>} fails where vlk refuses it for this program
   */
  written(project) {
    const text = typeof project === "string" ? project : this.#projectOf(project);
    return this.#workers.ask({ name: "checked", args: [text] });
  }

  /** Whether the memory was not enough for what functions share. */
  get isAlone() {
    return this.#workers.isAlone;
  }

  /** @returns {Promise<Body>} */
  async code(address) {
    for (;;) {
      const shown = this.#shown;
      try {
        const [assembly, body] = await Promise.all([
          this.assembly(address),
          this.#ready().then(() => this.#ask("body", [address], true)),
        ]);
        if (shown !== this.#shown) continue;
        withTargets(body);
        return Object.assign(body, { address, assembly, names: shown });
      } catch (error) {
        if (shown === this.#shown) throw error;
      }
    }
  }

  /** @returns {Promise<Instruction[]>} */
  assembly(address) {
    return this.#ask("assembly", [address], true);
  }

  /** @returns {Promise<[user: string, times: number][]>} the functions that use it */
  users(address) {
    return this.#ask("users", [address], true);
  }

  /** @returns {Promise<[line: number, tokens: Token[]][]>} the lines of a function that use it */
  async places(ref, user) {
    await this.#ready();
    if (!ref.startsWith("{")) return this.#ask("places", [ref, user]);
    const body = await this.#ask("body", [user], false, undefined, ref);
    withTargets(body);
    return linesWith(ref, body);
  }

  /** @param {string} address of any of its instructions */
  functionAt(address) {
    const wanted = BigInt(address);
    return this.functions.find(({ address: from, size }) => {
      const at = wanted - BigInt(from);
      return at >= 0 && at < size;
    });
  }

  /**
   * An answer is kept, also one for notes that are tried; a question that failed is asked again. `about` is
   * what it is asked for.
   */
  #ask(name, addresses, isUrgent, tried, about = addresses[0]) {
    const shown = tried ? JSON.stringify(tried) : this.#shown;
    const key = [name, ...addresses, shown].join();
    if (!this.#answers.has(key)) {
      const isWanted = () => Boolean(tried) || (shown === this.#shown && [addresses[0], about].some(this.isWanted));
      const question = { name, args: addresses.map(BigInt), project: tried && this.#projectOf(tried) };
      const answer = this.#workers.ask(question, { isUrgent, isWanted }).then(JSON.parse);
      answer.catch(() => this.#answers.get(key) === answer && this.#answers.delete(key));
      this.#answers.set(key, answer);
    }
    return this.#answers.get(key);
  }

  close() {
    this.#workers.end();
  }
}
