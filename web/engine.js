// @ts-check
// A program as the page knows it, and the questions the page has about it.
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
  const end = () => workers.end();
  signal.addEventListener("abort", end);
  try {
    const architectures = await workers.opened;
    if (architectures) {
      end();
      const arch = await choose(architectures);
      signal.throwIfAborted();
      workers = new Workers(file, arch);
    }
    const { module } = await load();
    const vlk = await import("./vlk_wasm.js");
    await vlk.default({ module_or_path: module });
    isName = vlk.isName;
    return new Program(JSON.parse(await workers.ask("index")), file, workers);
  } catch (error) {
    end();
    throw error;
  } finally {
    signal.removeEventListener("abort", end);
  }
}

/** As vlk writes it into its project files. Only a page with https or on this computer has crypto.subtle. */
async function hashOf(file) {
  const hash = await crypto.subtle.digest("SHA-256", await file.arrayBuffer());
  return Array.from(new Uint8Array(hash), (byte) => byte.toString(16).padStart(2, "0")).join("");
}

export class Program {
  #workers;
  #answers = new Map();
  #prepared;
  /** How much of what the C of every function needs is found, up to 1. */
  progress = 0;
  onprogress = () => {};
  /** Whether what is on the page still waits for the C that is about an address. */
  isWanted = (address) => true;

  constructor(index, file, workers) {
    this.name = index.name;
    this.format = index.format;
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

    this.#workers = workers;
    this.isLarge = isLarge(file.size, this.functions.length);
    this.minutes = minutesFor(file.size, this.functions.length);
    /** The same for the same content, whatever the file is called; nothing where it cannot be told. */
    this.identity = hashOf(file).then(
      (hash) => `${hash} ${index.format}`,
      () => undefined,
    );
    // Where this fails, the first function that is asked for finds it, or tells what is wrong.
    this.#prepared = workers
      .prepare(this.functions.length, (done) => this.#tell(done))
      .catch(() => {})
      .then(() => this.#tell(1));
  }

  /** Whether the memory was not enough for what functions share. */
  get isAlone() {
    return this.#workers.isAlone;
  }

  #tell(done) {
    this.progress = done;
    this.onprogress();
  }

  /** @returns {Promise<Body>} */
  async code(address) {
    const [assembly, body] = await Promise.all([
      this.assembly(address),
      this.#prepared.then(() => this.#ask("body", [address], true)),
    ]);
    return Object.assign(body, { address, assembly });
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
  async places(address, user) {
    await this.#prepared;
    return this.#ask("places", [address, user]);
  }

  /** @param {string} address of any of its instructions */
  functionAt(address) {
    const wanted = BigInt(address);
    return this.functions.find(({ address: from, size }) => {
      const at = wanted - BigInt(from);
      return at >= 0 && at < size;
    });
  }

  /** An answer is kept; a question that failed is asked again when it comes again. */
  #ask(name, addresses, isUrgent) {
    const key = [name, ...addresses].join();
    if (!this.#answers.has(key)) {
      const isWanted = () => this.isWanted(addresses[0]);
      const answer = this.#workers.ask(name, addresses.map(BigInt), isUrgent, isWanted).then(JSON.parse);
      answer.catch(() => this.#answers.delete(key));
      this.#answers.set(key, answer);
    }
    return this.#answers.get(key);
  }

  close() {
    this.#workers.end();
  }
}
