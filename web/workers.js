// @ts-check
// Runs the module in workers. One answers the page. Others find ahead what all functions share, and end.

/** With more of them, the longest part decides. */
const MOST = 8;
/** The share of the work that each step has in large programs. Joining the results is the rest. */
const STEPS = [0.15, 0.2, 0.6];
/** The bytes of a file that are worth another worker. */
const LEAST = 64 << 10;

/** The memory of the device in GB, as far as the browser tells it. */
const MEMORY = /** @type {any} */ (navigator).deviceMemory ?? 8;
/** The most bytes of analyses to keep. A function without one is analyzed when it is asked for. */
const KEPT = Math.min(MEMORY / 8, 1) * (256 << 20);

/** Together the workers take a quarter of the memory, each up to 80 MB and four times the file. */
function helpersFor({ size }) {
  const memory = MEMORY * 2 ** 28;
  const fitting = Math.floor(memory / ((80 << 20) + 4 * size)) - 1;
  return Math.max(Math.min(navigator.hardwareConcurrency, MOST, fitting, Math.ceil(size / LEAST)), 1);
}

/**
 * The module, which is fetched once: to be run, and as a file, which is the example.
 * @type {Promise<{ module: WebAssembly.Module, bytes: Blob }> | undefined}
 */
let loaded;
export function load() {
  loaded ??= fetchModule().catch((error) => {
    loaded = undefined;
    throw error;
  });
  return loaded;
}

async function fetchModule() {
  const answer = await fetch(new URL("vlk_wasm_bg.wasm", import.meta.url));
  if (!answer.ok) throw new Error(`vlk could not be loaded (${answer.status}).`);
  const copy = answer.clone();
  const [module, bytes] = await Promise.all([WebAssembly.compileStreaming(answer), copy.blob()]);
  return { module, bytes };
}

/** @typedef {{ name: string, args: any[] }} Question */

/** A worker with the file open. */
class Instance {
  #worker = new Worker(new URL("worker.js", import.meta.url), { type: "module" });
  #waiting = [];
  #ended;
  /** How many of the results of others it was given. */
  given = 0;

  constructor(file, arch) {
    this.#worker.onmessage = ({ data }) => {
      const { resolve, reject } = this.#waiting.shift();
      if ("error" in data) reject(Object.assign(new Error(data.error), { broken: data.broken }));
      else resolve(data.result);
    };
    this.#worker.onerror = ({ message }) =>
      this.end(Object.assign(new Error(message || "A worker could not be started."), { broken: true }));
    this.opened = load().then(({ module }) => this.#send({ module, file, arch }));
    this.opened.catch(() => {});
  }

  #send(message, moved = []) {
    if (this.#ended) return Promise.reject(this.#ended);
    return new Promise((resolve, reject) => {
      this.#waiting.push({ resolve, reject });
      this.#worker.postMessage(message, moved);
    });
  }

  /**
   * @param {Question} question
   * @param {Uint8Array[]} found
   * @param {Uint8Array[]} analyses are moved to the worker, and leave the list
   */
  async ask(question, found, analyses = []) {
    await this.opened;
    const news = found.slice(this.given);
    this.given = found.length;
    const moved = analyses.splice(0);
    const buffers = moved.map(({ buffer }) => buffer);
    return this.#send({ ...question, found: news, analyses: moved }, buffers);
  }

  end(reason = new DOMException("Stopped", "AbortError")) {
    this.#ended ??= reason;
    this.#worker.terminate();
    for (const { reject } of this.#waiting.splice(0)) reject(this.#ended);
  }
}

export class Workers {
  #create;
  #helperCount;
  #first;
  /** @type {Set<Instance>} */
  #helpers = new Set();
  #questions = [];
  #isAnswering = false;
  #isEnded = false;
  /** What every instance has to know, in the order it was found. */
  #found = [];
  /** The analyses the first instance is still to be given, and the bytes there is room for. */
  #analyses = [];
  #room = KEPT;

  /** @param {string} [arch] which program of a file that holds several */
  constructor(file, arch) {
    this.#create = () => new Instance(file, arch);
    this.#helperCount = helpersFor(file);
    this.#first = this.#create();
  }

  /** @returns {Promise<string[] | undefined>} the architectures to choose from, where there are several */
  get opened() {
    return this.#first.opened;
  }

  /**
   * An urgent question goes before all others, so that the last thing asked for on the page is next.
   * @returns {Promise<any>}
   */
  ask(name, args = [], isUrgent = false) {
    return new Promise((resolve, reject) => {
      this.#questions[isUrgent ? "unshift" : "push"]({ question: { name, args }, resolve, reject });
      if (!this.#isAnswering) this.#answer();
    });
  }

  async #answer() {
    this.#isAnswering = true;
    while (this.#questions.length) {
      const { question, resolve, reject } = this.#questions.shift();
      try {
        resolve(await this.#first.ask(question, this.#found, this.#analyses));
      } catch (error) {
        if (error.broken) this.#first = this.#replace(this.#first);
        reject(error);
      }
    }
    this.#isAnswering = false;
  }

  #replace(instance) {
    instance.end();
    return this.#isEnded ? instance : this.#create();
  }

  /**
   * Finds what the C of every function needs, step by step. What a helper fails to find is left to the
   * first instance.
   * @param {(done: number) => void} tell how much is done, up to 1
   */
  async prepare(tell) {
    const helpers = Array.from({ length: this.#helperCount }, this.#create);
    this.#helpers = new Set(helpers);
    try {
      let before = 0;
      for (const [step, share] of STEPS.entries()) {
        const parts = await this.ask("divide", [step]);
        await this.#find(parts, (done) => tell(before + (share * done) / parts.length));
        before += share;
      }
    } finally {
      for (const helper of this.#helpers) helper.end();
      this.#helpers.clear();
    }
    await this.ask("share");
  }

  /** @param {{ work: Uint8Array, after: number[] }[]} parts `after` tells which parts come before one */
  async #find(parts, tell) {
    const awaited = new Set(parts.flatMap(({ after }) => after));
    const left = new Set(parts.keys());
    const done = new Set();
    /** What no part of this step waits for is given with the next one. */
    const late = [];
    let changed = Promise.withResolvers();

    const help = async (helper) => {
      while (left.size && !this.#isEnded) {
        const next = [...left].find((at) => parts[at].after.every((before) => done.has(before)));
        if (next === undefined) {
          await changed.promise;
          continue;
        }
        left.delete(next);
        try {
          const question = { name: "findPart", args: [parts[next].work, this.#room > 0] };
          const { found, analyses } = await helper.ask(question, this.#found);
          (awaited.has(next) ? this.#found : late).push(found);
          if (analyses.length && analyses.length <= this.#room) {
            this.#room -= analyses.length;
            this.#analyses.push(analyses);
          }
        } catch (error) {
          if (error.broken) {
            this.#helpers.delete(helper);
            helper = this.#replace(helper);
            this.#helpers.add(helper);
          }
        }
        done.add(next);
        tell(done.size);
        changed.resolve();
        changed = Promise.withResolvers();
      }
    };
    await Promise.all([...this.#helpers].map(help));
    this.#found.push(...late);
  }

  end() {
    this.#isEnded = true;
    for (const instance of [this.#first, ...this.#helpers]) instance.end();
  }
}
