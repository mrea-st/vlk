// @ts-check
// Runs the module in workers. One writes the C, and one answers what needs only the instructions. Others find
// ahead what all functions share, and end.

/** With more of them, the longest part decides. */
const MOST = 8;
/** The share of the work that each step has in large programs. Joining the results is the rest. */
const STEPS = [0.15, 0.2, 0.6];
/** The functions that are worth another worker. */
const LEAST = 64;
/** The functions of a large program that a worker gets through in a minute. */
const PER_MINUTE = 7000;
/** The share of the work before the step that compares all functions. */
const APART = 0.4;

/** What needs only the instructions, and never waits for the C of a function. */
const WITHOUT_C = ["index", "assembly", "users", "project", "checked"];
/** The milliseconds after which it is looked at again whether anybody waits for what is being written. */
const PATIENCE = 500;

/** The memory of the device in GB, as far as the browser tells it. */
const MEMORY = /** @type {any} */ (navigator).deviceMemory ?? 8;
/** The most bytes of analyses to keep. A function without one is analyzed when it is asked for. */
const KEPT = Math.min(MEMORY / 8, 1) * (256 << 20);

/** About the bytes a worker takes for the module, the file, and what it finds of the functions. */
const memoryFor = (size, functions) => (20 << 20) + 3 * size + functions * 9 * 1024;

/** Whether a worker cannot compare all functions: a module has at most 4 GB, a small device less. */
const isTooLarge = (size, functions) => memoryFor(size, functions) > Math.min(MEMORY / 2, 4) * 2 ** 30;

/** Whether the page is to say that the program takes long and much memory. */
export const isLarge = (size, functions) => memoryFor(size, functions) > 512 << 20;

/** The first worker and the helpers together take a quarter of the memory. */
function helpersFor(size, functions) {
  const fitting = Math.floor((MEMORY * 2 ** 28) / memoryFor(size, functions)) - 1;
  return Math.max(Math.min(navigator.hardwareConcurrency, MOST, fitting, Math.ceil(functions / LEAST)), 1);
}

/** About how many minutes it takes to find what the functions share, as fives. */
export const minutesFor = (size, functions) =>
  Math.ceil(functions / PER_MINUTE / helpersFor(size, functions) / 5) * 5;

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

/**
 * @typedef {{ name: string, args?: any[], project?: string }} Question `project` where it is asked about
 *   other names and types than those of the program
 * @typedef {{ project?: string, found?: Uint8Array[], analyses?: Blob[] }} Known what an instance has to know
 */

/** A worker with the file open. */
class Instance {
  #worker;
  #waiting = [];
  #ended;
  /** How many of the results of others it was given, and which project. */
  #given = { project: undefined, found: 0, analyses: 0 };

  constructor(options) {
    this.#start(true);
    this.opened = load().then(({ module }) => this.#send({ module, ...options }));
    this.opened.catch(() => {});
  }

  /**
   * WebKit may fail to load the files of a worker where another was ended while it loaded them.
   * @param {boolean} mayFail whether it is started again then
   */
  #start(mayFail) {
    this.#worker = new Worker(new URL("worker.js", import.meta.url), { type: "module" });
    this.#worker.onmessage = ({ data }) => {
      const { resolve, reject } = this.#waiting.shift();
      const { error, code, broken } = data;
      if (error !== undefined) reject(Object.assign(new Error(error), { code, broken }));
      else resolve(data.result);
    };
    this.#worker.onerror = ({ message }) => {
      if (message || !mayFail) {
        this.end(Object.assign(new Error(message || "A worker could not be started."), { broken: true }));
        return;
      }
      this.#worker.terminate();
      this.#start(false);
      // Until it has the file open it is asked for nothing else.
      for (const { message } of this.#waiting) this.#worker.postMessage(message);
    };
  }

  #send(message) {
    if (this.#ended) return Promise.reject(this.#ended);
    return new Promise((resolve, reject) => {
      this.#waiting.push({ message, resolve, reject });
      this.#worker.postMessage(message);
    });
  }

  /**
   * @param {Question} question
   * @param {Known} known
   */
  async ask({ name, args = [], project }, known) {
    await this.opened;
    const given = this.#given;
    const { found = [], analyses = [] } = known;
    project ??= known.project;
    this.#given = { project, found: found.length, analyses: analyses.length };
    return this.#send({
      name,
      args,
      project: project === given.project ? undefined : project,
      found: found.slice(given.found),
      analyses: analyses.slice(given.analyses),
    });
  }

  end(reason = new DOMException("Stopped", "AbortError")) {
    this.#ended ??= reason;
    this.#worker.terminate();
    for (const { reject } of this.#waiting.splice(0)) reject(this.#ended);
  }
}

export class Workers {
  #create;
  #size;
  #first;
  /** Answers what needs no C. */
  #second;
  /** @type {Set<Instance>} */
  #helpers = new Set();
  #questions = [];
  /** The question the first instance is at. */
  #current;
  #isEnded = false;
  /** Whether the first instance knows all it is to know before the first function is written. */
  #isShared = false;
  /** Whether it goes on without what all functions share, since the memory is not enough for that. */
  isAlone = false;
  /** What every instance has to know, in the order it was found. */
  #found = [];
  /** The analyses for an instance that writes C, and the bytes there is room for. */
  #analyses = [];
  #room = KEPT;
  /** @type {string | undefined} the names and types that C is written with, as a project file */
  project;

  /** @param {string} [arch] which program of a file that holds several */
  constructor(file, arch) {
    this.#create = () => new Instance({ file, arch, isAlone: this.isAlone });
    this.#size = file.size;
    this.#first = this.#create();
    this.#second = this.#create();
  }

  /** @returns {Promise<string[] | undefined>} the architectures to choose from, where there are several */
  get opened() {
    return this.#first.opened;
  }

  /** @returns {Known} */
  get #known() {
    return { project: this.project, found: this.#found, analyses: this.#analyses };
  }

  /**
   * An urgent question goes before all others, so that the last thing asked for on the page is next.
   * `isWanted` tells whether anybody still waits for the answer.
   * @param {Question} question
   * @param {{ isUrgent?: boolean, isWanted?: () => boolean }} [how]
   * @returns {Promise<any>}
   */
  ask(question, { isUrgent = false, isWanted = () => true } = {}) {
    if (WITHOUT_C.includes(question.name)) return this.#askSecond(question);
    return this.#askFirst(question, isUrgent, isWanted);
  }

  /** Where the second instance cannot be used, the first one answers too. */
  async #askSecond(question) {
    const second = this.#second;
    try {
      return await second.ask(question, { project: this.project });
    } catch (error) {
      if (!error.broken) throw error;
      second.end();
      if (this.#second === second) this.#second = this.#create();
      return this.#askFirst(question, true);
    }
  }

  #askFirst(question, isUrgent, isWanted = () => true) {
    return new Promise((resolve, reject) => {
      this.#questions[isUrgent ? "unshift" : "push"]({ question, isWanted, resolve, reject });
      if (!this.#current) this.#answer();
    });
  }

  /** Looks whether the first instance is at what nobody waits for, while something else is wanted. */
  async #watch(asked) {
    while (this.#current === asked) {
      await new Promise((resolve) => setTimeout(resolve, PATIENCE));
      const wanted = this.#questions.find(({ isWanted }) => isWanted());
      if (wanted && this.#current === asked && !asked.isWanted()) await this.#overtake(asked, wanted);
    }
  }

  /**
   * A new instance answers what is wanted, and takes the place of the first one if it is faster. That is not
   * certain: the first one may be done soon, and has the C of many functions that others need.
   */
  async #overtake(asked, wanted) {
    const isOpen = () => wanted.isWanted() && (this.#current === wanted || this.#questions.includes(wanted));
    const next = this.#create();
    this.#helpers.add(next);
    const timer = setInterval(() => isOpen() || next.end(), PATIENCE);
    try {
      await next.ask({ name: "share" }, this.#known);
      wanted.resolve(await next.ask(wanted.question, this.#known));
      this.#questions = this.#questions.filter((question) => question !== wanted);
      if ([asked, wanted].includes(this.#current)) {
        this.#first.end();
        this.#first = next;
      }
    } catch {
      // Both together may have been too much for the memory.
      if (this.#current === asked && isOpen()) this.#restart();
    }
    clearInterval(timer);
    this.#helpers.delete(next);
    if (this.#first !== next) next.end();
  }

  async #answer() {
    while (this.#questions.length) {
      const asked = this.#questions.shift();
      this.#current = asked;
      this.#watch(asked);
      const { question, isWanted, resolve, reject, isAgain } = asked;
      try {
        if (!isWanted()) throw new DOMException("Nobody waits for this", "AbortError");
        const answer = await this.#first.ask(question, this.#known);
        if (question.name === "share") this.#isShared = true;
        resolve(answer);
      } catch (error) {
        const isStep = ["divide", "share"].includes(question.name);
        // The memory may have been full of what was asked before.
        if (error.broken && !isAgain && !isStep) this.#questions.unshift({ ...asked, isAgain: true });
        else reject(error);
        if (error.broken) this.#restart();
      }
    }
    this.#current = undefined;
  }

  /** The new first instance takes in what all functions share, unless the one before failed at that. */
  #restart() {
    if (this.#isShared) {
      this.#isShared = false;
      const question = { name: "share" };
      this.#questions.unshift({ question, isWanted: () => true, resolve() {}, reject() {} });
    } else {
      this.isAlone = true;
      this.#found = [];
      this.#endHelpers();
    }
    this.#first.end();
    if (!this.#isEnded) this.#first = this.#create();
  }

  #endHelpers() {
    for (const helper of this.#helpers) helper.end();
    this.#helpers.clear();
  }

  /**
   * Finds what the C of every function needs, step by step. What a helper fails to find is left to the
   * first instance.
   * @param {number} functions how many there are
   * @param {(done: number) => void} tell how much is done, up to 1
   */
  async prepare(functions, tell) {
    if (isTooLarge(this.#size, functions)) {
      this.isAlone = true;
      await this.ask({ name: "shareNothing" });
    }
    const first = this.#first;
    const steps = this.isAlone ? STEPS.slice(0, -1).map((share) => share / APART) : STEPS;
    this.#helpers = new Set(Array.from({ length: helpersFor(this.#size, functions) }, this.#create));
    try {
      let before = 0;
      for (const [step, share] of steps.entries()) {
        const parts = await this.ask({ name: "divide", args: [step] });
        const isLast = step === steps.length - 1;
        await this.#find(parts, isLast, (done) => tell(before + (share * done) / parts.length));
        if (this.#first !== first) return;
        before += share;
      }
    } finally {
      this.#endHelpers();
    }
    await this.ask({ name: "share" });
  }

  /**
   * @param {{ work: Uint8Array, after: number[] }[]} parts `after` tells which parts come before one
   * @param {boolean} isLast a helper that finds no part left ends
   */
  async #find(parts, isLast, tell) {
    const first = this.#first;
    const awaited = new Set(parts.flatMap(({ after }) => after));
    const left = new Set(parts.keys());
    const done = new Set();
    /** What no part of this step waits for is given with the next one. */
    const late = [];
    let changed = Promise.withResolvers();

    const help = async (helper) => {
      let isProven = false;
      while (left.size && this.#helpers.has(helper)) {
        const next = [...left].find((at) => parts[at].after.every((before) => done.has(before)));
        if (next === undefined) {
          await changed.promise;
          continue;
        }
        left.delete(next);
        try {
          const question = { name: "findPart", args: [parts[next].work, this.#room > 0] };
          const known = { project: this.project, found: this.#found };
          const { found, analyses } = await helper.ask(question, known);
          isProven = true;
          (awaited.has(next) ? this.#found : late).push(found);
          if (analyses.length && analyses.length <= this.#room) {
            this.#room -= analyses.length;
            this.#analyses.push(new Blob([analyses]));
          }
        } catch (error) {
          if (error.broken && this.#helpers.delete(helper)) {
            helper.end();
            // Where one breaks at its first part, another would too.
            if (isProven) this.#helpers.add((helper = this.#create()));
            isProven = false;
          }
        }
        done.add(next);
        tell(done.size);
        changed.resolve();
        changed = Promise.withResolvers();
      }
      if (isLast && this.#helpers.delete(helper)) helper.end();
    };
    await Promise.all([...this.#helpers].map(help));
    if (this.#first === first) this.#found.push(...late);
  }

  end() {
    this.#isEnded = true;
    this.#endHelpers();
    this.#first.end();
    this.#second.end();
  }
}
