// One instance of the module with the file open. It answers one question after the other.
import { Binary, architectures, initSync } from "./vlk_wasm.js";

let binary;
/** Whether it goes on without what all functions share. */
let isAlone = false;
/** Why the names and types it was given last are not those it has. */
let refused;

/** Opens the file, or tells between which architectures to choose. */
async function open({ module, file, arch, ...options }) {
  isAlone = options.isAlone;
  initSync({ module });
  const bytes = new Uint8Array(await file.arrayBuffer());
  const found = arch ? [arch] : JSON.parse(architectures(bytes));
  if (found.length > 1) return found;
  binary = new Binary(file.name, bytes, JSON.stringify({ arch }));
  if (isAlone) binary.shareNothing();
  return undefined;
}

/** The names, types and comments of a project file as vlk writes them. The instance keeps those it has. */
function checked(text) {
  const before = binary.project();
  binary.setProject(text);
  const written = binary.project();
  binary.setProject(before);
  return written;
}

function take(project) {
  refused = undefined;
  try {
    const isShared = binary.setProject(project);
    if (!isShared && isAlone) binary.shareNothing();
  } catch (error) {
    if (error.constructor !== Error) throw error;
    refused = error;
  }
}

async function answer({ project, found, analyses, name, args }) {
  if (project !== undefined) take(project);
  for (const part of found) binary.addFound(part);
  for (const part of analyses) binary.addAnalyses(new Uint8Array(await part.arrayBuffer()));
  if (refused && ["body", "places"].includes(name)) throw refused;
  const result = name === "checked" ? checked(...args) : binary[name](...args);
  if (name === "findPart") {
    const part = { found: result.takeFound(), analyses: result.takeAnalyses() };
    result.free();
    return part;
  }
  if (name !== "divide") return result;
  return result?.map((part) => {
    const { work, after } = part;
    part.free();
    return { work, after: [...after] };
  });
}

/** What is wrong with a project file comes with a code. */
const partsOf = ({ message }) => (message.startsWith('{"code"') ? JSON.parse(message) : { message });

/** A module that gets no more memory only stops. */
function reasonOf({ message }) {
  if (/unreachable|allocation|memory/i.test(message)) return "There was not enough memory.";
  if (/stack|recursion/i.test(message)) return "This is nested too deeply for the browser.";
  return message;
}

onmessage = async ({ data }) => {
  try {
    const result = await (data.module ? open(data) : answer(data));
    postMessage({ result }, data.name === "findPart" ? [result.found.buffer, result.analyses.buffer] : []);
  } catch (error) {
    // After anything but an error that vlk reports the instance cannot be used.
    const broken = error.constructor !== Error;
    const { message, code } = broken ? { message: reasonOf(error) } : partsOf(error);
    postMessage({ error: message, code, broken });
  }
};
