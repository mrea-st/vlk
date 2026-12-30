// One instance of the module with the file open. It answers one question after the other.
import { Binary, architectures, initSync } from "./vlk_wasm.js";

let binary;

/** Opens the file, or tells between which architectures to choose. */
async function open({ module, file, arch, isAlone }) {
  initSync({ module });
  const bytes = new Uint8Array(await file.arrayBuffer());
  const found = arch ? [arch] : JSON.parse(architectures(bytes));
  if (found.length > 1) return found;
  binary = new Binary(file.name, bytes, JSON.stringify({ arch }));
  if (isAlone) binary.shareNothing();
  return undefined;
}

async function answer({ found, analyses, name, args }) {
  for (const part of found) binary.addFound(part);
  for (const part of analyses) binary.addAnalyses(new Uint8Array(await part.arrayBuffer()));
  const result = binary[name](...args);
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
    postMessage({ error: broken ? reasonOf(error) : error.message, broken });
  }
};
