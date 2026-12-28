// One instance of the module with the file open. It answers one question after the other.
import { Binary, architectures, initSync } from "./vlk_wasm.js";

let binary;

/** Opens the file, or tells between which architectures to choose. */
async function open({ module, file, arch }) {
  initSync({ module });
  const bytes = new Uint8Array(await file.arrayBuffer());
  const found = arch ? [arch] : JSON.parse(architectures(bytes));
  if (found.length > 1) return found;
  binary = new Binary(file.name, bytes, JSON.stringify({ arch }));
  return undefined;
}

function answer({ found, analyses, name, args }) {
  for (const part of found) binary.addFound(part);
  for (const part of analyses) binary.addAnalyses(part);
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

onmessage = async ({ data }) => {
  try {
    const result = await (data.module ? open(data) : answer(data));
    postMessage({ result }, data.name === "findPart" ? [result.found.buffer, result.analyses.buffer] : []);
  } catch (error) {
    // After anything but an error that vlk reports the instance cannot be used.
    postMessage({ error: error.message, broken: error.constructor !== Error });
  }
};
