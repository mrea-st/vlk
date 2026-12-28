// @ts-check
// What the browser keeps. It may be forbidden, full or damaged; the page then works without it.

/** @returns {any} */
export function kept(name) {
  try {
    return JSON.parse(localStorage.getItem(name)) ?? {};
  } catch {
    return {};
  }
}

/** @returns {boolean} whether it is kept */
export function keep(name, value) {
  try {
    localStorage.setItem(name, JSON.stringify(value));
    return true;
  } catch {
    return false;
  }
}
