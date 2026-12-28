/** The module with at most `pages` of 64 KB for its memory. */
export function limited(module, pages) {
  let at = 8;
  const number = () => {
    let value = 0;
    for (let shift = 0; ; shift += 7) {
      const byte = module[at++];
      value += (byte & 0x7f) * 2 ** shift;
      if (byte < 0x80) return value;
    }
  };
  const written = (value) => (value < 0x80 ? [value] : [(value & 0x7f) | 0x80, ...written(value >>> 7)]);
  for (;;) {
    const from = at;
    const kind = module[at++];
    const size = number();
    const end = at + size;
    if (kind === 5) {
      at += 2;
      const memory = [1, 1, ...written(number()), ...written(pages)];
      return Buffer.concat([module.subarray(0, from), Buffer.from([5, memory.length, ...memory]), module.subarray(end)]);
    }
    at = end;
  }
}
