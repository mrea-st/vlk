declare const vlk: {
  /** Loads an ELF, PE/COFF, Mach-O or WebAssembly file without decompiling every function.
   * Embedded library sets are enabled unless defaultSignatures is false.
   * signatures adds JSON or gzip-compressed JSON databases; all enabled sets are matched together.
   * Reopening an unchanged file reuses cached analysis, even across scripts.
   * cache selects a persistent cache file; false disables it, true uses the default sidecar.
   * Omission uses VLK_CACHE (a path or "off"), then <binary>.vlk-cache.
   * Universal Mach-O files open the slice for this machine unless opts.arch picks another.
   * A static library or ZIP file opens opts.member, or its only executable or object; a dyld
   * shared cache opens the image opts.member names by its install path. */
  open(path: string, opts?: { cache?: string | boolean; project?: string; arch?: "arm64" | "arm64e" | "x86_64"; member?: string; raw?: RawOptions; unpack?: UnpackOptions; upx?: boolean; defaultSignatures?: boolean; signatures?: string[] }): Binary;
  /** Builds instruction signatures from a binary, static archive, or Rust rlib. */
  buildSignatures(path: string): { database: SignatureDb };
};

interface Binary {
  /** Absolute path of the file. */
  path: string;
  format: "elf" | "pe" | "coff" | "macho" | "wasm" | "other" | "raw";
  arch: "i386" | "x86_64" | "aarch64" | "arm32" | "riscv32" | "riscv64" | "mips32" | "mips64" | "powerpc" | "powerpc64" | "wasm32" | "unsupported";
  entry: Addr | null;
  slices: { arch: string; cpuType: number; cpuSubtype: number; offset: number; size: number }[];
  sliceOffset: number;
  /** The file the binary was taken from, or null. */
  container: { format: "ar" | "zip" | "dyld cache" | "kernel collection" | "im4p"; member: string; members: string[]; notes?: string[] } | null;
  /** Successful direct recovery; null when the input was not packed. */
  packing: { packer: string; version: string | null; method: string } | null;
  /** Report from bounded unpacking, or null when unpacking was not requested. */
  unpacking: UnpackReport | null;
  /** Save the complete recovered executable; destination must not already exist. */
  saveUnpacked(path: string): { saved: string };

  /** Renders functions concurrently in the supplied order, or in address order every function
   * the file holds code for.
   * addresses adds known instruction origins as comments and defaults to false.
   * Each result has either C or an error; one failure does not discard other results. */
  decompile(functions?: Func[], opts?: { addresses?: boolean }): { addr: Addr; code: string | null; error: string | null }[];

  /** C++ classes described by RTTI; empty when unsupported or absent. */
  classes(): CppClass[];

  /** Structures that no debug information declares, each with the functions that have a pointer to
   * it or name it. A tag tells the first place that shows the structure, not what it belongs to. */
  structures(): RecoveredStructure[];
  /** Generated header structure for this format and architecture; null if unavailable.
   * Names include the C tag, for example "struct IUnknownVtbl". */
  libraryType(name: string): LibraryRecord | null;
  /** Execute a function name or virtual address with explicit state and limits. */
  emulate(start: string | number, options?: EmulationOptions): EmulationReport;
  sections(): Section[];
  /** Compare two versions. Changed functions come first; ambiguous matches remain unmatched.
   * carryAnnotations writes only unannotated targets in the second binary's project. */
  compare(other: Binary, opts?: { carryAnnotations?: boolean }): ComparisonReport;
  /** Incoming references by default; from:true returns references made by the containing function.
   * The first navigation query builds a whole-binary index and can be slow.
   * Results carry failures; slice the xrefs array before returning it through MCP. */
  xrefs(target: string | number, opts?: { from?: boolean }): XrefResult;
  /** Call graph neighbors, excluding candidate indirect calls. Depth defaults to one. */
  callers(target: string | number, opts?: { depth?: number }): GraphResult;
  callees(target: string | number, opts?: { depth?: number }): GraphResult;
  /** Each direct call of the target with the arguments its caller passes; decompile adds each caller's C. */
  callSites(target: string | number, opts?: { decompile?: boolean }): CallSitesResult;
  /** Shortest call path including endpoints; empty if unreachable. Default depth: 32. */
  callPath(from: string | number, to: string | number, opts?: { depth?: number }): PathResult;
  /** File literals and recovered text; decode defaults to true. contains filters both arrays. */
  strings(opts?: { contains?: string; decode?: boolean }): StringsResult;
  /** Classifies URLs, domains, addresses, paths, registry keys, email addresses and user agents. */
  iocs(): IocResult;
  /** Uses of a number in the code of functions; an address only read, written or jumped to is
   * left out. Slice result.matches.
   * Pass a hex string for integers larger than JavaScript's safe integer range. */
  constants(value: string | number): ConstantsResult;
  /** Searches loaded sections. Hex bytes accept ?? wildcards.
   * Ranges are [start,end); every byte of a match must fit. Integer widths are bytes.
   * Use strings for integers outside JavaScript's safe range. */
  search(pattern: string | number, opts?: { encoding?: "hex" | "ascii" | "utf16" | "integer"; width?: 1 | 2 | 4 | 8; byteOrder?: "native" | "little" | "big"; start?: string | number; end?: string | number; section?: string }): ByteSearchResult;
  /** Reads complete values within one loaded section, in image byte order.
   * Types: u8/u16/u32/u64, i8/i16/i32/i64, f32/f64, pointer, cstring, utf16,
   * TYPE[N] or a debug struct NAME. Defaults to one value; at most 65536 values / 16 MiB.
   * u64 and pointers are hex strings; i64 is a decimal string. Other finite numbers are JSON numbers.
   * Nonfinite floats are strings. C strings must contain valid UTF-8; UTF-16 is strict. */
  readMemory(target: string | number, type: string, opts?: { count?: number }): MemoryReadResult;
  /** Full exact byte signatures, and groups of numbers in the code of one function.
   * Detection identifies constants, not an algorithm's purpose. Failures are navigation failures.
   * Slice matches before returning large results over MCP. */
  detectConstants(): DetectedConstantsResult;
  /** Writes immediately to the project file; pass open's project option for a writable location.
   * Name edits are reflected in subsequent lookups, summaries, navigation and C. */
  projectSet(annotation: ProjectAnnotation): { ok: boolean };
  projectGet(target: ProjectTarget): ProjectAnnotation | null;
  projectList(): ProjectAnnotation[];
  projectRemove(target: ProjectTarget): { removed: boolean };
  projectExport(): AnalysisProject;
  projectImport(project: AnalysisProject): { ok: boolean };

  /**
   * Every discovered function in address order, filtered by all given fields.
   * `name` matches a name or alias as a substring or a RegExp; `named: false` keeps unnamed functions only.
   */
  functions(filter?: { name?: string | RegExp; named?: boolean; minSize?: number }): Func[];

  /**
   * An address, an exact name, or a case-insensitive substring that matches exactly one name.
   * Addresses must be virtual function starts, not file offsets. No wildcard selector.
   * Throws with discovery guidance when nothing matches or when several functions match.
   */
  getFunction(nameOrAddr: string | number): Func;

  /** Instruction signatures from named functions at least 32 bytes long. */
  buildSignatures(): { database: SignatureDb };

  /** Unique instruction matches with agreeing direct calls. Applies names to unnamed functions
   * and invalidates the function-list cache; subsequent decompilations use the names. */
  identify(signatures: SignatureDb | string): { matches: Match[]; candidates: { addr: Addr; evidence: LibraryEvidence }[] };
}

// const db = vlk.open("libc.o").buildSignatures().database;
// vlk.open("stripped.bin").identify(db).matches.map((m) => `${m.addr} ${m.matched}`);

type ProjectStorage =
  | { kind: "register"; register: number }
  | { kind: "stack"; offset: number }
  | { kind: "definition"; register: number; block: Addr; statement: number };
type StructurePlace =
  | { kind: "parameter" | "local"; function: Addr; storage: ProjectStorage }
  | { kind: "result"; function: Addr }
  | { kind: "global"; address: Addr };
interface RecoveredStructure {
  name: string;
  place: StructurePlace | null;
  functions: Addr[];
}
type ProjectTarget =
  | { kind: "function" | "global" | "comment" | "classification"; address: Addr }
  | { kind: "parameter" | "local"; function: Addr; storage: ProjectStorage }
  | { kind: "signature"; function: Addr }
  | { kind: "declaration"; name: string }
  /** `element` is the offset of an array in the structure, for the structure of its elements. */
  | { kind: "structure"; place: StructurePlace; element?: Addr }
  | { kind: "member"; place: StructurePlace; element?: Addr; offset: Addr };
type ProjectAnnotation = { target: ProjectTarget; name?: string; c_type?: string; text?: string };
type AnalysisProject = { version: 1; binary_sha256: string; raw?: RawOptions; annotations: ProjectAnnotation[] };

type FunctionComparison = {
  first: ComparedFunction; second: ComparedFunction;
  rule: "name" | "shape" | "similarity"; similarity: number;
  cDiff: string; blockDiff: string;
};
type AnnotationTransfer = { source: ProjectTarget; destination: ProjectTarget | null; reason: string };
type ComparisonReport = {
  changed: FunctionComparison[]; identical: FunctionComparison[];
  onlyFirst: ComparedFunction[]; onlySecond: ComparedFunction[]; failures: string[];
  transfer: { copied: AnnotationTransfer[]; skipped: AnnotationTransfer[] } | null;
};
type ComparedFunction = Pick<Func, "addr" | "name" | "aliases" | "size" | "sizeEstimated" | "nameSources">;

/** Headerless bytes, mapped as one readable and executable region.
 * Defaults to little endian; big-endian code is read for mips32, mips64 and powerpc64 only,
 * and powerpc code is always big-endian. */
interface RawOptions {
  arch: "x86_64" | "i386" | "aarch64" | "arm32" | "thumb" | "riscv32" | "riscv64" | "mips32" | "mips64" | "powerpc" | "powerpc64";
  base: string | number;
  /** Defaults to base. Odd ARM addresses select Thumb mode. */
  entries?: (string | number)[];
  byteOrder?: "little" | "big";
}

interface UnpackOptions {
  /** Stop before this mapped virtual address. */
  stopAddress?: string;
  /** Maximum number of executed IR statements. Defaults to 200,000,000. */
  stepLimit?: number;
  /** Limit for distinct bytes written and mapped bytes saved. Defaults to 64 MiB. */
  memoryLimit?: number;
  /** Maximum elapsed time in milliseconds, at most 60,000. Unset by default. */
  timeLimitMs?: number;
}

interface UnpackReport {
  entry: string;
  newEntry: string | null;
  steps: number;
  stopReason: string;
  error: string | null;
  status: "unpacked" | "no unpacking observed";
  mappedRegions: { address: string; size: number }[];
  writtenRegions: { address: string; size: number }[];
  executedRegions: { address: string; size: number }[];
  unpacked: boolean;
}
