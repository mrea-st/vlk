/** Hex string such as "0x1e0". */
type Addr = string;

interface Section {
  name: string;
  addr: Addr;
  size: number;
  executable: boolean;
}

interface Simplification {
  simplified: boolean;
  predicatesRemoved: number;
  dispatcherStatesRemoved: number;
  mbaExpressionsSimplified: number;
}

interface Card {
  addr: Addr;
  name: string | null;
  aliases?: string[];
  nameSources: string[];
  library?: LibraryEvidence;
  size: number | null;
  sizeEstimated?: true;
  section: string | null;
  /** Why the function is hard to analyze: "boundary-unknown", "name-unknown". */
  hardReasons: string[];
  /** Why the function could not be lifted; the IR fields are then absent. */
  liftError?: string;
  blocks?: number;
  /** Instructions the lifter could not translate. */
  unsupported?: number;
  strings?: string[];
  /** Identifier-like words taken from the strings. */
  nameHints?: string[];
  /** Fields read through pointer parameters, as "param +offset:type". */
  accesses?: string[];
  /** Recovered structure declarations shared across direct pointer flows. */
  structures?: string[];
  /** Inferred layouts with byte offsets, access types and known array strides. */
  structureLayouts?: StructureLayout[];
  /** Proven predicate and constant dispatcher removals. */
  simplification: Simplification;
  disasmPreview: string[];
  approxTokens: number;
}

interface DisassemblyLine {
  addr: Addr;
  instruction: string;
  comment: string | null;
}

interface StructureField {
  /** Hexadecimal byte offset from the structure pointer. */
  offset: Addr;
  /** The member it is in, as the C prints it. */
  name: string;
  /** C access type; it need not match the original source type. */
  type: string;
  /** Access width in bytes. */
  size: number;
}

interface StructureLayout {
  /** Generated C structure tag. */
  name: string;
  /** A place that shows it, for a `structure` or `member` target of an annotation. */
  place?: StructurePlace;
  /** Set for the elements of an array at this offset of the structure at `place`. */
  element?: Addr;
  /** Known array stride in bytes, or null when unknown. */
  elementSize: number | null;
  /** End of the last observed field, excluding unobserved trailing bytes. */
  minimumSize: number;
  /** Overlapping access views do not prove that the source used a union. */
  fields: StructureField[];
}

interface Reference {
  guid: { names: string[]; value: string; bytes: number[] } | null;
  addr: Addr;
  section: string;
  text: string | null;
  /** Set when `addr` holds a pointer: where it points. */
  pointer: Addr | null;
}

interface Signature {
  return: string;
  params: { name: string; type: string }[];
  /** Named parameters, including those passed on the stack. */
  parameterCount: number;
  callingConvention: string;
  variadic: boolean;
}

interface LibraryEvidence {
  /** Exact within the enabled sets, ambiguous between names, or not confirmed by the call graph. */
  certainty: "exact" | "ambiguous" | "unconfirmed";
  candidates: { name: string; set: string }[];
}

interface SignatureDb {
  version: number;
  entries: { name: string; isa: string; size: number; hash: string; tokens: string[]; bytes: number[]; calls: string[]; set?: string; constants?: number[][] }[];
  sources: string[];
}

interface Match {
  addr: Addr;
  size: number | null;
  /** The name the binary already gives the function, if any. */
  current: string | null;
  matched: string;
  evidence: LibraryEvidence;
}

interface Xref {
  function: Addr;
  block: Addr;
  statement: number;
  target: Addr;
  kind: "call" | "tailCall" | "resolvedCall" | "candidateCall" | "jumpTable" | "read" | "write" | "address";
  name: string | null;
}

interface NavigationFailure {
  function: Addr;
  error: string;
}

interface XrefResult {
  xrefs: Xref[];
  failures: NavigationFailure[];
}

interface GraphResult {
  functions: { addr: Addr; name: string | null }[];
  failures: NavigationFailure[];
}

interface CallSite {
  function: Addr;
  name: string | null;
  /** The call instruction, when known. */
  at: Addr | null;
  /** Null when the argument count could not be recovered. */
  args: CallArgument[] | null;
}

interface CallArgument {
  /** The argument as the analysis IR writes it. */
  ir: string;
  /** Set when the argument is a constant. */
  value: Addr | null;
  /** The string literal at `value`, if any. */
  string: string | null;
  /** Every constant the argument can be, when each write of its register assigns one; null when unknown. */
  values: { value: Addr; string: string | null }[] | null;
}

interface CallSitesResult {
  sites: CallSite[];
  /** Pseudo-C of each calling function by address, present when decompile was requested; null where it failed. */
  code?: Record<Addr, string | null>;
  failures: NavigationFailure[];
}

interface PathResult {
  path: Addr[];
  failures: NavigationFailure[];
}

interface StringLiteral {
  addr: Addr;
  section: string;
  encoding: "ascii" | "utf8" | "utf16le" | "utf16be";
  text: string;
  bytes: number;
  xrefs: Xref[];
}

interface StringsResult {
  strings: StringLiteral[];
  decodedStrings: DecodedString[];
  decodedConfigurations: DecodedConfiguration[];
  failures: NavigationFailure[];
}

interface IocResult {
  indicators: {
    kind: string;
    value: string;
    sources: ("staticString" | "decodedString" | "staticConstant")[];
    references: { function: Addr; address: Addr }[];
  }[];
}

/** Observed text from known inputs; addresses belong to the emulated address space. */
interface DecodedString {
  addr: Addr;
  function: Addr;
  site: Addr;
  decoder: Addr;
  decoderName: string | null;
  key: number | null;
  stack: boolean;
  encoding: "utf8" | "utf16le";
  text: string;
  evidence: string[];
}

interface DecodedConfiguration {
  addr: Addr;
  function: Addr;
  site: Addr;
  decoder: Addr;
  decoderName: string | null;
  key: number | null;
  text: string;
  /** Calls that consumed bytes from the decoded buffer. */
  evidence: string[];
  fields: ConfigurationField[];
}

interface ConfigurationField {
  name: string;
  value: string | number;
}

interface ConstantMatch {
  instruction: Addr;
  value: Addr;
  function: Addr;
}

interface ConstantsResult {
  matches: ConstantMatch[];
  failures: NavigationFailure[];
}

interface FunctionSummary {
  /** Export-name candidates for addresses looked up by the hash of a name. */
  apiHashes: ApiHash[];
  inlineFunctions: InlineFunction[];
  simplification: Simplification;
  addr: Addr;
  name: string | null;
  size: number | null;
  /** "partial" when any of `gaps` is nonzero or true. */
  status: "complete" | "partial";
  gaps: SummaryGaps;
  signature: Signature;
  /** Where the signature comes from; "recovered" means inferred from the code. */
  signatureSource: "annotation" | "debug information" | "recovered";
  calls: RecoveredCall[];
  callees: Addr[];
  imports: string[];
  strings: StringLiteral[];
  incomingXrefs: number;
  outgoingXrefs: number;
  failures: NavigationFailure[];
}

interface SummaryGaps {
  untranslatedInstructions: number;
  /** Indirect calls with neither a target nor candidates. */
  unresolvedIndirectCalls: number;
  unknownArgumentCounts: number;
  extentUnknown: boolean;
}

/** A name match alone does not establish which library is loaded at runtime. */
interface ApiHash {
  /** The indirect call for an address that is called, otherwise the call of the resolver. */
  block: Addr;
  statement: number;
  use: "called" | "stored" | "returned";
  resolver: Addr;
  routine: Addr;
  hash: string;
  candidates: string[];
  /** Whether every name was compared; an emulated resolver stops at its first match. */
  complete: boolean;
}

/** Calls remaining in the analyzed IR; statement numbers are not machine addresses. */
interface RecoveredCall {
  block: Addr;
  statement: number;
  target: Addr | null;
  indirect: boolean;
  callingConvention: string;
  /** Null when the argument count could not be recovered. */
  argumentCount: number | null;
  candidates: Addr[];
  /** A usable declaration or the callee's recovered signature, when available. */
  signature: Signature | null;
}

/** Memory effects replaced by calls in the selected C body. */
interface InlineFunction {
  function: string;
  bytes: number | null;
}

/** Names from runtime descriptors, without inferred data member sizes. */
interface CppClass {
  name: string;
  typeInfo: Addr;
  bases: CppBase[];
  vtables: CppVtable[];
}

interface CppBase {
  name: string;
  offset: number | null;
  isVirtual: boolean;
  isPublic: boolean;
  vtableOffset: number | null;
  vbtable: CppVirtualBase | null;
}

interface CppVirtualBase {
  pointerOffset: number;
  entryOffset: number;
  memberOffset: number;
}

interface CppVtable {
  address: Addr;
  offset: number;
  constructionDisplacement: number | null;
  methods: CppMethod[];
}

interface CppMethod {
  slot: number;
  address: Addr;
  name: string | null;
}

/** One complete pattern match within a loaded section. */
interface ByteSearchMatch {
  addr: Addr;
  section: string;
  function: Addr | null;
}
interface ByteSearchResult {
  matches: ByteSearchMatch[];
}
/** Complete values decoded within one loaded section. */
interface MemoryReadResult {
  addr: Addr;
  type: string;
  values: unknown[];
  bytes: number;
}
/** An exact data signature or a complete group of numbers in one function's code. */
interface DetectedConstant {
  name: string;
  addr: Addr;
  size: number;
  section: string | null;
  byteOrder: "bytes" | "little" | "big" | null;
  kind: "data" | "immediates";
  functions: Addr[];
}
interface DetectedConstantsResult {
  matches: DetectedConstant[];
  failures: NavigationFailure[];
}
/** A structure layout extracted from target compiler headers. */
interface LibraryRecord {
  name: string;
  size: number;
  alignment: number;
  opaque: boolean;
  /** Fields whose types are supported; gaps represent omitted bytes. */
  fields: LibraryField[];
}

interface LibraryField {
  name: string;
  offset: number;
  width: number;
  cType: string;
  function: LibraryFunction | null;
}

interface LibraryFunction {
  parameters: string[];
  returnType: string;
  callingConvention: "c" | "stdcall" | "fastcall" | "thiscall" | "win64";
  variadic: boolean;
}
