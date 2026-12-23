//! Swift's mangled names, read by the grammar of the Swift ABI's mangling
//! (docs/ABI/Mangling.rst in the Swift repository) and printed the way the
//! Swift toolchain prints them. A name that uses a part of the grammar this
//! reader does not know is left as it is.

use std::rc::Rc;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Kind {
    Global,
    Suffix,
    Module,
    Identifier,
    PrivateDeclName,
    LocalDeclName,
    PrefixOperator,
    PostfixOperator,
    InfixOperator,
    Number,
    Type,
    Class,
    Structure,
    Enum,
    Protocol,
    TypeAlias,
    Extension,
    BoundGenericClass,
    BoundGenericStructure,
    BoundGenericEnum,
    BoundGenericProtocol,
    BoundGenericTypeAlias,
    TypeList,
    BuiltinTypeName,
    Tuple,
    TupleElement,
    TupleElementName,
    VariadicMarker,
    FirstElementMarker,
    EmptyList,
    FunctionType,
    NoEscapeFunctionType,
    ArgumentTuple,
    ReturnType,
    ThrowsAnnotation,
    TypedThrowsAnnotation,
    AsyncAnnotation,
    ConcurrentFunctionType,
    LabelList,
    InOut,
    Shared,
    Owned,
    Metatype,
    ExistentialMetatype,
    ProtocolList,
    ProtocolListWithAnyObject,
    DependentGenericParamType,
    DependentGenericParamCount,
    DependentGenericSignature,
    DependentGenericType,
    DependentGenericConformanceRequirement,
    DependentGenericSameTypeRequirement,
    DependentMemberType,
    DependentAssociatedTypeRef,
    Function,
    Variable,
    Subscript,
    Static,
    Getter,
    Setter,
    ModifyAccessor,
    ReadAccessor,
    GlobalGetter,
    WillSet,
    DidSet,
    UnsafeAddressor,
    UnsafeMutableAddressor,
    Constructor,
    Allocator,
    Destructor,
    Deallocator,
    IVarInitializer,
    IVarDestroyer,
    Initializer,
    DefaultArgumentInitializer,
    ExplicitClosure,
    ImplicitClosure,
    ProtocolConformance,
    Directness,
    FieldOffset,
    TypeMetadata,
    FullTypeMetadata,
    TypeMetadataAccessFunction,
    TypeMetadataLazyCache,
    TypeMetadataCompletionFunction,
    TypeMetadataInstantiationFunction,
    TypeMetadataInstantiationCache,
    TypeMetadataSingletonInitializationCache,
    GenericTypeMetadataPattern,
    Metaclass,
    NominalTypeDescriptor,
    ClassMetadataBaseOffset,
    MethodLookupFunction,
    PropertyDescriptor,
    ProtocolDescriptor,
    ProtocolConformanceDescriptor,
    ReflectionMetadataFieldDescriptor,
    ReflectionMetadataBuiltinDescriptor,
    ReflectionMetadataAssocTypeDescriptor,
    ValueWitnessTable,
    ProtocolWitnessTable,
    ProtocolWitnessTableAccessor,
    LazyProtocolWitnessTableAccessor,
    LazyProtocolWitnessTableCacheVariable,
    MethodDescriptor,
    DispatchThunk,
    ProtocolWitness,
    MergedFunction,
    ObjCAttribute,
    NonObjCAttribute,
    DynamicAttribute,
    DirectMethodReferenceAttribute,
    PartialApplyForwarder,
    PartialApplyObjCForwarder,
    AsyncFunctionPointer,
    GenericSpecialization,
    GenericSpecializationNotReAbstracted,
    GenericSpecializationParam,
    IsSerialized,
    SpecializationPassId,
    ValueWitness,
    Outlined,
    ProtocolRequirementsBaseDescriptor,
    AssociatedTypeDescriptor,
    ModuleDescriptor,
    TypeMetadataDemanglingCache,
    TypeMetadataMangledNameRef,
    MetadataInstantiationCache,
    ProtocolWitnessTablePattern,
    BaseWitnessTableAccessor,
    BaseConformanceDescriptor,
}

#[derive(Debug)]
struct Node {
    kind: Kind,
    text: String,
    index: u64,
    children: Vec<Rc<Node>>,
    /// The most nodes from this one down to a leaf.
    depth: usize,
}

type Pointer = Rc<Node>;

fn node(kind: Kind) -> Pointer {
    with(kind, Vec::new())
}

fn make(kind: Kind, text: String, index: u64, children: Vec<Pointer>) -> Pointer {
    let depth = 1 + children.iter().map(|child| child.depth).max().unwrap_or(0);
    Rc::new(Node {
        kind,
        text,
        index,
        children,
        depth,
    })
}

fn text(kind: Kind, text: impl Into<String>) -> Pointer {
    make(kind, text.into(), 0, Vec::new())
}

fn number(kind: Kind, index: u64) -> Pointer {
    make(kind, String::new(), index, Vec::new())
}

fn with(kind: Kind, children: Vec<Pointer>) -> Pointer {
    make(kind, String::new(), 0, children)
}

fn of_type(child: Pointer) -> Pointer {
    with(Kind::Type, vec![child])
}

impl Node {
    fn child(&self, index: usize) -> Option<&Pointer> {
        self.children.get(index)
    }

    fn child_of(&self, kind: Kind) -> Option<&Pointer> {
        self.children.iter().find(|child| child.kind == kind)
    }
}

fn is_context(kind: Kind) -> bool {
    use Kind as K;
    matches!(
        kind,
        K::Module
            | K::Class
            | K::Structure
            | K::Enum
            | K::Protocol
            | K::TypeAlias
            | K::Extension
            | K::Function
            | K::Variable
            | K::Subscript
            | K::Static
            | K::Getter
            | K::Setter
            | K::ModifyAccessor
            | K::ReadAccessor
            | K::GlobalGetter
            | K::WillSet
            | K::DidSet
            | K::UnsafeAddressor
            | K::UnsafeMutableAddressor
            | K::Constructor
            | K::Allocator
            | K::Destructor
            | K::Deallocator
            | K::IVarInitializer
            | K::IVarDestroyer
            | K::Initializer
            | K::DefaultArgumentInitializer
            | K::ExplicitClosure
            | K::ImplicitClosure
    )
}

fn is_entity(kind: Kind) -> bool {
    kind == Kind::Type || is_context(kind)
}

fn is_decl_name(kind: Kind) -> bool {
    matches!(
        kind,
        Kind::Identifier
            | Kind::LocalDeclName
            | Kind::PrivateDeclName
            | Kind::PrefixOperator
            | Kind::PostfixOperator
            | Kind::InfixOperator
    )
}

fn is_requirement(kind: Kind) -> bool {
    matches!(
        kind,
        Kind::DependentGenericConformanceRequirement | Kind::DependentGenericSameTypeRequirement
    )
}

fn is_function_attribute(kind: Kind) -> bool {
    matches!(
        kind,
        Kind::MergedFunction
            | Kind::ObjCAttribute
            | Kind::NonObjCAttribute
            | Kind::DynamicAttribute
            | Kind::DirectMethodReferenceAttribute
            | Kind::PartialApplyForwarder
            | Kind::PartialApplyObjCForwarder
            | Kind::AsyncFunctionPointer
            | Kind::GenericSpecialization
            | Kind::GenericSpecializationNotReAbstracted
    )
}

/// The printed form of `name`, if it is a Swift symbol this reader knows
/// every part of.
pub(crate) fn demangle(name: &str) -> Option<String> {
    let name = name.strip_prefix('_').unwrap_or(name);
    let mangled = name.strip_prefix("$s")?;
    let (mangled, suffix) = match mangled.find('.') {
        Some(dot) => (&mangled[..dot], Some(&mangled[dot..])),
        None => (mangled, None),
    };
    let mut demangler = Demangler {
        text: mangled.as_bytes(),
        position: 0,
        stack: Vec::new(),
        substitutions: Vec::new(),
        words: Vec::new(),
    };
    let global = demangler.symbol(suffix)?;
    let mut printer = Printer {
        out: String::new(),
        depth: 0,
        nodes: 0,
        valid: true,
    };
    printer.print(&global, false);
    printer.valid.then_some(printer.out)
}

const MAX_WORDS: usize = 26;
const MAX_REPEAT: u64 = 2048;
const MAX_DEPTH: usize = 768;

struct Demangler<'a> {
    text: &'a [u8],
    position: usize,
    stack: Vec<Pointer>,
    substitutions: Vec<Pointer>,
    words: Vec<String>,
}

impl Demangler<'_> {
    fn symbol(&mut self, suffix: Option<&str>) -> Option<Pointer> {
        while self.position < self.text.len() {
            let operator = self.operator()?;
            // A tree deeper than any printer follows is refused while it is
            // made, so that none is taken apart by recursion either.
            if operator.depth > MAX_DEPTH {
                return None;
            }
            self.stack.push(operator);
        }
        // Attributes on top apply to what follows them; a forwarder holds the
        // rest.
        let mut attributes = Vec::new();
        while let Some(attribute) = self.pop_if(is_function_attribute) {
            attributes.push(attribute);
        }
        let mut innermost: Vec<Pointer> = Vec::new();
        for node in std::mem::take(&mut self.stack) {
            innermost.push(if node.kind == Kind::Type {
                node.child(0)?.clone()
            } else {
                node
            });
        }
        if let Some(suffix) = suffix {
            innermost.push(text(Kind::Suffix, suffix));
        }
        let forwarder = |kind| {
            matches!(
                kind,
                Kind::PartialApplyForwarder | Kind::PartialApplyObjCForwarder
            )
        };
        let split = attributes
            .iter()
            .position(|attribute| forwarder(attribute.kind))
            .map_or(attributes.len(), |at| at + 1);
        let mut levels = vec![attributes[..split].to_vec()];
        let mut rest = &attributes[split..];
        while !rest.is_empty() {
            let at = rest
                .iter()
                .position(|attribute| forwarder(attribute.kind))
                .map_or(rest.len(), |at| at + 1);
            levels.push(rest[..at].to_vec());
            rest = &rest[at..];
        }
        let mut inner = innermost;
        while let Some(mut level) = levels.pop() {
            if let Some(last) = level.pop() {
                if forwarder(last.kind) {
                    level.push(with(last.kind, inner));
                    inner = level;
                } else {
                    level.push(last);
                    level.extend(inner);
                    inner = level;
                }
            }
        }
        if inner.is_empty() {
            return None;
        }
        Some(with(Kind::Global, inner))
    }

    fn peek(&self) -> u8 {
        self.text.get(self.position).copied().unwrap_or(0)
    }

    fn next(&mut self) -> u8 {
        let byte = self.peek();
        if byte != 0 {
            self.position += 1;
        }
        byte
    }

    fn next_if(&mut self, byte: u8) -> bool {
        if self.peek() == byte {
            self.position += 1;
            true
        } else {
            false
        }
    }

    fn push_back(&mut self) {
        self.position -= 1;
    }

    fn pop(&mut self) -> Option<Pointer> {
        self.stack.pop()
    }

    fn pop_kind(&mut self, kind: Kind) -> Option<Pointer> {
        self.pop_if(|found| found == kind)
    }

    fn pop_if(&mut self, accept: impl Fn(Kind) -> bool) -> Option<Pointer> {
        if accept(self.stack.last()?.kind) {
            self.stack.pop()
        } else {
            None
        }
    }

    fn natural(&mut self) -> Option<u64> {
        if !self.peek().is_ascii_digit() {
            return None;
        }
        let mut value: u64 = 0;
        while self.peek().is_ascii_digit() {
            value = value
                .checked_mul(10)?
                .checked_add(u64::from(self.next() - b'0'))?;
        }
        Some(value)
    }

    /// `_` for zero, or a number and `_` for one more than the number.
    fn index(&mut self) -> Option<u64> {
        if self.next_if(b'_') {
            return Some(0);
        }
        let value = self.natural()?;
        if !self.next_if(b'_') {
            return None;
        }
        value.checked_add(1)
    }

    fn operator(&mut self) -> Option<Pointer> {
        let byte = self.next();
        Some(match byte {
            b'0'..=b'9' => {
                self.push_back();
                self.identifier()?
            }
            b'A' => self.multi_substitution()?,
            b'B' => self.builtin()?,
            b'C' => self.nominal(Kind::Class)?,
            b'E' => self.extension()?,
            b'F' => self.plain_function()?,
            b'G' => self.bound_generic()?,
            b'K' => node(Kind::ThrowsAnnotation),
            b'L' => self.local_identifier()?,
            b'M' => self.metadata()?,
            b'N' => with(Kind::TypeMetadata, vec![self.pop_kind(Kind::Type)?]),
            b'O' => self.nominal(Kind::Enum)?,
            b'P' => self.nominal(Kind::Protocol)?,
            b'Q' => self.archetype()?,
            b'R' => self.requirement()?,
            b'S' => self.standard_substitution()?,
            b'T' => self.thunk()?,
            b'V' => self.nominal(Kind::Structure)?,
            b'W' => self.witness()?,
            b'X' => self.special_type()?,
            b'Y' => self.type_annotation()?,
            b'Z' => with(Kind::Static, vec![self.pop_if(is_entity)?]),
            b'a' => self.nominal(Kind::TypeAlias)?,
            b'c' => self.function_type(Kind::FunctionType)?,
            b'd' => node(Kind::VariadicMarker),
            b'f' => self.function_entity()?,
            b'h' => of_type(with(Kind::Shared, vec![self.pop_kind(Kind::Type)?])),
            b'i' => self.subscript()?,
            b'l' => self.generic_signature(false)?,
            b'm' => of_type(with(Kind::Metatype, vec![self.pop_kind(Kind::Type)?])),
            b'n' => of_type(with(Kind::Owned, vec![self.pop_kind(Kind::Type)?])),
            b'o' => self.operator_identifier()?,
            b'p' => of_type(self.protocol_list()?),
            b'q' => of_type(self.generic_parameter_index()?),
            b'r' => self.generic_signature(true)?,
            b's' => text(Kind::Module, "Swift"),
            b't' => self.tuple()?,
            b'u' => {
                let signature = self.pop_kind(Kind::DependentGenericSignature)?;
                let ty = self.pop_kind(Kind::Type)?;
                of_type(with(Kind::DependentGenericType, vec![signature, ty]))
            }
            b'v' => {
                let variable = self.entity(Kind::Variable)?;
                self.accessor(variable)?
            }
            b'w' => self.value_witness()?,
            b'x' => of_type(parameter(0, 0)),
            b'y' => node(Kind::EmptyList),
            b'z' => of_type(with(Kind::InOut, vec![self.pop_kind(Kind::Type)?])),
            b'_' => node(Kind::FirstElementMarker),
            _ => return None,
        })
    }

    fn identifier(&mut self) -> Option<Pointer> {
        let mut words = false;
        if self.next_if(b'0') {
            // Punycode, `00`, is not read.
            if self.peek() == b'0' {
                return None;
            }
            words = true;
        }
        let mut identifier = String::new();
        loop {
            while words && self.peek().is_ascii_alphabetic() {
                let byte = self.next();
                let word = if byte.is_ascii_lowercase() {
                    usize::from(byte - b'a')
                } else {
                    words = false;
                    usize::from(byte - b'A')
                };
                identifier.push_str(self.words.get(word)?);
            }
            if self.next_if(b'0') {
                break;
            }
            let length = usize::try_from(self.natural()?).ok()?;
            if length == 0 {
                return None;
            }
            let end = self.position.checked_add(length)?;
            let slice = std::str::from_utf8(self.text.get(self.position..end)?).ok()?;
            identifier.push_str(slice);
            let bytes = slice.as_bytes();
            let mut start = None;
            for at in 0..=bytes.len() {
                let byte = bytes.get(at).copied().unwrap_or(0);
                if let Some(from) = start
                    && word_end(byte, bytes[at - 1])
                {
                    if at - from >= 2 && self.words.len() < MAX_WORDS {
                        self.words.push(slice[from..at].to_owned());
                    }
                    start = None;
                }
                if start.is_none() && word_start(byte) {
                    start = Some(at);
                }
            }
            self.position = end;
            if !words {
                break;
            }
        }
        if identifier.is_empty() {
            return None;
        }
        let identifier = text(Kind::Identifier, identifier);
        self.substitutions.push(identifier.clone());
        Some(identifier)
    }

    fn operator_identifier(&mut self) -> Option<Pointer> {
        const OPERATORS: &[u8; 26] = b"& @/= >    <*!|+?%-~   ^ .";
        let name = self.pop_kind(Kind::Identifier)?;
        let mut operator = String::new();
        for character in name.text.chars() {
            if !character.is_ascii() {
                operator.push(character);
                continue;
            }
            if !character.is_ascii_lowercase() {
                return None;
            }
            let mapped = OPERATORS[usize::from(character as u8 - b'a')];
            if mapped == b' ' {
                return None;
            }
            operator.push(char::from(mapped));
        }
        let kind = match self.next() {
            b'i' => Kind::InfixOperator,
            b'p' => Kind::PrefixOperator,
            b'P' => Kind::PostfixOperator,
            _ => return None,
        };
        Some(text(kind, operator))
    }

    fn local_identifier(&mut self) -> Option<Pointer> {
        if self.next_if(b'L') {
            let discriminator = self.pop_kind(Kind::Identifier)?;
            let name = self.pop_if(is_decl_name)?;
            return Some(with(Kind::PrivateDeclName, vec![discriminator, name]));
        }
        if self.next_if(b'l') {
            let discriminator = self.pop_kind(Kind::Identifier)?;
            return Some(with(Kind::PrivateDeclName, vec![discriminator]));
        }
        let discriminator = number(Kind::Number, self.index()?);
        let name = self.pop_if(is_decl_name)?;
        Some(with(Kind::LocalDeclName, vec![discriminator, name]))
    }

    fn multi_substitution(&mut self) -> Option<Pointer> {
        let mut repeat: Option<u64> = None;
        loop {
            let byte = self.next();
            if byte.is_ascii_lowercase() {
                let found = self.repeated(repeat, usize::from(byte - b'a'))?;
                self.stack.push(found);
                repeat = None;
            } else if byte.is_ascii_uppercase() {
                return self.repeated(repeat, usize::from(byte - b'A'));
            } else if byte == b'_' {
                let index = match repeat {
                    Some(count) => usize::try_from(count).ok()?.checked_add(27)?,
                    None => 26,
                };
                return self.substitutions.get(index).cloned();
            } else if byte.is_ascii_digit() {
                self.push_back();
                repeat = Some(self.natural()?);
            } else {
                return None;
            }
        }
    }

    fn repeated(&mut self, repeat: Option<u64>, index: usize) -> Option<Pointer> {
        let found = self.substitutions.get(index)?.clone();
        let count = repeat.unwrap_or(1);
        if count > MAX_REPEAT {
            return None;
        }
        for _ in 1..count {
            self.stack.push(found.clone());
        }
        Some(found)
    }

    fn standard_substitution(&mut self) -> Option<Pointer> {
        match self.next() {
            b'o' => return Some(text(Kind::Module, "__C")),
            b'C' => return Some(text(Kind::Module, "__C_Synthesized")),
            b'g' => {
                let wrapped = self.pop_kind(Kind::Type)?;
                let optional = of_type(with(
                    Kind::BoundGenericEnum,
                    vec![
                        swift_type(Kind::Enum, "Optional"),
                        with(Kind::TypeList, vec![wrapped]),
                    ],
                ));
                self.substitutions.push(optional.clone());
                return Some(optional);
            }
            0 => return None,
            _ => self.push_back(),
        }
        let repeat = if self.peek().is_ascii_digit() {
            self.natural()?
        } else {
            1
        };
        if repeat > MAX_REPEAT || self.peek() == b'c' {
            return None;
        }
        let found = standard_type(self.next())?;
        for _ in 1..repeat {
            self.stack.push(found.clone());
        }
        Some(found)
    }

    fn builtin(&mut self) -> Option<Pointer> {
        let name = match self.next() {
            b'b' => "BridgeObject".to_owned(),
            b'B' => "UnsafeValueBuffer".to_owned(),
            b'e' => "Executor".to_owned(),
            b'f' => format!("FPIEEE{}", self.builtin_size()?),
            b'i' => format!("Int{}", self.builtin_size()?),
            b'I' => "IntLiteral".to_owned(),
            b'O' => "UnknownObject".to_owned(),
            b'o' => "NativeObject".to_owned(),
            b'p' => "RawPointer".to_owned(),
            b't' => "SILToken".to_owned(),
            b'w' => "Word".to_owned(),
            b'c' => "RawUnsafeContinuation".to_owned(),
            b'D' => "DefaultActorStorage".to_owned(),
            b'j' => "Job".to_owned(),
            _ => return None,
        };
        Some(of_type(text(
            Kind::BuiltinTypeName,
            format!("Builtin.{name}"),
        )))
    }

    fn builtin_size(&mut self) -> Option<u64> {
        let size = self.index()?.checked_sub(1)?;
        (size > 0 && size <= 4096).then_some(size)
    }

    fn pop_module(&mut self) -> Option<Pointer> {
        if let Some(identifier) = self.pop_kind(Kind::Identifier) {
            return Some(text(Kind::Module, identifier.text.clone()));
        }
        self.pop_kind(Kind::Module)
    }

    fn pop_context(&mut self) -> Option<Pointer> {
        if let Some(module) = self.pop_module() {
            return Some(module);
        }
        if let Some(ty) = self.pop_kind(Kind::Type) {
            if ty.children.len() != 1 {
                return None;
            }
            let child = ty.child(0)?;
            return is_context(child.kind).then(|| child.clone());
        }
        self.pop_if(is_context)
    }

    fn nominal(&mut self, kind: Kind) -> Option<Pointer> {
        let name = self.pop_if(is_decl_name)?;
        let context = self.pop_context()?;
        let ty = of_type(with(kind, vec![context, name]));
        self.substitutions.push(ty.clone());
        Some(ty)
    }

    fn pop_any_generic(&mut self) -> Option<Pointer> {
        let ty = self.pop_kind(Kind::Type)?;
        let child = ty.child(0)?;
        matches!(
            child.kind,
            Kind::Class | Kind::Structure | Kind::Enum | Kind::Protocol | Kind::TypeAlias
        )
        .then(|| child.clone())
    }

    fn extension(&mut self) -> Option<Pointer> {
        let signature = self.pop_kind(Kind::DependentGenericSignature);
        let module = self.pop_module()?;
        let ty = self.pop_any_generic()?;
        let mut children = vec![module, ty];
        children.extend(signature);
        Some(with(Kind::Extension, children))
    }

    fn bound_generic(&mut self) -> Option<Pointer> {
        let mut lists = Vec::new();
        loop {
            let mut list = Vec::new();
            while let Some(ty) = self.pop_kind(Kind::Type) {
                list.push(ty);
            }
            list.reverse();
            lists.push(with(Kind::TypeList, list));
            if self.pop_kind(Kind::EmptyList).is_some() {
                break;
            }
            self.pop_kind(Kind::FirstElementMarker)?;
        }
        let nominal = self.pop_any_generic()?;
        let bound = of_type(bind(&nominal, &lists, 0)?);
        self.substitutions.push(bound.clone());
        Some(bound)
    }

    fn function_type(&mut self, kind: Kind) -> Option<Pointer> {
        let mut children = Vec::new();
        children.extend(
            self.pop_if(|kind| {
                matches!(kind, Kind::ThrowsAnnotation | Kind::TypedThrowsAnnotation)
            }),
        );
        children.extend(self.pop_kind(Kind::ConcurrentFunctionType));
        children.extend(self.pop_kind(Kind::AsyncAnnotation));
        children.push(self.parameters(Kind::ArgumentTuple)?);
        children.push(self.parameters(Kind::ReturnType)?);
        Some(of_type(with(kind, children)))
    }

    fn parameters(&mut self, kind: Kind) -> Option<Pointer> {
        let parameters = if self.pop_kind(Kind::EmptyList).is_some() {
            of_type(node(Kind::Tuple))
        } else {
            self.pop_kind(Kind::Type)?
        };
        Some(with(kind, vec![parameters]))
    }

    /// The labels of the parameters of `ty`, if it is a function's type, as
    /// the stack has them under it.
    fn labels(&mut self, ty: Option<&Pointer>) -> Option<Option<Pointer>> {
        if self.pop_kind(Kind::EmptyList).is_some() {
            return Some(Some(node(Kind::LabelList)));
        }
        let Some(ty) = ty.filter(|ty| ty.kind == Kind::Type) else {
            return Some(None);
        };
        let mut function = ty.child(0)?;
        if function.kind == Kind::DependentGenericType {
            function = function.child(1)?.child(0)?;
        }
        if !matches!(
            function.kind,
            Kind::FunctionType | Kind::NoEscapeFunctionType
        ) {
            return Some(None);
        }
        let arguments = function.child_of(Kind::ArgumentTuple)?;
        let parameters = arguments.child(0)?.child(0)?;
        let count = if parameters.kind == Kind::Tuple {
            parameters.children.len()
        } else {
            1
        };
        if count == 0 {
            return Some(None);
        }
        let mut labels = Vec::new();
        let mut named = false;
        for _ in 0..count {
            let label = self.pop()?;
            match label.kind {
                Kind::Identifier => named = true,
                Kind::FirstElementMarker => {}
                _ => return None,
            }
            labels.push(label);
        }
        if !named {
            return Some(Some(node(Kind::LabelList)));
        }
        labels.reverse();
        Some(Some(with(Kind::LabelList, labels)))
    }

    fn plain_function(&mut self) -> Option<Pointer> {
        let signature = self.pop_kind(Kind::DependentGenericSignature);
        let mut ty = self.function_type(Kind::FunctionType)?;
        let labels = self.labels(Some(&ty))?;
        if let Some(signature) = signature {
            ty = of_type(with(Kind::DependentGenericType, vec![signature, ty]));
        }
        let name = self.pop_if(is_decl_name)?;
        let context = self.pop_context()?;
        let mut children = vec![context, name];
        children.extend(labels);
        children.push(ty);
        Some(with(Kind::Function, children))
    }

    fn entity(&mut self, kind: Kind) -> Option<Pointer> {
        let ty = self.pop_kind(Kind::Type)?;
        let labels = self.labels(Some(&ty))?;
        let name = self.pop_if(is_decl_name)?;
        let context = self.pop_context()?;
        let mut children = vec![context, name];
        children.extend(labels);
        children.push(ty);
        Some(with(kind, children))
    }

    fn subscript(&mut self) -> Option<Pointer> {
        let private = self.pop_kind(Kind::PrivateDeclName);
        let ty = self.pop_kind(Kind::Type)?;
        let labels = self.labels(Some(&ty))?;
        let context = self.pop_context()?;
        let mut children = vec![context];
        children.extend(labels);
        children.push(ty);
        children.extend(private);
        let subscript = with(Kind::Subscript, children);
        self.accessor(subscript)
    }

    fn accessor(&mut self, storage: Pointer) -> Option<Pointer> {
        let kind = match self.next() {
            b's' => Kind::Setter,
            b'g' => Kind::Getter,
            b'G' => Kind::GlobalGetter,
            b'w' => Kind::WillSet,
            b'W' => Kind::DidSet,
            b'r' => Kind::ReadAccessor,
            b'M' => Kind::ModifyAccessor,
            b'a' if self.next_if(b'u') => Kind::UnsafeMutableAddressor,
            b'l' if self.next_if(b'u') => Kind::UnsafeAddressor,
            b'p' => return Some(storage),
            _ => return None,
        };
        Some(with(kind, vec![storage]))
    }

    fn function_entity(&mut self) -> Option<Pointer> {
        enum Arguments {
            None,
            TypeAndName,
            TypeAndIndex,
            Index,
        }
        let (arguments, kind) = match self.next() {
            b'D' => (Arguments::None, Kind::Deallocator),
            b'd' => (Arguments::None, Kind::Destructor),
            b'E' => (Arguments::None, Kind::IVarDestroyer),
            b'e' => (Arguments::None, Kind::IVarInitializer),
            b'i' => (Arguments::None, Kind::Initializer),
            b'C' => (Arguments::TypeAndName, Kind::Allocator),
            b'c' => (Arguments::TypeAndName, Kind::Constructor),
            b'U' => (Arguments::TypeAndIndex, Kind::ExplicitClosure),
            b'u' => (Arguments::TypeAndIndex, Kind::ImplicitClosure),
            b'A' => (Arguments::Index, Kind::DefaultArgumentInitializer),
            _ => return None,
        };
        let mut name_or_index = None;
        let mut ty = None;
        let mut labels = None;
        match arguments {
            Arguments::None => {}
            Arguments::TypeAndName => {
                name_or_index = self.pop_kind(Kind::PrivateDeclName);
                ty = Some(self.pop_kind(Kind::Type)?);
                labels = self.labels(ty.as_ref())?;
            }
            Arguments::TypeAndIndex => {
                name_or_index = Some(number(Kind::Number, self.index()?));
                ty = Some(self.pop_kind(Kind::Type)?);
            }
            Arguments::Index => name_or_index = Some(number(Kind::Number, self.index()?)),
        }
        let mut children = vec![self.pop_context()?];
        match arguments {
            Arguments::None => {}
            Arguments::Index => children.extend(name_or_index),
            Arguments::TypeAndName => {
                children.extend(labels);
                children.extend(ty);
                children.extend(name_or_index);
            }
            Arguments::TypeAndIndex => {
                children.extend(name_or_index);
                children.extend(ty);
            }
        }
        Some(with(kind, children))
    }

    fn tuple(&mut self) -> Option<Pointer> {
        let mut elements = Vec::new();
        if self.pop_kind(Kind::EmptyList).is_none() {
            loop {
                let first = self.pop_kind(Kind::FirstElementMarker).is_some();
                let mut element = Vec::new();
                element.extend(self.pop_kind(Kind::VariadicMarker));
                if let Some(name) = self.pop_kind(Kind::Identifier) {
                    element.push(text(Kind::TupleElementName, name.text.clone()));
                }
                element.push(self.pop_kind(Kind::Type)?);
                elements.push(with(Kind::TupleElement, element));
                if first {
                    break;
                }
            }
            elements.reverse();
        }
        Some(of_type(with(Kind::Tuple, elements)))
    }

    fn protocol_list(&mut self) -> Option<Pointer> {
        let mut protocols = Vec::new();
        if self.pop_kind(Kind::EmptyList).is_none() {
            loop {
                let first = self.pop_kind(Kind::FirstElementMarker).is_some();
                protocols.push(self.pop_protocol()?);
                if first {
                    break;
                }
            }
            protocols.reverse();
        }
        Some(with(
            Kind::ProtocolList,
            vec![with(Kind::TypeList, protocols)],
        ))
    }

    fn pop_protocol(&mut self) -> Option<Pointer> {
        if let Some(ty) = self.pop_kind(Kind::Type) {
            return (ty.child(0)?.kind == Kind::Protocol).then_some(ty);
        }
        let name = self.pop_if(is_decl_name)?;
        let context = self.pop_context()?;
        Some(of_type(with(Kind::Protocol, vec![context, name])))
    }

    fn special_type(&mut self) -> Option<Pointer> {
        match self.next() {
            b'E' => self.function_type(Kind::NoEscapeFunctionType),
            b'l' => Some(of_type(with(
                Kind::ProtocolListWithAnyObject,
                vec![self.protocol_list()?],
            ))),
            b'p' => Some(of_type(with(
                Kind::ExistentialMetatype,
                vec![self.pop_kind(Kind::Type)?],
            ))),
            _ => None,
        }
    }

    fn type_annotation(&mut self) -> Option<Pointer> {
        match self.next() {
            b'a' => Some(node(Kind::AsyncAnnotation)),
            b'b' => Some(node(Kind::ConcurrentFunctionType)),
            b'K' => Some(with(
                Kind::TypedThrowsAnnotation,
                vec![self.pop_kind(Kind::Type)?],
            )),
            _ => None,
        }
    }

    fn generic_parameter_index(&mut self) -> Option<Pointer> {
        if self.next_if(b'd') {
            let depth = self.index()?.checked_add(1)?;
            let index = self.index()?;
            return Some(parameter(depth, index));
        }
        if self.next_if(b'z') {
            return Some(parameter(0, 0));
        }
        Some(parameter(0, self.index()?.checked_add(1)?))
    }

    fn generic_signature(&mut self, counted: bool) -> Option<Pointer> {
        let mut children = Vec::new();
        if counted {
            while !self.next_if(b'l') {
                let count = if self.next_if(b'z') {
                    0
                } else {
                    self.index()?.checked_add(1)?
                };
                children.push(number(Kind::DependentGenericParamCount, count));
            }
        } else {
            children.push(number(Kind::DependentGenericParamCount, 1));
        }
        let counts = children.len();
        while let Some(requirement) = self.pop_if(is_requirement) {
            children.push(requirement);
        }
        children[counts..].reverse();
        Some(with(Kind::DependentGenericSignature, children))
    }

    fn requirement(&mut self) -> Option<Pointer> {
        enum Subject {
            Generic,
            Associated,
            Substitution,
        }
        enum Constraint {
            Protocol,
            BaseClass,
            SameType,
        }
        let (constraint, subject) = match self.next() {
            b'b' => (Constraint::BaseClass, Subject::Generic),
            b'c' => (Constraint::BaseClass, Subject::Associated),
            b'B' => (Constraint::BaseClass, Subject::Substitution),
            b's' => (Constraint::SameType, Subject::Generic),
            b't' => (Constraint::SameType, Subject::Associated),
            b'S' => (Constraint::SameType, Subject::Substitution),
            b'p' => (Constraint::Protocol, Subject::Associated),
            b'Q' => (Constraint::Protocol, Subject::Substitution),
            0 => return None,
            byte if byte.is_ascii_lowercase() || byte.is_ascii_uppercase() => {
                if !matches!(byte, b'd' | b'z') {
                    return None;
                }
                self.push_back();
                (Constraint::Protocol, Subject::Generic)
            }
            _ => {
                self.push_back();
                (Constraint::Protocol, Subject::Generic)
            }
        };
        let subject = match subject {
            Subject::Generic => of_type(self.generic_parameter_index()?),
            Subject::Associated => {
                let base = self.generic_parameter_index()?;
                let ty = self.associated_type(Some(base))?;
                self.substitutions.push(ty.clone());
                ty
            }
            Subject::Substitution => self.pop_kind(Kind::Type)?,
        };
        Some(match constraint {
            Constraint::Protocol => with(
                Kind::DependentGenericConformanceRequirement,
                vec![subject, self.pop_protocol()?],
            ),
            Constraint::BaseClass => with(
                Kind::DependentGenericConformanceRequirement,
                vec![subject, self.pop_kind(Kind::Type)?],
            ),
            Constraint::SameType => with(
                Kind::DependentGenericSameTypeRequirement,
                vec![subject, self.pop_kind(Kind::Type)?],
            ),
        })
    }

    fn associated_type_name(&mut self) -> Option<Pointer> {
        let protocol = self.pop_kind(Kind::Type);
        if protocol.as_ref().is_some_and(|protocol| {
            protocol.child(0).map(|child| child.kind) != Some(Kind::Protocol)
        }) {
            return None;
        }
        let name = self.pop_kind(Kind::Identifier)?;
        let mut reference = vec![text(Kind::Identifier, name.text.clone())];
        reference.extend(protocol);
        Some(with(Kind::DependentAssociatedTypeRef, reference))
    }

    fn associated_type(&mut self, base: Option<Pointer>) -> Option<Pointer> {
        let reference = self.associated_type_name()?;
        let base = match base {
            Some(base) => of_type(base),
            None => self.pop_kind(Kind::Type)?,
        };
        Some(of_type(with(
            Kind::DependentMemberType,
            vec![base, reference],
        )))
    }

    fn archetype(&mut self) -> Option<Pointer> {
        let base = match self.next() {
            b'x' => None,
            b'y' => Some(self.generic_parameter_index()?),
            b'z' => Some(parameter(0, 0)),
            _ => return None,
        };
        let ty = self.associated_type(base)?;
        self.substitutions.push(ty.clone());
        Some(ty)
    }

    fn pop_conformance(&mut self) -> Option<Pointer> {
        if self
            .stack
            .last()
            .is_some_and(|top| top.kind == Kind::DependentGenericSignature)
        {
            return None;
        }
        let module = self.pop_module()?;
        let protocol = self.pop_protocol()?;
        let ty = self.pop_kind(Kind::Type)?;
        Some(with(Kind::ProtocolConformance, vec![ty, protocol, module]))
    }

    fn metadata(&mut self) -> Option<Pointer> {
        let of_ty =
            |kind| move |this: &mut Self| Some(with(kind, vec![this.pop_kind(Kind::Type)?]));
        match self.next() {
            b'a' => of_ty(Kind::TypeMetadataAccessFunction)(self),
            b'B' => of_ty(Kind::ReflectionMetadataBuiltinDescriptor)(self),
            b'F' => of_ty(Kind::ReflectionMetadataFieldDescriptor)(self),
            b'f' => of_ty(Kind::FullTypeMetadata)(self),
            b'i' => of_ty(Kind::TypeMetadataInstantiationFunction)(self),
            b'I' => of_ty(Kind::TypeMetadataInstantiationCache)(self),
            b'l' => of_ty(Kind::TypeMetadataSingletonInitializationCache)(self),
            b'L' => of_ty(Kind::TypeMetadataLazyCache)(self),
            b'm' => of_ty(Kind::Metaclass)(self),
            b'n' => of_ty(Kind::NominalTypeDescriptor)(self),
            b'o' => of_ty(Kind::ClassMetadataBaseOffset)(self),
            b'P' => of_ty(Kind::GenericTypeMetadataPattern)(self),
            b'r' => of_ty(Kind::TypeMetadataCompletionFunction)(self),
            b'u' => of_ty(Kind::MethodLookupFunction)(self),
            b'A' => Some(with(
                Kind::ReflectionMetadataAssocTypeDescriptor,
                vec![self.pop_conformance()?],
            )),
            b'c' => Some(with(
                Kind::ProtocolConformanceDescriptor,
                vec![self.pop_conformance()?],
            )),
            b'p' => Some(with(Kind::ProtocolDescriptor, vec![self.pop_protocol()?])),
            b'V' => Some(with(
                Kind::PropertyDescriptor,
                vec![self.pop_if(is_entity)?],
            )),
            b'd' => of_ty(Kind::TypeMetadataDemanglingCache)(self),
            b'R' => of_ty(Kind::TypeMetadataMangledNameRef)(self),
            b'K' => Some(with(Kind::MetadataInstantiationCache, vec![self.pop()?])),
            b'X' if self.next_if(b'M') => {
                Some(with(Kind::ModuleDescriptor, vec![self.pop_module()?]))
            }
            _ => None,
        }
    }

    fn witness(&mut self) -> Option<Pointer> {
        match self.next() {
            b'V' => Some(with(
                Kind::ValueWitnessTable,
                vec![self.pop_kind(Kind::Type)?],
            )),
            b'v' => {
                let directness = match self.next() {
                    b'd' => 0,
                    b'i' => 1,
                    _ => return None,
                };
                Some(with(
                    Kind::FieldOffset,
                    vec![
                        number(Kind::Directness, directness),
                        self.pop_if(is_entity)?,
                    ],
                ))
            }
            b'P' => Some(with(
                Kind::ProtocolWitnessTable,
                vec![self.pop_conformance()?],
            )),
            b'a' => Some(with(
                Kind::ProtocolWitnessTableAccessor,
                vec![self.pop_conformance()?],
            )),
            b'p' => Some(with(
                Kind::ProtocolWitnessTablePattern,
                vec![self.pop_conformance()?],
            )),
            b'b' => {
                let protocol = self.pop_kind(Kind::Type)?;
                let conformance = self.pop_conformance()?;
                Some(with(
                    Kind::BaseWitnessTableAccessor,
                    vec![conformance, protocol],
                ))
            }
            b'O' => {
                let code = self.next();
                let name = match code {
                    b'y' => "outlined copy of ",
                    b'e' => "outlined consume of ",
                    b'r' => "outlined retain of ",
                    b's' => "outlined release of ",
                    b'b' => "outlined init with take of ",
                    b'c' => "outlined init with copy of ",
                    b'd' => "outlined assign with take of ",
                    b'f' => "outlined assign with copy of ",
                    b'h' => "outlined destroy of ",
                    _ => return None,
                };
                let signature = self.pop_kind(Kind::DependentGenericSignature);
                let mut children = vec![self.pop_kind(Kind::Type)?];
                children.extend(signature);
                Some(make(
                    Kind::Outlined,
                    name.to_owned(),
                    u64::from(matches!(code, b'y' | b'e')),
                    children,
                ))
            }
            kind @ (b'l' | b'L') => {
                let conformance = self.pop_conformance()?;
                let ty = self.pop_kind(Kind::Type)?;
                let kind = if kind == b'l' {
                    Kind::LazyProtocolWitnessTableAccessor
                } else {
                    Kind::LazyProtocolWitnessTableCacheVariable
                };
                Some(with(kind, vec![ty, conformance]))
            }
            _ => None,
        }
    }

    fn thunk(&mut self) -> Option<Pointer> {
        Some(match self.next() {
            b'q' => with(Kind::MethodDescriptor, vec![self.pop_if(is_entity)?]),
            b'j' => with(Kind::DispatchThunk, vec![self.pop_if(is_entity)?]),
            b'W' => {
                let entity = self.pop_if(is_entity)?;
                let conformance = self.pop_conformance()?;
                with(Kind::ProtocolWitness, vec![conformance, entity])
            }
            b'm' => node(Kind::MergedFunction),
            b'o' => node(Kind::ObjCAttribute),
            b'O' => node(Kind::NonObjCAttribute),
            b'D' => node(Kind::DynamicAttribute),
            b'd' => node(Kind::DirectMethodReferenceAttribute),
            b'A' => node(Kind::PartialApplyForwarder),
            b'a' => node(Kind::PartialApplyObjCForwarder),
            b'u' => node(Kind::AsyncFunctionPointer),
            b'L' => with(
                Kind::ProtocolRequirementsBaseDescriptor,
                vec![self.pop_protocol()?],
            ),
            b'l' => with(
                Kind::AssociatedTypeDescriptor,
                vec![self.associated_type_name()?],
            ),
            b'b' => {
                let requirement = self.pop_protocol()?;
                let protocol = self.pop_protocol()?;
                with(Kind::BaseConformanceDescriptor, vec![protocol, requirement])
            }
            b'g' => self.specialization(Kind::GenericSpecialization)?,
            b'G' => self.specialization(Kind::GenericSpecializationNotReAbstracted)?,
            _ => return None,
        })
    }

    fn specialization(&mut self, kind: Kind) -> Option<Pointer> {
        let serialized = self.next_if(b'q');
        let pass = self.next();
        if !pass.is_ascii_digit() {
            return None;
        }
        let mut children = Vec::new();
        if serialized {
            children.push(node(Kind::IsSerialized));
        }
        children.push(number(Kind::SpecializationPassId, u64::from(pass - b'0')));
        let mut types = Vec::new();
        if self.pop_kind(Kind::EmptyList).is_none() {
            loop {
                let first = self.pop_kind(Kind::FirstElementMarker).is_some();
                types.push(self.pop_kind(Kind::Type)?);
                if first {
                    break;
                }
            }
            types.reverse();
        }
        children.extend(
            types
                .into_iter()
                .map(|ty| with(Kind::GenericSpecializationParam, vec![ty])),
        );
        Some(with(kind, children))
    }

    fn value_witness(&mut self) -> Option<Pointer> {
        let code = [self.next(), self.next()];
        let name = match &code {
            b"al" => "allocateBuffer",
            b"ca" => "assignWithCopy",
            b"ta" => "assignWithTake",
            b"de" => "deallocateBuffer",
            b"xx" => "destroy",
            b"XX" => "destroyBuffer",
            b"Xx" => "destroyArray",
            b"CP" => "initializeBufferWithCopyOfBuffer",
            b"Cp" => "initializeBufferWithCopy",
            b"cp" => "initializeWithCopy",
            b"Tk" => "initializeBufferWithTake",
            b"tk" => "initializeWithTake",
            b"pr" => "projectBuffer",
            b"TK" => "initializeBufferWithTakeOfBuffer",
            b"Cc" => "initializeArrayWithCopy",
            b"Tt" => "initializeArrayWithTakeFrontToBack",
            b"tT" => "initializeArrayWithTakeBackToFront",
            b"xs" => "storeExtraInhabitant",
            b"xg" => "getExtraInhabitantIndex",
            b"ug" => "getEnumTag",
            b"up" => "destructiveProjectEnumData",
            b"ui" => "destructiveInjectEnumTag",
            b"et" => "getEnumTagSinglePayload",
            b"st" => "storeEnumTagSinglePayload",
            _ => return None,
        };
        Some(make(
            Kind::ValueWitness,
            name.to_owned(),
            0,
            vec![self.pop_kind(Kind::Type)?],
        ))
    }
}

/// The type `nominal` names with the generic arguments `lists` give it and
/// its contexts, innermost first from `at`.
fn bind(nominal: &Pointer, lists: &[Pointer], at: usize) -> Option<Pointer> {
    let arguments = lists.get(at)?;
    let context = nominal.child(0)?;
    let mut nominal = nominal.clone();
    if at + 1 < lists.len() {
        let parent = if context.kind == Kind::Extension {
            let mut children = vec![
                context.child(0)?.clone(),
                bind(context.child(1)?, lists, at + 1)?,
            ];
            children.extend(context.child(2).cloned());
            with(Kind::Extension, children)
        } else {
            bind(context, lists, at + 1)?
        };
        let mut children = vec![parent];
        children.extend(nominal.children.iter().skip(1).cloned());
        nominal = with(nominal.kind, children);
    }
    if arguments.children.is_empty() {
        return Some(nominal);
    }
    let kind = match nominal.kind {
        Kind::Class => Kind::BoundGenericClass,
        Kind::Structure => Kind::BoundGenericStructure,
        Kind::Enum => Kind::BoundGenericEnum,
        Kind::Protocol => Kind::BoundGenericProtocol,
        Kind::TypeAlias => Kind::BoundGenericTypeAlias,
        _ => return None,
    };
    Some(with(kind, vec![of_type(nominal), arguments.clone()]))
}

fn parameter(depth: u64, index: u64) -> Pointer {
    let mut name = String::new();
    let mut rest = index;
    loop {
        name.push(char::from(b'A' + (rest % 26) as u8));
        rest /= 26;
        if rest == 0 {
            break;
        }
    }
    if depth != 0 {
        name.push_str(&depth.to_string());
    }
    text(Kind::DependentGenericParamType, name)
}

fn swift_type(kind: Kind, name: &str) -> Pointer {
    of_type(with(
        kind,
        vec![text(Kind::Module, "Swift"), text(Kind::Identifier, name)],
    ))
}

fn standard_type(code: u8) -> Option<Pointer> {
    use Kind::{Enum, Protocol, Structure};
    let (kind, name) = match code {
        b'A' => (Structure, "AutoreleasingUnsafeMutablePointer"),
        b'a' => (Structure, "Array"),
        b'b' => (Structure, "Bool"),
        b'D' => (Structure, "Dictionary"),
        b'd' => (Structure, "Double"),
        b'f' => (Structure, "Float"),
        b'h' => (Structure, "Set"),
        b'I' => (Structure, "DefaultIndices"),
        b'i' => (Structure, "Int"),
        b'J' => (Structure, "Character"),
        b'N' => (Structure, "ClosedRange"),
        b'n' => (Structure, "Range"),
        b'O' => (Structure, "ObjectIdentifier"),
        b'P' => (Structure, "UnsafePointer"),
        b'p' => (Structure, "UnsafeMutablePointer"),
        b'R' => (Structure, "UnsafeBufferPointer"),
        b'r' => (Structure, "UnsafeMutableBufferPointer"),
        b'S' => (Structure, "String"),
        b's' => (Structure, "Substring"),
        b'u' => (Structure, "UInt"),
        b'V' => (Structure, "UnsafeRawPointer"),
        b'v' => (Structure, "UnsafeMutableRawPointer"),
        b'W' => (Structure, "UnsafeRawBufferPointer"),
        b'w' => (Structure, "UnsafeMutableRawBufferPointer"),
        b'q' => (Enum, "Optional"),
        b'B' => (Protocol, "BinaryFloatingPoint"),
        b'E' => (Protocol, "Encodable"),
        b'e' => (Protocol, "Decodable"),
        b'F' => (Protocol, "FloatingPoint"),
        b'G' => (Protocol, "RandomNumberGenerator"),
        b'H' => (Protocol, "Hashable"),
        b'j' => (Protocol, "Numeric"),
        b'K' => (Protocol, "BidirectionalCollection"),
        b'k' => (Protocol, "RandomAccessCollection"),
        b'L' => (Protocol, "Comparable"),
        b'l' => (Protocol, "Collection"),
        b'M' => (Protocol, "MutableCollection"),
        b'm' => (Protocol, "RangeReplaceableCollection"),
        b'Q' => (Protocol, "Equatable"),
        b'T' => (Protocol, "Sequence"),
        b't' => (Protocol, "IteratorProtocol"),
        b'U' => (Protocol, "UnsignedInteger"),
        b'X' => (Protocol, "RangeExpression"),
        b'x' => (Protocol, "Strideable"),
        b'Y' => (Protocol, "RawRepresentable"),
        b'y' => (Protocol, "StringProtocol"),
        b'Z' => (Protocol, "SignedInteger"),
        b'z' => (Protocol, "BinaryInteger"),
        _ => return None,
    };
    Some(swift_type(kind, name))
}

fn word_start(byte: u8) -> bool {
    byte != 0 && byte != b'_' && !byte.is_ascii_digit()
}

fn word_end(byte: u8, previous: u8) -> bool {
    byte == b'_' || byte == 0 || (!previous.is_ascii_uppercase() && byte.is_ascii_uppercase())
}

/// What names an entity: its own name, a word for what it is, or nothing.
#[derive(Clone, Copy)]
enum Name<'a> {
    Own,
    Hidden,
    Text(&'a str),
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Style {
    NoType,
    WithColon,
    Function,
}

struct Printer {
    out: String,
    depth: usize,
    /// How many nodes were printed. Substitutions share nodes, so a short
    /// name can stand for a text that doubles with each of its steps.
    nodes: usize,
    valid: bool,
}

impl Printer {
    fn fail(&mut self) -> Option<Pointer> {
        self.valid = false;
        None
    }

    fn children(&mut self, node: &Pointer, separator: &str) {
        for (at, child) in node.children.iter().enumerate() {
            if at > 0 {
                self.out.push_str(separator);
            }
            self.print(child, false);
        }
    }

    /// Prints `node`; a context printed before what it holds may leave
    /// itself to be printed after, which this returns.
    fn print(&mut self, node: &Pointer, prefix: bool) -> Option<Pointer> {
        self.nodes += 1;
        if !self.valid
            || self.depth >= MAX_DEPTH
            || self.nodes.max(self.out.len()) > super::MAX_TEXT
        {
            return self.fail();
        }
        self.depth += 1;
        let postfix = self.print_node(node, prefix);
        self.depth -= 1;
        postfix
    }

    fn print_first(&mut self, node: &Pointer) {
        match node.child(0) {
            Some(child) => {
                self.print(child, false);
            }
            None => {
                self.valid = false;
            }
        }
    }

    fn prefixed(&mut self, prefix: &str, node: &Pointer) -> Option<Pointer> {
        self.out.push_str(prefix);
        self.print_first(node);
        None
    }

    #[expect(clippy::too_many_lines, reason = "one arm per kind of node")]
    fn print_node(&mut self, node: &Pointer, prefix: bool) -> Option<Pointer> {
        use Kind as K;
        match node.kind {
            K::Global => self.children(node, ""),
            K::Suffix => {
                self.out.push_str(" with unmangled suffix ");
                self.out.push_str(&format!("{:?}", node.text));
            }
            K::Module | K::Identifier | K::BuiltinTypeName | K::DependentGenericParamType => {
                self.out.push_str(&node.text);
            }
            K::PrefixOperator => self.out.push_str(&format!("{} prefix", node.text)),
            K::PostfixOperator => self.out.push_str(&format!("{} postfix", node.text)),
            K::InfixOperator => self.out.push_str(&format!("{} infix", node.text)),
            K::Number => self.out.push_str(&node.index.to_string()),
            K::PrivateDeclName => match node.children.as_slice() {
                [discriminator, name] => {
                    self.out.push('(');
                    self.print(name, false);
                    self.out.push_str(" in ");
                    self.out.push_str(&discriminator.text);
                    self.out.push(')');
                }
                [discriminator] => {
                    self.out.push_str("(in ");
                    self.out.push_str(&discriminator.text);
                    self.out.push(')');
                }
                _ => return self.fail(),
            },
            K::LocalDeclName => {
                let (Some(index), Some(name)) = (node.child(0), node.child(1)) else {
                    return self.fail();
                };
                self.print(name, false);
                self.out
                    .push_str(&format!(" #{}", index.index.saturating_add(1)));
            }
            K::Type => self.print_first(node),
            K::Class | K::Structure | K::Enum | K::Protocol | K::TypeAlias => {
                return self.entity(node, prefix, Style::NoType, Name::Own, "", None);
            }
            K::Function => return self.entity(node, prefix, Style::Function, Name::Own, "", None),
            K::Variable => return self.entity(node, prefix, Style::WithColon, Name::Own, "", None),
            K::Subscript => {
                return self.entity(
                    node,
                    prefix,
                    Style::Function,
                    Name::Text("subscript"),
                    "",
                    None,
                );
            }
            K::Static => return self.prefixed("static ", node),
            K::Constructor => {
                return self.entity(
                    node,
                    prefix,
                    Style::Function,
                    if node.children.len() > 2 {
                        Name::Own
                    } else {
                        Name::Hidden
                    },
                    "init",
                    None,
                );
            }
            K::Allocator => {
                let class = node
                    .child(0)
                    .is_some_and(|context| context.kind == K::Class);
                let name = if class { "__allocating_init" } else { "init" };
                return self.entity(node, prefix, Style::Function, Name::Hidden, name, None);
            }
            K::Destructor => {
                return self.entity(node, prefix, Style::NoType, Name::Hidden, "deinit", None);
            }
            K::Deallocator => {
                let class = node
                    .child(0)
                    .is_some_and(|context| context.kind == K::Class);
                let name = if class {
                    "__deallocating_deinit"
                } else {
                    "deinit"
                };
                return self.entity(node, prefix, Style::NoType, Name::Hidden, name, None);
            }
            K::IVarInitializer => {
                return self.entity(
                    node,
                    prefix,
                    Style::NoType,
                    Name::Hidden,
                    "__ivar_initializer",
                    None,
                );
            }
            K::IVarDestroyer => {
                return self.entity(
                    node,
                    prefix,
                    Style::NoType,
                    Name::Hidden,
                    "__ivar_destroyer",
                    None,
                );
            }
            K::Initializer => {
                return self.entity(
                    node,
                    prefix,
                    Style::NoType,
                    Name::Hidden,
                    "variable initialization expression",
                    None,
                );
            }
            K::DefaultArgumentInitializer => {
                let index = node.child(1).map(|index| index.index);
                return self.entity(
                    node,
                    prefix,
                    Style::NoType,
                    Name::Hidden,
                    "default argument ",
                    index,
                );
            }
            K::ExplicitClosure | K::ImplicitClosure => {
                let index = node.child(1).map(|index| index.index.saturating_add(1));
                let name = if node.kind == K::ExplicitClosure {
                    "closure #"
                } else {
                    "implicit closure #"
                };
                return self.entity(node, prefix, Style::Function, Name::Hidden, name, index);
            }
            K::Getter => return self.storage(node, prefix, "getter"),
            K::Setter => return self.storage(node, prefix, "setter"),
            K::ModifyAccessor => return self.storage(node, prefix, "modify"),
            K::ReadAccessor => return self.storage(node, prefix, "read"),
            K::GlobalGetter => return self.storage(node, prefix, "getter"),
            K::WillSet => return self.storage(node, prefix, "willset"),
            K::DidSet => return self.storage(node, prefix, "didset"),
            K::UnsafeAddressor => return self.storage(node, prefix, "unsafeAddressor"),
            K::UnsafeMutableAddressor => {
                return self.storage(node, prefix, "unsafeMutableAddressor");
            }
            K::Extension => {
                let (Some(module), Some(ty)) = (node.child(0), node.child(1)) else {
                    return self.fail();
                };
                self.out.push_str("(extension in ");
                self.print(module, true);
                self.out.push_str("):");
                self.print(ty, false);
                if let Some(signature) = node.child(2) {
                    self.print(signature, false);
                }
            }
            K::BoundGenericClass
            | K::BoundGenericStructure
            | K::BoundGenericEnum
            | K::BoundGenericProtocol
            | K::BoundGenericTypeAlias => {
                let (Some(ty), Some(arguments)) = (node.child(0), node.child(1)) else {
                    return self.fail();
                };
                match (sugar(node), arguments.children.as_slice()) {
                    (Some(Sugar::Optional), [wrapped]) => {
                        self.with_parentheses(wrapped);
                        self.out.push('?');
                    }
                    (Some(Sugar::Array), [element]) => {
                        self.out.push('[');
                        self.print(element, false);
                        self.out.push(']');
                    }
                    (Some(Sugar::Dictionary), [key, value]) => {
                        self.out.push('[');
                        self.print(key, false);
                        self.out.push_str(" : ");
                        self.print(value, false);
                        self.out.push(']');
                    }
                    _ => {
                        self.print(ty, false);
                        self.out.push('<');
                        self.children(arguments, ", ");
                        self.out.push('>');
                    }
                }
            }
            K::TypeList => self.children(node, ""),
            K::Tuple => {
                self.out.push('(');
                self.children(node, ", ");
                self.out.push(')');
            }
            K::TupleElement => {
                if let Some(name) = node.child_of(K::TupleElementName) {
                    self.out.push_str(&name.text);
                    self.out.push_str(": ");
                }
                let Some(ty) = node.child_of(K::Type) else {
                    return self.fail();
                };
                self.print(ty, false);
                if node.child_of(K::VariadicMarker).is_some() {
                    self.out.push_str("...");
                }
            }
            K::FunctionType | K::NoEscapeFunctionType => self.function_type(None, node),
            K::ReturnType => {
                self.out.push_str(" -> ");
                self.children(node, "");
            }
            K::LabelList => {}
            K::InOut => return self.prefixed("inout ", node),
            K::Shared => return self.prefixed("__shared ", node),
            K::Owned => return self.prefixed("__owned ", node),
            K::Metatype => {
                let Some(ty) = node.child(0).and_then(|ty| ty.child(0)).cloned() else {
                    return self.fail();
                };
                self.with_parentheses(&ty);
                self.out.push_str(if existential(&ty) {
                    ".Protocol"
                } else {
                    ".Type"
                });
            }
            K::ExistentialMetatype => {
                let Some(ty) = node.child(0).and_then(|ty| ty.child(0)).cloned() else {
                    return self.fail();
                };
                self.with_parentheses(&ty);
                self.out.push_str(".Type");
            }
            K::ProtocolList => {
                let Some(list) = node.child(0) else {
                    return self.fail();
                };
                if list.children.is_empty() {
                    self.out.push_str("Any");
                } else {
                    self.children(list, " & ");
                }
            }
            K::ProtocolListWithAnyObject => {
                let Some(list) = node.child(0).and_then(|protocols| protocols.child(0)) else {
                    return self.fail();
                };
                if !list.children.is_empty() {
                    self.children(list, " & ");
                    self.out.push_str(" & ");
                }
                self.out.push_str("Swift.AnyObject");
            }
            K::DependentGenericSignature => self.signature(node),
            K::DependentGenericType => {
                let (Some(signature), Some(ty)) = (node.child(0), node.child(1)) else {
                    return self.fail();
                };
                self.print(signature, false);
                if needs_space(ty) {
                    self.out.push(' ');
                }
                self.print(ty, false);
            }
            K::DependentGenericConformanceRequirement | K::DependentGenericSameTypeRequirement => {
                let (Some(subject), Some(constraint)) = (node.child(0), node.child(1)) else {
                    return self.fail();
                };
                self.print(subject, false);
                self.out
                    .push_str(if node.kind == K::DependentGenericSameTypeRequirement {
                        " == "
                    } else {
                        ": "
                    });
                self.print(constraint, false);
            }
            K::DependentMemberType => {
                let (Some(base), Some(reference)) = (node.child(0), node.child(1)) else {
                    return self.fail();
                };
                self.print(base, false);
                self.out.push('.');
                self.print(reference, false);
            }
            K::DependentAssociatedTypeRef => {
                if let Some(protocol) = node.child(1) {
                    self.print(protocol, false);
                    self.out.push('.');
                }
                self.print_first(node);
            }
            K::ProtocolConformance => {
                let (Some(ty), Some(protocol)) = (node.child(0), node.child(1)) else {
                    return self.fail();
                };
                self.print(ty, false);
                self.out.push_str(" : ");
                self.print(protocol, false);
                if let Some(module) = node.child(2) {
                    self.out.push_str(" in ");
                    self.print(module, false);
                }
            }
            K::Directness => self.out.push_str(if node.index == 0 {
                "direct "
            } else {
                "indirect "
            }),
            K::FieldOffset => {
                let (Some(directness), Some(entity)) = (node.child(0), node.child(1)) else {
                    return self.fail();
                };
                self.print(directness, false);
                self.out.push_str("field offset for ");
                self.print(entity, false);
            }
            K::ProtocolWitness => {
                let (Some(conformance), Some(entity)) = (node.child(0), node.child(1)) else {
                    return self.fail();
                };
                self.out.push_str("protocol witness for ");
                self.print(entity, false);
                self.out.push_str(" in conformance ");
                self.print(conformance, false);
            }
            K::LazyProtocolWitnessTableAccessor | K::LazyProtocolWitnessTableCacheVariable => {
                let (Some(ty), Some(conformance)) = (node.child(0), node.child(1)) else {
                    return self.fail();
                };
                self.out
                    .push_str(if node.kind == K::LazyProtocolWitnessTableAccessor {
                        "lazy protocol witness table accessor for type "
                    } else {
                        "lazy protocol witness table cache variable for type "
                    });
                self.print(ty, false);
                self.out.push_str(" and conformance ");
                self.print(conformance, false);
            }
            K::TypeMetadata => return self.prefixed("type metadata for ", node),
            K::FullTypeMetadata => return self.prefixed("full type metadata for ", node),
            K::TypeMetadataAccessFunction => {
                return self.prefixed("type metadata accessor for ", node);
            }
            K::TypeMetadataLazyCache => {
                return self.prefixed("lazy cache variable for type metadata for ", node);
            }
            K::TypeMetadataCompletionFunction => {
                return self.prefixed("type metadata completion function for ", node);
            }
            K::TypeMetadataInstantiationFunction => {
                return self.prefixed("type metadata instantiation function for ", node);
            }
            K::TypeMetadataInstantiationCache => {
                return self.prefixed("type metadata instantiation cache for ", node);
            }
            K::TypeMetadataSingletonInitializationCache => {
                return self.prefixed("type metadata singleton initialization cache for ", node);
            }
            K::GenericTypeMetadataPattern => {
                return self.prefixed("generic type metadata pattern for ", node);
            }
            K::Metaclass => return self.prefixed("metaclass for ", node),
            K::NominalTypeDescriptor => return self.prefixed("nominal type descriptor for ", node),
            K::ClassMetadataBaseOffset => {
                return self.prefixed("class metadata base offset for ", node);
            }
            K::MethodLookupFunction => return self.prefixed("method lookup function for ", node),
            K::PropertyDescriptor => return self.prefixed("property descriptor for ", node),
            K::ProtocolDescriptor => return self.prefixed("protocol descriptor for ", node),
            K::ProtocolConformanceDescriptor => {
                return self.prefixed("protocol conformance descriptor for ", node);
            }
            K::ReflectionMetadataFieldDescriptor => {
                return self.prefixed("reflection metadata field descriptor ", node);
            }
            K::ReflectionMetadataBuiltinDescriptor => {
                return self.prefixed("reflection metadata builtin descriptor ", node);
            }
            K::ReflectionMetadataAssocTypeDescriptor => {
                return self.prefixed("reflection metadata associated type descriptor ", node);
            }
            K::ValueWitnessTable => return self.prefixed("value witness table for ", node),
            K::ProtocolWitnessTable => return self.prefixed("protocol witness table for ", node),
            K::ProtocolWitnessTableAccessor => {
                return self.prefixed("protocol witness table accessor for ", node);
            }
            K::MethodDescriptor => return self.prefixed("method descriptor for ", node),
            K::DispatchThunk => return self.prefixed("dispatch thunk of ", node),
            K::MergedFunction => self.out.push_str("merged "),
            K::GenericSpecialization => self.specialization(node, "generic specialization"),
            K::GenericSpecializationNotReAbstracted => {
                self.specialization(node, "generic not re-abstracted specialization");
            }
            K::GenericSpecializationParam => self.children(node, ""),
            K::IsSerialized => self.out.push_str("serialized"),
            K::ValueWitness => {
                self.out.push_str(&node.text);
                return self.prefixed(" value witness for ", node);
            }
            K::Outlined => {
                self.out.push_str(&node.text);
                self.print_first(node);
                // A copy and a consume name the generic signature they are
                // made in; the other outlined operations do not.
                if node.index == 1
                    && let Some(signature) = node.child(1)
                {
                    self.print(signature, false);
                }
            }
            K::ProtocolRequirementsBaseDescriptor => {
                return self.prefixed("protocol requirements base descriptor for ", node);
            }
            K::AssociatedTypeDescriptor => {
                return self.prefixed("associated type descriptor for ", node);
            }
            K::ModuleDescriptor => return self.prefixed("module descriptor ", node),
            K::TypeMetadataDemanglingCache => {
                return self.prefixed("demangling cache variable for type metadata for ", node);
            }
            K::TypeMetadataMangledNameRef => {
                return self.prefixed("mangled name ref for type metadata for ", node);
            }
            K::MetadataInstantiationCache => {
                return self.prefixed("metadata instantiation cache for ", node);
            }
            K::ProtocolWitnessTablePattern => {
                return self.prefixed("protocol witness table pattern for ", node);
            }
            K::BaseWitnessTableAccessor => {
                let (Some(conformance), Some(protocol)) = (node.child(0), node.child(1)) else {
                    return self.fail();
                };
                self.out.push_str("base witness table accessor for ");
                self.print(protocol, false);
                self.out.push_str(" in ");
                self.print(conformance, false);
            }
            K::BaseConformanceDescriptor => {
                let (Some(protocol), Some(requirement)) = (node.child(0), node.child(1)) else {
                    return self.fail();
                };
                self.out.push_str("base conformance descriptor for ");
                self.print(protocol, false);
                self.out.push_str(": ");
                self.print(requirement, false);
            }
            K::ObjCAttribute => self.out.push_str("@objc "),
            K::NonObjCAttribute => self.out.push_str("@nonobjc "),
            K::DynamicAttribute => self.out.push_str("dynamic "),
            K::DirectMethodReferenceAttribute => self.out.push_str("super "),
            K::AsyncFunctionPointer => self.out.push_str("async function pointer to "),
            K::PartialApplyForwarder | K::PartialApplyObjCForwarder => {
                self.out.push_str(if node.kind == K::PartialApplyForwarder {
                    "partial apply forwarder"
                } else {
                    "partial apply ObjC forwarder"
                });
                if !node.children.is_empty() {
                    self.out.push_str(" for ");
                    self.children(node, "");
                }
            }
            K::SpecializationPassId
            | K::TupleElementName
            | K::VariadicMarker
            | K::FirstElementMarker
            | K::EmptyList
            | K::ArgumentTuple
            | K::ThrowsAnnotation
            | K::TypedThrowsAnnotation
            | K::AsyncAnnotation
            | K::ConcurrentFunctionType
            | K::DependentGenericParamCount => return self.fail(),
        }
        None
    }

    fn specialization(&mut self, node: &Pointer, description: &str) {
        self.out.push_str(description);
        self.out.push_str(" <");
        let mut separator = "";
        for child in &node.children {
            match child.kind {
                Kind::SpecializationPassId => {}
                Kind::IsSerialized => {
                    self.out.push_str(separator);
                    separator = ", ";
                    self.print(child, false);
                }
                _ if !child.children.is_empty() => {
                    self.out.push_str(separator);
                    separator = ", ";
                    self.print(child, false);
                }
                _ => {}
            }
        }
        self.out.push_str("> of ");
    }

    fn storage(&mut self, node: &Pointer, prefix: bool, accessor: &str) -> Option<Pointer> {
        let Some(storage) = node.child(0) else {
            return self.fail();
        };
        match storage.kind {
            Kind::Variable => {
                self.entity(storage, prefix, Style::WithColon, Name::Own, accessor, None)
            }
            Kind::Subscript => self.entity(
                storage,
                prefix,
                Style::WithColon,
                Name::Text("subscript"),
                accessor,
                None,
            ),
            _ => self.fail(),
        }
    }

    fn entity(
        &mut self,
        entity: &Pointer,
        prefix: bool,
        style: Style,
        name: Name<'_>,
        extra: &str,
        extra_index: Option<u64>,
    ) -> Option<Pointer> {
        let local = matches!(name, Name::Own)
            && entity
                .child(1)
                .is_some_and(|name| name.kind == Kind::LocalDeclName);
        let multiword = extra.contains(' ') || local;
        if prefix && (style != Style::NoType || multiword) {
            return Some(entity.clone());
        }
        let Some(context) = entity.child(0) else {
            return self.fail();
        };
        let mut postfix = None;
        if multiword {
            postfix = Some(context.clone());
        } else {
            let at = self.out.len();
            postfix = self.print(context, true).or(postfix);
            if self.out.len() != at {
                self.out.push('.');
            }
        }
        let mut extra = extra;
        let mut extra_index = extra_index;
        if !matches!(name, Name::Hidden) {
            if !extra.is_empty() && multiword {
                self.out.push_str(extra);
                if let Some(index) = extra_index {
                    self.out.push_str(&index.to_string());
                }
                self.out.push_str(" of ");
                extra = "";
                extra_index = None;
            }
            let at = self.out.len();
            if let Name::Text(text) = name {
                self.out.push_str(text);
            } else {
                let Some(name) = entity.child(1) else {
                    return self.fail();
                };
                if name.kind != Kind::PrivateDeclName {
                    self.print(name, false);
                }
                if let Some(private) = entity.child_of(Kind::PrivateDeclName) {
                    self.print(private, false);
                }
            }
            if self.out.len() != at && !extra.is_empty() {
                self.out.push('.');
            }
        }
        if !extra.is_empty() {
            self.out.push_str(extra);
            if let Some(index) = extra_index {
                self.out.push_str(&index.to_string());
            }
        }
        if style != Style::NoType {
            let Some(ty) = entity
                .child_of(Kind::Type)
                .and_then(|ty| ty.child(0))
                .cloned()
            else {
                return self.fail();
            };
            let mut style = style;
            if style == Style::Function {
                let mut inner = ty.clone();
                while inner.kind == Kind::DependentGenericType {
                    let Some(next) = inner.child(1).and_then(|ty| ty.child(0)).cloned() else {
                        return self.fail();
                    };
                    inner = next;
                }
                if !matches!(inner.kind, Kind::FunctionType | Kind::NoEscapeFunctionType) {
                    style = Style::WithColon;
                }
            }
            if style == Style::WithColon {
                self.out.push_str(" : ");
            } else if multiword || needs_space(&ty) {
                self.out.push(' ');
            }
            self.entity_type(entity, &ty);
        }
        if !prefix && let Some(context) = postfix.take() {
            self.out.push_str(
                if matches!(
                    entity.kind,
                    Kind::DefaultArgumentInitializer | Kind::Initializer
                ) {
                    " of "
                } else {
                    " in "
                },
            );
            self.print(&context, false);
        }
        postfix
    }

    fn entity_type(&mut self, entity: &Pointer, ty: &Pointer) {
        let Some(labels) = entity.child_of(Kind::LabelList) else {
            self.print(ty, false);
            return;
        };
        let mut ty = ty.clone();
        if ty.kind == Kind::DependentGenericType {
            let (Some(signature), Some(dependent)) = (ty.child(0), ty.child(1)) else {
                self.valid = false;
                return;
            };
            self.print(signature, false);
            if needs_space(dependent) {
                self.out.push(' ');
            }
            let Some(inner) = dependent.child(0).cloned() else {
                self.valid = false;
                return;
            };
            ty = inner;
        }
        self.function_type(Some(labels), &ty);
    }

    fn function_type(&mut self, labels: Option<&Pointer>, node: &Pointer) {
        let count = node.children.len();
        if count < 2 {
            self.valid = false;
            return;
        }
        let arguments = count - 2;
        let mut start = 0;
        let mut throws = None;
        let mut sendable = false;
        let mut asynchronous = false;
        if matches!(
            node.children[start].kind,
            Kind::ThrowsAnnotation | Kind::TypedThrowsAnnotation
        ) {
            throws = Some(node.children[start].clone());
            start += 1;
        }
        if node.children[start].kind == Kind::ConcurrentFunctionType {
            sendable = true;
            start += 1;
        }
        if node.children[start].kind == Kind::AsyncAnnotation {
            asynchronous = true;
            start += 1;
        }
        if start != arguments {
            self.valid = false;
            return;
        }
        if sendable {
            self.out.push_str("@Sendable ");
        }
        self.parameters(labels, &node.children[arguments]);
        if asynchronous {
            self.out.push_str(" async");
        }
        if let Some(throws) = throws {
            self.out.push_str(" throws");
            if let Some(error) = throws.child(0) {
                self.out.push('(');
                self.print(error, false);
                self.out.push(')');
            }
        }
        self.print(&node.children[arguments + 1], false);
    }

    fn parameters(&mut self, labels: Option<&Pointer>, arguments: &Pointer) {
        let Some(parameters) = arguments.child(0).and_then(|ty| ty.child(0)).cloned() else {
            self.valid = false;
            return;
        };
        if parameters.kind != Kind::Tuple {
            self.out.push('(');
            self.print(&parameters, false);
            self.out.push(')');
            return;
        }
        let labels = labels.filter(|labels| !labels.children.is_empty());
        self.out.push('(');
        for (at, parameter) in parameters.children.iter().enumerate() {
            if at > 0 {
                self.out.push_str(", ");
            }
            if let Some(labels) = labels {
                let Some(label) = labels.child(at) else {
                    self.valid = false;
                    return;
                };
                if label.kind == Kind::Identifier {
                    self.out.push_str(&label.text);
                } else {
                    self.out.push('_');
                }
                self.out.push_str(": ");
            }
            self.print(parameter, false);
        }
        self.out.push(')');
    }

    fn signature(&mut self, node: &Pointer) {
        let counts = node
            .children
            .iter()
            .take_while(|child| child.kind == Kind::DependentGenericParamCount)
            .count();
        self.out.push('<');
        for (depth, count) in node.children[..counts].iter().enumerate() {
            if depth > 0 {
                self.out.push_str("><");
            }
            for index in 0..count.index.min(128) {
                if index > 0 {
                    self.out.push_str(", ");
                }
                self.out.push_str(&parameter(depth as u64, index).text);
            }
        }
        if counts < node.children.len() {
            self.out.push_str(" where ");
            for (at, requirement) in node.children[counts..].iter().enumerate() {
                if at > 0 {
                    self.out.push_str(", ");
                }
                self.print(requirement, false);
            }
        }
        self.out.push('>');
    }

    fn with_parentheses(&mut self, ty: &Pointer) {
        if simple(ty) {
            self.print(ty, false);
        } else {
            self.out.push('(');
            self.print(ty, false);
            self.out.push(')');
        }
    }
}

enum Sugar {
    Optional,
    Array,
    Dictionary,
}

/// The shorthand the standard library's optional, array or dictionary type
/// `bound` is written in.
fn sugar(bound: &Pointer) -> Option<Sugar> {
    let nominal = bound.child(0)?.child(0)?;
    let arguments = bound.child(1)?.children.len();
    if nominal.child(0)?.text != "Swift" || nominal.child(0)?.kind != Kind::Module {
        return None;
    }
    match (bound.kind, nominal.child(1)?.text.as_str(), arguments) {
        (Kind::BoundGenericEnum, "Optional", 1) => Some(Sugar::Optional),
        (Kind::BoundGenericStructure, "Array", 1) => Some(Sugar::Array),
        (Kind::BoundGenericStructure, "Dictionary", 2) => Some(Sugar::Dictionary),
        _ => None,
    }
}

fn needs_space(ty: &Pointer) -> bool {
    match ty.kind {
        Kind::Type => ty.child(0).is_none_or(needs_space),
        Kind::FunctionType | Kind::NoEscapeFunctionType | Kind::DependentGenericType => false,
        _ => true,
    }
}

fn simple(ty: &Pointer) -> bool {
    use Kind as K;
    match ty.kind {
        K::Type => ty.child(0).is_some_and(simple),
        K::BoundGenericClass
        | K::BoundGenericEnum
        | K::BoundGenericStructure
        | K::BoundGenericProtocol
        | K::BoundGenericTypeAlias
        | K::BuiltinTypeName
        | K::Class
        | K::DependentGenericType
        | K::DependentMemberType
        | K::DependentGenericParamType
        | K::Enum
        | K::ExistentialMetatype
        | K::Metatype
        | K::Module
        | K::Tuple
        | K::Protocol
        | K::ReturnType
        | K::Structure
        | K::TupleElementName
        | K::TypeAlias
        | K::TypeList
        | K::LabelList => true,
        K::ProtocolList => ty.child(0).is_some_and(|list| list.children.len() <= 1),
        K::ProtocolListWithAnyObject => ty
            .child(0)
            .and_then(|protocols| protocols.child(0))
            .is_some_and(|list| list.children.is_empty()),
        _ => false,
    }
}

fn existential(ty: &Pointer) -> bool {
    matches!(
        ty.kind,
        Kind::ExistentialMetatype | Kind::ProtocolList | Kind::ProtocolListWithAnyObject
    )
}

#[cfg(test)]
mod tests;
