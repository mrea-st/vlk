use std::fmt;

/// What a proof takes of the callers, the callees or the machine and does not show, recorded
/// where the check relies on it.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Assumption {
    /// No caller found in the binary reads more of the result than the rewritten side
    /// returns.
    UnreadResult,
    /// The same of a function without a caller in the binary that shows what it reads.
    UnseenCallers,
    /// The caller aligns the stack as the convention has it.
    AlignedStack,
    /// A function that rounds its stack pointer works the same from any alignment on entry.
    AnyAlignment,
    /// On a 32-bit architecture the stack lies clear of both ends of the address space.
    StackPlace,
    /// The frame shares no byte with the loaded sections of the binary.
    StackOutsideSections,
    /// The area of a function's stack arguments is its own: no address it takes from
    /// elsewhere reaches it.
    OwnArguments,
    /// The caller extends a narrow argument as the convention has it.
    ExtendedArgument,
    /// A parameter has no more bits than its type, whatever its register holds above them.
    TypedParameter,
    /// The declaration takes every argument the function reads.
    DeclaredArguments,
    /// A scratch register that carries no argument has no meaningful value on entry.
    MeaninglessScratch,
    /// A callee returns a 32-bit value, as its summary has it.
    NarrowCallee,
    /// A callee extends a narrow result as the convention has it.
    ExtendedResult,
    /// A callee takes no result address, as its summary or declaration has it.
    NoResultAddress,
    /// A pointer a call goes through has the type the pass finds declared for it, which
    /// tells what the call passes.
    DeclaredPointer,
    /// A callee takes a single-precision float in the low half of a register, as its
    /// declaration or summary has it.
    SingleArgument,
    /// A call takes no argument in scratch it passes by.
    PassedByScratch,
    /// A call passes no vector argument in registers that hold vector data.
    VectorScratch,
    /// A callee writes its caller's frame only up to its stack arguments.
    KeptFrame,
    /// No address computed from the frame or handed out reaches a callee-save slot.
    UnaddressedSaves,
    /// No address computed from the frame or handed out reaches the stack arguments of a
    /// call.
    UnaddressedArguments,
    /// A return goes back to the function's own caller, so that the stack pointer is there
    /// where it was on entry, also where the function took it from memory.
    OwnReturn,
    /// The value that shows a smashed stack stays the same as the function runs.
    StackGuard,
    /// A caller reads what a function leaves in Go's frame pointer only to save it, for walks
    /// up the stack.
    UnreadFramePointer,
    /// A callee of unknown arguments takes no saved register as a stack argument.
    UnpassedSaves,
    /// The same of the frame pointer Go saves.
    UnpassedFramePointer,
    /// The same of the return address.
    UnpassedReturnAddress,
    /// No variable argument lies in the list it is read through.
    ApartArguments,
    /// A load has no effect: it neither faults nor reaches a device.
    PlainLoads,
    /// Nothing outside the function sees memory between the stores it makes.
    UnseenStores,
    /// A division by zero faults, and what follows it never runs.
    FaultingDivision,
    /// The binary's constant data is never written.
    ConstantData,
    /// Each place that reads an undefined value may find another one.
    UndefinedApart,
    /// A callee reads no more of an argument than a call that names it does.
    NarrowArgument,
    /// The code an exception return goes back to finds its registers as the original leaves
    /// them.
    ResumedRegisters,
}

impl Assumption {
    pub const ALL: [Self; 35] = [
        Self::UnreadResult,
        Self::UnseenCallers,
        Self::AlignedStack,
        Self::AnyAlignment,
        Self::StackPlace,
        Self::StackOutsideSections,
        Self::OwnArguments,
        Self::ExtendedArgument,
        Self::TypedParameter,
        Self::DeclaredArguments,
        Self::MeaninglessScratch,
        Self::NarrowCallee,
        Self::ExtendedResult,
        Self::NoResultAddress,
        Self::DeclaredPointer,
        Self::SingleArgument,
        Self::PassedByScratch,
        Self::VectorScratch,
        Self::KeptFrame,
        Self::UnaddressedSaves,
        Self::UnaddressedArguments,
        Self::OwnReturn,
        Self::StackGuard,
        Self::UnreadFramePointer,
        Self::UnpassedSaves,
        Self::UnpassedFramePointer,
        Self::UnpassedReturnAddress,
        Self::ApartArguments,
        Self::PlainLoads,
        Self::UnseenStores,
        Self::FaultingDivision,
        Self::ConstantData,
        Self::UndefinedApart,
        Self::NarrowArgument,
        Self::ResumedRegisters,
    ];

    /// The assumption [`fmt::Display`] writes as `text`.
    #[must_use]
    pub fn named(text: &str) -> Option<Self> {
        Self::ALL
            .into_iter()
            .find(|assumption| assumption.text() == text)
    }

    fn text(self) -> &'static str {
        match self {
            Self::UnreadResult => "no caller in the binary reads more of the result",
            Self::UnseenCallers => "a caller not seen reads no more of the result",
            Self::AlignedStack => "the caller aligns the stack as the convention has it",
            Self::AnyAlignment => {
                "a function that rounds its stack pointer works the same from any alignment on entry"
            }
            Self::StackPlace => "the stack lies clear of both ends of a 32-bit address space",
            Self::StackOutsideSections => "the frame lies outside the binary's loaded sections",
            Self::OwnArguments => {
                "no address from outside reaches the function's own stack arguments"
            }
            Self::ExtendedArgument => "the caller extends a narrow argument",
            Self::TypedParameter => "a parameter has no more bits than its type",
            Self::DeclaredArguments => "the declaration takes every argument the function reads",
            Self::MeaninglessScratch => {
                "a scratch register that carries no argument has no meaningful value on entry"
            }
            Self::NarrowCallee => "a callee's summary: it returns a 32-bit value",
            Self::ExtendedResult => "a callee extends a narrow result",
            Self::NoResultAddress => "a callee's summary: it takes no result address",
            Self::DeclaredPointer => "a called pointer has the type the pass finds declared for it",
            Self::SingleArgument => "a callee's parameters: it takes a single-precision float",
            Self::PassedByScratch => "a call takes no argument in scratch it passes by",
            Self::VectorScratch => {
                "a call passes no vector argument in registers that hold vector data"
            }
            Self::KeptFrame => "a callee writes the caller's frame only up to its stack arguments",
            Self::UnaddressedSaves => {
                "no address computed from the frame or handed out reaches a callee-save slot"
            }
            Self::UnaddressedArguments => {
                "no address computed from the frame or handed out reaches a call's stack arguments"
            }
            Self::OwnReturn => "a return goes back to the function's own caller",
            Self::StackGuard => "the guard of the stack stays the same",
            Self::UnreadFramePointer => {
                "a caller reads what a function leaves in Go's frame pointer only to save it"
            }
            Self::UnpassedSaves => {
                "a callee of unknown arguments takes no saved register as a stack argument"
            }
            Self::UnpassedFramePointer => {
                "a callee of unknown arguments takes no saved Go frame pointer as a stack argument"
            }
            Self::UnpassedReturnAddress => {
                "a callee of unknown arguments takes no saved return address as a stack argument"
            }
            Self::ApartArguments => "no variable argument lies in the list it is read through",
            Self::PlainLoads => "a load removed has no effect",
            Self::UnseenStores => {
                "nothing outside the function sees memory between the stores it makes"
            }
            Self::FaultingDivision => "a division by zero faults",
            Self::ConstantData => "constant data is never written",
            Self::NarrowArgument => "a callee reads no more of an argument than the call names",
            Self::ResumedRegisters => {
                "the code an exception return goes back to finds its registers as the original leaves them"
            }
            Self::UndefinedApart => "each place that reads an undefined value may find another one",
        }
    }
}

impl fmt::Display for Assumption {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.text())
    }
}
