use vlk_base::target::{FloatAbi, Isa};
use vlk_ir::ir::{BinOp, Expr, Operation, Stmt};
use vlk_loader::loader::Image;
use vlk_program::program::Program;
use vlk_types::types::{CType, Precision};

/// The float ABI a call to the function at `address` uses: the ARM run-time
/// helpers take and return floats in core registers whatever the image's
/// own convention does.
pub(crate) fn float_abi_at(image: &Image, address: u64) -> FloatAbi {
    let helper = image.isa == Isa::Arm32
        && super::pairs32::callee_name(image, address)
            .is_some_and(|(name, _)| vlk_prototypes::prototypes::runtime(name).is_some());
    if helper {
        FloatAbi::Soft
    } else {
        image.float_abi
    }
}

/// The float ABI of the function at `address`, declared variadic or not:
/// on ARM a variadic function takes and returns floats in core registers
/// too.
pub(crate) fn declared_float_abi(image: &Image, address: u64, variadic: bool) -> FloatAbi {
    if image.isa == Isa::Arm32 && variadic {
        FloatAbi::Soft
    } else {
        float_abi_at(image, address)
    }
}

/// The precision of each float the function at `address` takes, and of
/// the float it returns, where its declaration or its code types them and
/// a call passes their bits: in integer registers, or for arguments in
/// ARM's float registers. A result in a float register is the call's float
/// result.
pub(crate) fn bits(
    program: &Program,
    address: u64,
) -> Option<(Vec<Option<Precision>>, Option<Precision>)> {
    let image = &program.image;
    let (params, ret) = declared(image, address).or_else(|| {
        super::pairs32::inference::declaration(program, address, 2)
            .map(|declaration| (declaration.params, declaration.ret.unwrap_or(CType::Void)))
    })?;
    let abi = float_abi_at(image, address);
    let params: Vec<_> = params
        .iter()
        .map(|ty| super::pairs32::argument_bits(image.isa, abi, ty))
        .collect();
    let ret = ret
        .precision()
        .filter(|_| super::pairs32::passed_as(&ret, abi) != ret);
    (ret.is_some() || params.iter().any(Option::is_some)).then_some((params, ret))
}

fn declared(image: &Image, address: u64) -> Option<(Vec<CType>, CType)> {
    if let Some(types) = vlk_loader::loader::dwarf::function_types(image, address) {
        if types.variadic || crate::analysis::abi::has_aggregate(&types) {
            return None;
        }
        let params = types
            .params
            .into_iter()
            .map(|(_, ty)| ty)
            .collect::<Option<_>>()?;
        return Some((params, types.ret?));
    }
    let (name, outside) = super::pairs32::callee_name(image, address)?;
    let prototype = if outside {
        vlk_prototypes::prototypes::for_image(name, image)
            .or_else(|| vlk_prototypes::prototypes::runtime(name))
    } else {
        vlk_prototypes::prototypes::runtime(name)
    }?;
    (!prototype.variadic).then(|| (prototype.params.clone(), prototype.ret.clone()))
}

/// Where a convention without register pairs passes floats as integer
/// bits, a call of a helper doing float arithmetic is the operation: once
/// the values propagated, a call through a table entry is known too.
pub(crate) fn lower_calls(ir: &mut vlk_ir::ir::FunctionIr, program: &Program) {
    let image = &program.image;
    if vlk_arch::arch::register_pairs(image.isa) || image.float_abi == FloatAbi::Double {
        return;
    }
    for stmt in ir.blocks.iter_mut().flat_map(|block| &mut block.stmts) {
        let target = super::called(image, stmt);
        if target.is_some_and(|target| bits(program, target).is_some()) {
            lower(image, target, stmt);
        }
    }
}

/// Replaces a call to a soft-float helper whose result IEEE 754 fixes by the
/// operation it performs.
pub(crate) fn lower(image: &Image, target: Option<u64>, stmt: &mut Stmt) {
    let Stmt::Call {
        at,
        args: Some(args),
        outputs,
        ..
    } = stmt
    else {
        return;
    };
    let Some((name, _)) = target.and_then(|target| super::pairs32::callee_name(image, target))
    else {
        return;
    };
    let Some(value) = value(name, args) else {
        return;
    };
    let Some(output) = outputs.iter().find(|output| output.register == 0) else {
        return;
    };
    *stmt = Stmt::Assign {
        dest: output.dest,
        value,
        at: *at,
    };
}

fn value(name: &str, args: &[Expr]) -> Option<Expr> {
    use Precision::{Double, Single};
    let apply = |op: Operation, args: &[&Expr]| {
        (args.len() == op.arity())
            .then(|| Expr::apply(op, args.iter().map(|arg| (*arg).clone()).collect()))
    };
    let (a, b) = (args.first(), args.get(1));
    let one = || Some([a?]);
    let two = || Some([a?, b?]);
    let swapped = || Some([b?, a?]);
    let less = |p| apply(Operation::FloatLess(p), &two()?);
    let less_equal = |p| apply(Operation::FloatLessEqual(p), &two()?);
    let greater = |p| apply(Operation::FloatLess(p), &swapped()?);
    let greater_equal = |p| apply(Operation::FloatLessEqual(p), &swapped()?);
    let equal = |p| apply(Operation::FloatEqual(p), &two()?);
    let to_float = |signed, bits, to| apply(Operation::IntToFloat { signed, bits, to }, &one()?);
    let value = match name {
        "__adddf3" | "__aeabi_dadd" => apply(Operation::FloatAdd(Double), &two()?),
        "__addsf3" | "__aeabi_fadd" => apply(Operation::FloatAdd(Single), &two()?),
        "__subdf3" | "__aeabi_dsub" => apply(Operation::FloatSub(Double), &two()?),
        "__subsf3" | "__aeabi_fsub" => apply(Operation::FloatSub(Single), &two()?),
        "__aeabi_drsub" => apply(Operation::FloatSub(Double), &swapped()?),
        "__aeabi_frsub" => apply(Operation::FloatSub(Single), &swapped()?),
        "__muldf3" | "__aeabi_dmul" => apply(Operation::FloatMul(Double), &two()?),
        "__mulsf3" | "__aeabi_fmul" => apply(Operation::FloatMul(Single), &two()?),
        "__divdf3" | "__aeabi_ddiv" => apply(Operation::FloatDiv(Double), &two()?),
        "__divsf3" | "__aeabi_fdiv" => apply(Operation::FloatDiv(Single), &two()?),
        "__negdf2" | "__aeabi_dneg" => apply(Operation::FloatNegate(Double), &one()?),
        "__negsf2" | "__aeabi_fneg" => apply(Operation::FloatNegate(Single), &one()?),
        "__extendsfdf2" | "__aeabi_f2d" => apply(
            Operation::FloatConvert {
                from: Single,
                to: Double,
            },
            &one()?,
        ),
        "__truncdfsf2" | "__aeabi_d2f" => apply(
            Operation::FloatConvert {
                from: Double,
                to: Single,
            },
            &one()?,
        ),
        "__floatsidf" | "__aeabi_i2d" => to_float(true, 32, Double),
        "__floatunsidf" | "__aeabi_ui2d" => to_float(false, 32, Double),
        "__floatdidf" | "__aeabi_l2d" => to_float(true, 64, Double),
        "__floatundidf" | "__aeabi_ul2d" => to_float(false, 64, Double),
        "__floatsisf" | "__aeabi_i2f" => to_float(true, 32, Single),
        "__floatunsisf" | "__aeabi_ui2f" => to_float(false, 32, Single),
        "__floatdisf" | "__aeabi_l2f" => to_float(true, 64, Single),
        "__floatundisf" | "__aeabi_ul2f" => to_float(false, 64, Single),
        // The ARM comparisons give one or zero.
        "__aeabi_dcmpeq" => equal(Double),
        "__aeabi_fcmpeq" => equal(Single),
        "__aeabi_dcmplt" => less(Double),
        "__aeabi_fcmplt" => less(Single),
        "__aeabi_dcmple" => less_equal(Double),
        "__aeabi_fcmple" => less_equal(Single),
        "__aeabi_dcmpgt" => greater(Double),
        "__aeabi_fcmpgt" => greater(Single),
        "__aeabi_dcmpge" => greater_equal(Double),
        "__aeabi_fcmpge" => greater_equal(Single),
        "__aeabi_dcmpun" | "__unorddf2" => apply(Operation::FloatUnordered(Double), &two()?),
        "__aeabi_fcmpun" | "__unordsf2" => apply(Operation::FloatUnordered(Single), &two()?),
        // The others promise only how their result compares with zero:
        // zero for equal, below zero for less, above zero for greater, and
        // for unordered arguments the side that makes the comparison false.
        "__eqdf2" | "__nedf2" => not(equal(Double)?),
        "__eqsf2" | "__nesf2" => not(equal(Single)?),
        "__ltdf2" => Some(negate(less(Double)?)),
        "__ltsf2" => Some(negate(less(Single)?)),
        "__ledf2" => not(less_equal(Double)?),
        "__lesf2" => not(less_equal(Single)?),
        "__gtdf2" => greater(Double),
        "__gtsf2" => greater(Single),
        "__gedf2" => Some(negate(not(greater_equal(Double)?)?)),
        "__gesf2" => Some(negate(not(greater_equal(Single)?)?)),
        _ => None,
    }?;
    Some(value)
}

fn not(truth: Expr) -> Option<Expr> {
    Some(Expr::bin(BinOp::Xor, truth, Expr::constant(1)))
}

fn negate(truth: Expr) -> Expr {
    Expr::bin(BinOp::Sub, Expr::constant(0), truth)
}
