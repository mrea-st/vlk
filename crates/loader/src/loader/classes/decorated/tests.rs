use super::type_name;

#[test]
fn decorated_types_read_as_they_are_declared() {
    for (name, expected) in [
        ("_K", "unsigned __int64"),
        ("PEAPEAD", "char**"),
        ("PEBD", "char const*"),
        ("P6AHH@Z", "int (*)(int)"),
        ("?AUHidden@?A0xAEC70B0F@@", "(anonymous namespace)::Hidden"),
        (
            "?AU?$function@$$A6AHHPEBD0@Z@std@@",
            "std::function<int (int, char const*, char const*)>",
        ),
        ("?AU?$Num@$0?4$00@n@@", "n::Num<-5, 1>"),
        ("?AU?$Num@$0DOI@$0A@@n@@", "n::Num<1000, 0>"),
        ("?AU?$tuple@$$V@std@@", "std::tuple<>"),
        (
            "?AU?$tuple@$$BY02HPEAY113HP6AXZZ$$CBHW4E@std@@PEAP6AHXZ@std@@",
            "std::tuple<int [3], int (*)[2][4], void (*)(...), int const, std::E, int (**)()>",
        ),
        (
            "?AU?$tuple@AEAHAEBUIn@n@@$$QEAU12@$$T_W_N_J@std@@",
            "std::tuple<int&, n::In const&, n::In&&, std::nullptr_t, wchar_t, bool, __int64>",
        ),
        (
            "?AU?$Two@PEQIn@n@@HP812@EAAXXZ@n@@",
            "n::Two<int n::In::*, void (n::In::*)()>",
        ),
        (
            "?AU?$Two@UHidden@?A0xAEC70B0F@@P6AXPEAUIn@n@@00@_E@n@@",
            "n::Two<(anonymous namespace)::Hidden, void (*)(n::In*, n::In*, n::In*)>",
        ),
        (
            "?AU?$Two@UIn@n@@U?$Two@UIn@n@@U12@@2@@n@@",
            "n::Two<n::In, n::Two<n::In, n::In>>",
        ),
        (
            "?AU?$vector@U?$vector@UIn@n@@U?$allocator@UIn@n@@@std@@@std@@U?$allocator@U?$vector@UIn@n@@U?$allocator@UIn@n@@@std@@@std@@@2@@std@@",
            "std::vector<std::vector<n::In, std::allocator<n::In>>, std::allocator<std::vector<n::In, std::allocator<n::In>>>>",
        ),
    ] {
        assert_eq!(type_name(name).as_deref(), Some(expected), "{name}");
    }
}

#[test]
fn damaged_and_overlong_names_are_refused() {
    for name in [
        "",
        "?AV",
        "?AV@@",
        "?AVOpen",
        "?AV0@",
        "?AVOne@@H",
        "?AVa b@@",
    ] {
        assert_eq!(type_name(name), None, "{name}");
    }
    assert_eq!(type_name(&"PEA".repeat(100_000)), None);
    let doubling: String = (0..9)
        .map(|earlier: usize| format!("P6AX{}@Z", earlier.to_string().repeat(9)))
        .collect();
    assert_eq!(type_name(&format!("P6AXPEAH{doubling}@Z")), None);
    let long = format!("?AV{}@{}@", "a".repeat(1000), "0".repeat(1000));
    assert_eq!(type_name(&long), None);
}
