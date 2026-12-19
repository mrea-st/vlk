public struct Point {
    public var x: Int
    public var y: Int
}

public enum Shape {
    case circle(radius: Double)
    case square(side: Double)
}

public final class Counter {
    public var count: Int = 0
    public var label: String = ""
    public init() {}
    public func bump(by step: Int) -> Int {
        count += step
        return count
    }
}

public func area(_ shape: Shape) -> Double {
    switch shape {
    case .circle(let radius): return 3.0 * radius * radius
    case .square(let side): return side * side
    }
}

struct Tally {
    var hits: Int8
    var misses: Int
}

final class Ledger {
    var entries: [Tally] = []
}

public func record(_ hits: Int8, _ misses: Int) -> Int {
    let ledger = Ledger()
    ledger.entries.append(Tally(hits: hits, misses: misses))
    return ledger.entries.count
}
