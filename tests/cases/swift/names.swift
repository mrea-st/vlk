public protocol Container {
    associatedtype Item
    var count: Int { get }
    subscript(index: Int) -> Item { get }
    mutating func append(_ item: Item)
}

public struct Stack<Element>: Container {
    var items: [Element] = []
    public init() {}
    public var count: Int { items.count }
    public subscript(index: Int) -> Element { items[index] }
    public mutating func append(_ item: Element) { items.append(item) }
    public func map<T>(_ transform: (Element) throws -> T) rethrows -> Stack<T> {
        var result = Stack<T>()
        for item in items { result.append(try transform(item)) }
        return result
    }
    public static func empty() -> Stack { Stack() }
}

extension Stack where Element: Equatable {
    public func contains(_ value: Element) -> Bool { items.contains(value) }
}

extension Int {
    public func doubled() -> Int { self * 2 }
}

public enum Token: Equatable {
    case number(Double)
    case word(String)
    case end
}

public struct Vector: Equatable, Hashable {
    public var x: Double
    public var y: Double
    public init(x: Double, y: Double) { self.x = x; self.y = y }
    public static func + (lhs: Vector, rhs: Vector) -> Vector { Vector(x: lhs.x + rhs.x, y: lhs.y + rhs.y) }
    public static prefix func - (value: Vector) -> Vector { Vector(x: -value.x, y: -value.y) }
}

public class Base {
    public var name: String = "" { willSet { print(newValue) } didSet { print(oldValue) } }
    public init(name: String) { self.name = name }
    public func describe() -> String { name }
    public class func make() -> Base { Base(name: "base") }
    deinit {}
}

public final class Derived: Base {
    public let extra: [String: Int]
    public init(extra: [String: Int]) { self.extra = extra; super.init(name: "derived") }
    public override func describe() -> String { "\(name) \(extra.count)" }
}

public enum Failure: Error { case bad }

public func parse(_ text: String, strict: Bool = false) throws -> [Token] {
    if strict && text.isEmpty { throw Failure.bad }
    return text.split(separator: " ").map { Token.word(String($0)) }
}

public func swapValues(_ a: inout Int, _ b: inout Int) { let t = a; a = b; b = t }

public func total(_ values: Int...) -> Int { values.reduce(0, +) }

public func firstOrNil(_ values: [Int]) -> Int? { values.first }

public func apply(_ f: @escaping (Int) -> Int, to value: Int) -> () -> Int { { f(value) } }

public func describe(_ value: Any) -> String { "\(value)" }

public func identity(_ object: AnyObject) -> AnyObject { object }

public func typeName(_ type: Any.Type) -> String { "\(type)" }

public func largest<T: Comparable>(_ values: [T]) -> T? { values.max() }

public func pairs<K: Hashable, V>(_ map: [K: V]) -> [(K, V)] { map.map { ($0.key, $0.value) } }

public func fetch(id: Int) async throws -> String { "\(id)" }

public func outer(_ value: Int) -> Int {
    func inner(_ x: Int) -> Int { x + value }
    return inner(value)
}

private func hidden(_ value: Int) -> Int { value &* 3 }

public func callHidden(_ value: Int) -> Int { hidden(value) }

public var globalCounter = 0

public func tuple(_ pair: (a: Int, b: String)) -> (Int, String) { (pair.a, pair.b) }

public func sum<C: Collection>(_ c: C) -> Int where C.Element == Int { c.reduce(0, +) }

public func setOf(_ values: [String]) -> Set<String> { Set(values) }

public func pointer(_ p: UnsafeMutablePointer<UInt8>, count: Int) -> UInt8 { p[count] }
