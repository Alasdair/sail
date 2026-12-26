default Order dec
$include <prelude.sail>

// Tests for symbolic execution. Uninitialized registers and undefined values
// are symbolic. The expected output has the condition for each path, and the
// result in terms of the symbolic variables.

register X : bits(8)
register Y : bits(8)
enum color = { Red, Green, Blue }
struct pt = { a : bits(8), b : bool }

// The register can wrap around to zero
val add : unit -> bits(8)
function add() = {
    X = X + 0x01;
    if X == 0x00 then { 0xFF } else { X }
}

// Both conditions are the same, so the result is never 1 or 10
val correlated : unit -> int
function correlated() = {
    let c = X[0] == bitone;
    var r : int = 0;
    if c then {
        r = 1
    };
    if X[0] == bitone then {
        r = r + 10
    };
    r
}

// The assertion can never fail, and nor can the result be 1
val maxi : unit -> int
function maxi() = {
    let a = unsigned(X);
    let b = unsigned(Y);
    let m = if a > b then { a } else { b };
    assert(m >= a & m >= b, "max");
    if m < a then { 1 } else { 0 }
}

// The assertion can fail
val bad_assert : unit -> unit
function bad_assert() = {
    assert(unsigned(X) + unsigned(Y) < 300, "sum")
}

// Patterns that split a bitvector
val decode : bits(8) -> int
function decode(op) = match op {
    0b00 @ rest : bits(6) => 100 + unsigned(rest),
    0b01 @ 0b000 @ r : bits(3) => unsigned(r),
    _ => -1,
}
val do_decode : unit -> int
function do_decode() = decode(X)
val enums : unit -> int
function enums() = {
    let c : color = undefined;
    match c {
        Green => 2,
        Blue => 3,
        Red => 4,
    }
}
val structs : unit -> bits(8)
function structs() = {
    var p : pt = undefined;
    p.a = p.a & X;
    if p.b then {
        p.a
    } else {
        0x00
    }
}

// The written bit is never lost
val symidx : unit -> bits(8)
function symidx() = {
    let i : range(0, 7) = undefined;
    X = 0x00;
    X[i] = bitone;
    if X == 0x00 then { 0xEE } else { X }
}
