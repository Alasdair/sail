// The same tests as for partial evaluation, where every path should have a
// single result.

default Order dec
$include <prelude.sail>

// Tests for partially evaluating assertions. No execution continues after an
// assertion that is false.

register R : int
val unk : unit -> bool
function unk() = {
    let b : bool = undefined;
    b
}

// certainly fails in one branch: that branch does not reach the end
val one_side : unit -> int
function one_side() = {
    if unk() then {
        R = 3;
        assert(false)
    } else {
        R = 4
    };
    R
}

val ok : unit -> int
function ok() = {
    assert(true, "fine");
    1
}
val unknown : unit -> int
function unknown() = {
    R = 1;
    assert(unk());
    R
}

// an assertion can't be caught
val uncaught : unit -> int
function uncaught() = {
    try {
        if unk() then {
            assert(false)
        };
        1
    } catch {
        _ => 2,
    }
}

// This does not have a result
val always : unit -> int
function always() = {
    assert(false, "bad");
    1
}
val in_call : unit -> int
function in_call() = {
    let x = if unk() then {
            always()
        } else {
            7
        };
    x
}

// The message is only evaluated by an execution which fails
register M : int
union exception = { E : int }
val message : unit -> string
function message() = {
    M = 1;
    "message"
}
val message_effect : unit -> int
function message_effect() = {
    M = 0;
    assert(true, message());
    assert(unk(), message());
    M
}

// so it can throw an exception, and not reach the assertion failure
val throwing : unit -> string
function throwing() = {
    M = M + 1;
    throw(E(M))
}
val message_throw : unit -> (int, int)
function message_throw() = {
    M = 5;
    try {
        assert(unk(), throwing());
        (0, 5)
    } catch {
        E(n) => (n, 5)
    }
}
val message_return : unit -> int
function message_return() = {
    assert(false, return(3));
    4
}

// The condition is always evaluated
val set : unit -> bool
function set() = {
    M = 8;
    true
}
val condition_effect : unit -> int
function condition_effect() = {
    assert(set(), message());
    M
}
