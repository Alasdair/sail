default Order inc

$include <prelude.sail>

// Tests for assigning to parts of vectors that are indexed in increasing
// order, so index 0 is the most significant bit of a bitvector, and the first
// element of a vector.

struct S = { f : bits(8) }
register R : bits(8)
register RS : S = struct { f = 0x00 }
register RV : vector(4, int)
register RB : vector(2, bits(8))

val bit_write : unit -> bits(8)
function bit_write() = { R = 0x00; R[0] = bitone; R }
val range_write : unit -> bits(8)
function range_write() = { R = 0x00; R[1 .. 3] = 0b101; R }
val field_write : unit -> bits(8)
function field_write() = { RS.f = 0x00; RS.f[0 .. 3] = 0xA; RS.f }
val vec_write : unit -> (int, int, int, int)
function vec_write() = { RV = [10, 11, 12, 13]; RV[1] = 5; (RV[0], RV[1], RV[2], RV[3]) }
val nested_write : unit -> bits(8)
function nested_write() = { RB = [0x00, 0x00]; RB[1][0 .. 1] = 0b11; RB[1] }
val nested_other : unit -> bits(8)
function nested_other() = { RB = [0x00, 0xFF]; RB[1][0 .. 1] = 0b00; RB[0] }
val nested_bit : unit -> bits(8)
function nested_bit() = { RB = [0x00, 0x00]; RB[0][7] = bitone; RB[0] }
val local_write : unit -> bits(8)
function local_write() = { var x : bits(8) = 0x00; x[2] = bitone; x }
val ref_write : unit -> bits(8)
function ref_write() = { R = 0xFF; (*(ref R))[0] = bitzero; R }
val concat_write : unit -> bits(8)
function concat_write() = { var a : bits(4) = 0x0; var b : bits(4) = 0x0; (a @ b) = 0x12; b @ a }
val pat_concat : unit -> bits(4)
function pat_concat() = match 0x12 { a : bits(4) @ _ : bits(4) => a }

// Any of the bits could have been written
val unknown_index : unit -> bits(8)
function unknown_index() = { let i : range(0, 7) = undefined; R = 0x00; R[i] = bitone; R }
