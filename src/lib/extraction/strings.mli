[@@@warning "-a"]
open Base
open Countable

val bool_cons_pos : bool -> Big_int_Z.big_int -> Big_int_Z.big_int

val ascii_cons_pos : char -> Big_int_Z.big_int -> Big_int_Z.big_int

val string_to_pos : string -> Big_int_Z.big_int

val pos_to_string : Big_int_Z.big_int -> string

module Ascii :
 sig
  val eq_dec : (char, char) coq_RelDecision
 end

module String :
 sig
  val eq_dec : (string, string) coq_RelDecision

  val countable : string coq_Countable
 end
