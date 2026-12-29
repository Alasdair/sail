[@@@warning "-a"]
open BinInt
open BinNat
open Bool
open Datatypes
open ListDef
open PeanoNat
open SmtExp
open SmtGen
open Base
open Decidable
open Definitions

val is_ones : Big_int_Z.big_int -> bv -> bool

val covers :
  Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int -> bool

val step : exp -> exp

val closed : exp -> bool

val small_shifts : exp -> bool

val fold : exp -> exp

val unop_eq_dec : (unop, unop) coq_RelDecision

val binop_eq_dec : (binop, binop) coq_RelDecision

val cmpop_eq_dec : (cmpop, cmpop) coq_RelDecision

val exp_eqb : exp -> exp -> bool

val occurs : exp -> exp -> bool

val and_into : exp -> exp -> exp

val mk_not : exp -> exp

val mk_and : exp -> exp -> exp

val mk_or : exp -> exp -> exp

val steps : Big_int_Z.big_int -> exp -> exp

val opt : exp -> exp

val optimize : generator -> generator
