[@@@warning "-a"]
open List0
open Base

module Coq_list :
 sig
  val list_insert : (Big_int_Z.big_int, 'a1, 'a1 list) coq_Insert

  val list_filter : ('a1 -> coq_Decision) -> 'a1 list -> 'a1 list

  val replicate : Big_int_Z.big_int -> 'a1 -> 'a1 list

  val foldl : ('a1 -> 'a2 -> 'a1) -> 'a1 -> 'a2 list -> 'a1

  val list_eq_dec :
    ('a1, 'a1) coq_RelDecision -> ('a1 list, 'a1 list) coq_RelDecision
 end
