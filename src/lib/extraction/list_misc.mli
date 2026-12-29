[@@@warning "-a"]
open Datatypes
open Base
open Option

module Coq_list :
 sig
  val list_find :
    ('a1 -> coq_Decision) -> 'a1 list -> (Big_int_Z.big_int * 'a1) option
 end
