[@@@warning "-a"]
open Datatypes
open Base
open Option

module Coq_list =
 struct
  (** val list_find :
      ('a1 -> coq_Decision) -> 'a1 list -> (Big_int_Z.big_int * 'a1) option **)

  let rec list_find h = function
  | [] -> None
  | x :: l0 ->
    if decide (h x)
    then Some (Big_int_Z.zero_big_int, x)
    else fmap (Obj.magic (fun _ _ -> option_fmap))
           (prod_map (fun x0 -> Big_int_Z.succ_big_int x0) id)
           (list_find h l0)
 end
