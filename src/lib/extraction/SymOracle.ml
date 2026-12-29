[@@@warning "-a"]
open Ast
open Datatypes
open IdUtil
open ListDef
open OptionUtil
open Qcanon
open SmtCtyp
open SmtExp
open Specif
open Base
open List_basics
open Numbers
open Strings

type tag =
| T_unit
| T_vector
| T_list
| T_tuple
| T_ctor of id_aux
| T_record of id_aux list
| T_ref of id_aux
| T_member of id_aux
| T_string of string
| T_real of coq_Qc

(** val tag_rect :
    'a1 -> 'a1 -> 'a1 -> 'a1 -> (id_aux -> 'a1) -> (id_aux list -> 'a1) ->
    (id_aux -> 'a1) -> (id_aux -> 'a1) -> (string -> 'a1) -> (coq_Qc -> 'a1)
    -> tag -> 'a1 **)

let tag_rect t_unit t_vector t_list t_tuple t_ctor t_record t_ref t_member t_string t_real = function
| T_unit -> t_unit
| T_vector -> t_vector
| T_list -> t_list
| T_tuple -> t_tuple
| T_ctor c -> t_ctor c
| T_record fields -> t_record fields
| T_ref r -> t_ref r
| T_member m -> t_member m
| T_string s -> t_string s
| T_real q -> t_real q

(** val tag_rec :
    'a1 -> 'a1 -> 'a1 -> 'a1 -> (id_aux -> 'a1) -> (id_aux list -> 'a1) ->
    (id_aux -> 'a1) -> (id_aux -> 'a1) -> (string -> 'a1) -> (coq_Qc -> 'a1)
    -> tag -> 'a1 **)

let tag_rec t_unit t_vector t_list t_tuple t_ctor t_record t_ref t_member t_string t_real = function
| T_unit -> t_unit
| T_vector -> t_vector
| T_list -> t_list
| T_tuple -> t_tuple
| T_ctor c -> t_ctor c
| T_record fields -> t_record fields
| T_ref r -> t_ref r
| T_member m -> t_member m
| T_string s -> t_string s
| T_real q -> t_real q

(** val tag_eq_dec : (tag, tag) coq_RelDecision **)

let tag_eq_dec x y =
  match x with
  | T_unit -> (match y with
               | T_unit -> true
               | _ -> false)
  | T_vector -> (match y with
                 | T_vector -> true
                 | _ -> false)
  | T_list -> (match y with
               | T_list -> true
               | _ -> false)
  | T_tuple -> (match y with
                | T_tuple -> true
                | _ -> false)
  | T_ctor c ->
    (match y with
     | T_ctor c0 -> decide_rel Aux.eq_eqdec c c0
     | _ -> false)
  | T_record fields ->
    (match y with
     | T_record fields0 ->
       decide_rel (Coq_list.list_eq_dec Aux.eq_eqdec) fields fields0
     | _ -> false)
  | T_ref r ->
    (match y with
     | T_ref r0 -> decide_rel Aux.eq_eqdec r r0
     | _ -> false)
  | T_member m ->
    (match y with
     | T_member m0 -> decide_rel Aux.eq_eqdec m m0
     | _ -> false)
  | T_string s ->
    (match y with
     | T_string s0 -> decide_rel String.eq_dec s s0
     | _ -> false)
  | T_real q ->
    (match y with
     | T_real q0 -> decide_rel coq_Qc_eq_dec q q0
     | _ -> false)

type 'l tree =
| Leaf of 'l
| Node of tag * 'l tree list

type sterm = (ctyp * exp) tree

type gterm = exp * sterm option

type dval = (ctyp * sval) tree

(** val eval_sterm : env -> sterm -> dval option **)

let rec eval_sterm _UU03c1_ = function
| Leaf l ->
  let (ct, e) = l in option_map (fun s -> Leaf (ct, s)) (eval _UU03c1_ e)
| Node (g, cs) ->
  option_map (fun x0 -> Node (g, x0))
    (option_all (map (eval_sterm _UU03c1_) cs))

type result = dval option

module Raw =
 struct
  type raw = gterm list

  type t = raw coq_sig
 end

module Cond =
 struct
  type t = exp coq_sig
 end

module type SETOID =
 sig
  type t
 end

module type QUOTIENT =
 functor (S:SETOID) ->
 sig
  type t

  val mk : S.t -> t

  val lift : (S.t -> 'a1) -> t -> 'a1
 end

module type ORACLE =
 sig
  val valid : exp -> bool
 end
