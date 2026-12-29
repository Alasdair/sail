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

val tag_rect :
  'a1 -> 'a1 -> 'a1 -> 'a1 -> (id_aux -> 'a1) -> (id_aux list -> 'a1) ->
  (id_aux -> 'a1) -> (id_aux -> 'a1) -> (string -> 'a1) -> (coq_Qc -> 'a1) ->
  tag -> 'a1

val tag_rec :
  'a1 -> 'a1 -> 'a1 -> 'a1 -> (id_aux -> 'a1) -> (id_aux list -> 'a1) ->
  (id_aux -> 'a1) -> (id_aux -> 'a1) -> (string -> 'a1) -> (coq_Qc -> 'a1) ->
  tag -> 'a1

val tag_eq_dec : (tag, tag) coq_RelDecision

type 'l tree =
| Leaf of 'l
| Node of tag * 'l tree list

type sterm = (ctyp * exp) tree

type gterm = exp * sterm option

type dval = (ctyp * sval) tree

val eval_sterm : env -> sterm -> dval option

type result = dval option

module Raw :
 sig
  type raw = gterm list

  type t = raw coq_sig
 end

module Cond :
 sig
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
