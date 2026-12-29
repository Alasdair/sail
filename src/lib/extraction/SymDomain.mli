[@@@warning "-a"]
open Assignment
open Ast
open BinInt
open Datatypes
open IdUtil
open Lattice
open List0
open ListDef
open Nat0
open OptionUtil
open PatternMatch
open PeanoNat
open PrimBits
open Qcanon
open SmtCtyp
open SmtExp
open SmtGen
open SmtOpt
open Specif
open SymOracle
open SymPrims
open SymTerm
open TypeAnnot
open ValueType
open Base
open Decidable
open Definitions
open List_basics
open List_misc
open List_monad

module SymDomain :
 functor (O:ORACLE) ->
 functor (Q:sig
  type t

  val mk : Raw.t -> t

  val lift : (Raw.t -> 'a1) -> t -> 'a1
 end) ->
 functor (C:sig
  type t

  val mk : Cond.t -> t

  val lift : (Cond.t -> 'a1) -> t -> 'a1
 end) ->
 sig
  type t = Q.t

  val simp_sterm : sterm -> sterm

  val simp_gterm : gterm -> gterm

  val possible : gterm -> bool

  val prune : Raw.raw -> Raw.raw

  val split_tops : Raw.raw -> exp option * Raw.raw

  val merge_tops : Raw.raw -> Raw.raw

  val simp_raw : Raw.raw -> Raw.raw

  type op1 = { o1 : (Raw.raw -> Raw.raw) }

  val o1 : op1 -> Raw.raw -> Raw.raw

  val raw1 : op1 -> Raw.t -> Raw.t

  val lift1 : op1 -> t -> t

  type op2 = { o2 : (Raw.raw -> Raw.raw -> Raw.raw) }

  val o2 : op2 -> Raw.raw -> Raw.raw -> Raw.raw

  val raw2 : op2 -> Raw.t -> Raw.t -> Raw.t

  val lift2 : op2 -> t -> t -> t

  val op_join : op2

  val op_meet : op2

  val join : t -> t -> t

  val meet : t -> t -> t

  val of_raw : Raw.raw -> t

  val top : t

  val bot : t

  val big_or : exp list -> exp

  val big_and : exp list -> exp

  val gterm_has : gterm -> gterm -> exp

  val gterm_incl : Raw.raw -> gterm -> exp

  val incl : Raw.raw -> Raw.raw -> exp

  val rleb : Raw.t -> Raw.t -> bool

  val leb : t -> t -> bool

  type outcome =
  | Unknown
  | Nothing
  | Is of dval

  val outcome_rect : 'a1 -> 'a1 -> (dval -> 'a1) -> outcome -> 'a1

  val outcome_rec : 'a1 -> 'a1 -> (dval -> 'a1) -> outcome -> 'a1

  val guard : exp -> gterm -> gterm

  val unknown : gterm

  type fn1 = { f_sym : (sterm -> gterm); f_sem : (dval -> outcome) }

  val f_sym : fn1 -> sterm -> gterm

  val f_sem : fn1 -> dval -> outcome

  val sem1 : fn1 -> result -> outcome

  val gterm1 : fn1 -> gterm -> gterm

  val op_fn1 : fn1 -> op1

  val apply1 : fn1 -> t -> t

  type fn2 = { h_sym : (sterm -> sterm -> gterm);
               h_sem : (dval -> dval -> outcome) }

  val h_sym : fn2 -> sterm -> sterm -> gterm

  val h_sem : fn2 -> dval -> dval -> outcome

  val sem2 : fn2 -> result -> result -> outcome

  val gterm2 : fn2 -> gterm -> gterm -> gterm

  val op_fn2 : fn2 -> op2

  val apply2 : fn2 -> t -> t -> t

  val fn_cons : fn2

  val node : tag -> t list -> t

  val tuple : t list -> t

  type tmpl = (Big_int_Z.big_int list, bool) sum tree

  val lookup_path : Big_int_Z.big_int list -> 'a1 tree -> 'a1 tree option

  val inst : (bool -> 'a1) -> 'a1 tree -> tmpl -> 'a1 tree option

  val sym_lit : bool -> ctyp * exp

  val sem_lit : bool -> ctyp * sval

  val shape : (ctyp * 'a1) tree -> ctyp tree

  val fn_shape : (ctyp tree -> tmpl option) -> fn1

  val fn_if : (ctyp tree -> bool) -> fn1 -> fn1 -> fn1

  val args : 'a1 tree -> 'a1 list option

  type prog = { p_run : (ctyp list -> ((exp * ctyp) * exp) option) }

  val p_run : prog -> ctyp list -> ((exp * ctyp) * exp) option

  val prog_sem : prog -> (ctyp * sval) list -> outcome

  val arg_terms : (ctyp * exp) list -> (sort * exp) list

  val fn_prog_sym : prog -> sterm -> gterm

  val fn_prog : prog -> fn1

  val insert_field :
    id_aux -> 'a1 -> (id_aux * 'a1) list -> (id_aux * 'a1) list

  val sort_fields : (id_aux * 'a1) list -> (id_aux * 'a1) list

  val abst_sterm : value -> sterm

  val abst : AstValue.t -> t

  val no_overflow : exp list -> exp

  val vars_from : Big_int_Z.big_int -> ctyp list -> exp list

  val vars : ctyp list -> exp list

  val run :
    Big_int_Z.big_int option -> sprim -> ctyp list -> ((ctyp * exp) * exp
    list) option

  val prog_result : Big_int_Z.big_int option -> sprim -> prog

  val prog_overflow : Big_int_Z.big_int option -> sprim -> prog

  val prim_result : Big_int_Z.big_int option -> sprim -> t list -> t

  val prim_overflow : Big_int_Z.big_int option -> sprim -> t list -> t

  val fn_named : string -> fn1

  val call : string -> t list -> t

  val vbool : bool -> t

  val vint : Big_int_Z.big_int -> t

  val prog_not : prog

  val vnot : t -> t

  type cond = C.t

  val mk_cond : exp -> cond

  val always : cond

  val connect_raw : (exp -> exp -> exp) -> Cond.t -> Cond.t -> cond

  val connect : (exp -> exp -> exp) -> cond -> cond -> cond

  val both : cond -> cond -> cond

  val either : cond -> cond -> cond

  val gterm_may_be : bool -> gterm -> exp

  val raw_may_be : bool -> Raw.t -> cond

  val may_be : bool -> t -> cond

  val test : t -> cond * cond

  val op_guard : Cond.t -> op1

  val restrict : cond -> t -> t

  val join_on : cond -> t -> cond -> t -> t

  type env = SmtExp.env

  val is_unit : t -> bool

  val is_true : t -> bool

  val is_false : t -> bool

  val conj : t -> t -> t

  val of_lit : lit -> t

  val mk_unit : unit -> t

  val mk_list : t list -> t

  val mk_tuple : t list -> t

  val mk_vector : t list -> t

  val mk_ref : id_aux -> t

  val mk_member : id_aux -> t

  val mk_ctor : id_aux -> t list -> t

  val mk_bitvector : t list -> t

  val kids : Big_int_Z.big_int list -> Big_int_Z.big_int -> tmpl list

  val at_path : Big_int_Z.big_int list -> tmpl

  val const_bool : bool -> tmpl

  val matches : tag -> Big_int_Z.big_int -> ctyp tree -> bool

  val child : Big_int_Z.big_int -> t -> t

  val is_node : tag -> Big_int_Z.big_int -> t -> t

  val cons : t -> t -> t

  val is_cons : t -> t

  val tail : t -> t

  val field_index : id_aux -> id_aux list -> Big_int_Z.big_int option

  val lookup_field : t -> id_aux -> t

  val set_field : t -> id_aux -> t -> t

  val mk_record : (id_aux * t) list -> t

  val update_record : t -> (id_aux * t) list -> t option

  val is_inc : order -> bool

  val named : order -> string -> string

  val position :
    order -> Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int
    option

  val generic_vector : ctyp tree -> bool

  val get_elem : order -> t -> t -> t

  val set_elem : order -> t -> t -> t -> t

  val vector_length : t -> t

  val read_place : order -> t place -> t -> t

  val update_place : order -> t place -> t -> t -> t

  val bits_at : t -> Big_int_Z.big_int -> Big_int_Z.big_int -> t

  val total_split : Types.vector_concat_split list -> Big_int_Z.big_int option

  val destructure_assignment : t destructure -> t -> (t place * t) list

  val ref_of : gterm -> id_aux option

  val only_ref : Raw.t -> id_aux -> bool

  val raw_ref : Raw.t -> id_aux option

  val concrete_ref : t -> id_aux option

  val place_root : t place -> id option

  val complete : t binding -> t

  module Matching :
   functor (Tannot:S) ->
   sig
    type bindings = t binding IdMap.t

    val no_bindings : bindings

    val match_parts :
      (Tannot.t pat -> t -> t * bindings) -> (Big_int_Z.big_int -> t) ->
      Tannot.t pat list -> t * bindings

    val match_node :
      (Tannot.t pat -> t -> t * bindings) -> tag -> t -> Tannot.t pat list ->
      t * bindings

    val match_lit : lit -> t -> t

    val split_of : Tannot.t pat -> Types.vector_concat_split

    val offsets :
      Big_int_Z.big_int list -> (Big_int_Z.big_int * Big_int_Z.big_int) list

    val split_lengths : Tannot.t pat list -> Big_int_Z.big_int list option

    val vector_elem : t -> Big_int_Z.big_int -> Big_int_Z.big_int -> t

    val match_value : Tannot.t pat -> t -> t * bindings

    val match_cond : Tannot.t pat -> t -> t

    val pattern_match : Tannot.t pat -> cond -> t -> t match_result
   end
 end
