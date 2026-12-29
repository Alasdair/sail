[@@@warning "-a"]
open Ast
open BinInt
open BinNat
open Datatypes
open List0
open ListDef
open OptionUtil
open PeanoNat
open SmtBits
open SmtConv
open SmtCtyp
open SmtExtend
open SmtGen
open SmtIndex
open SmtInt
open SmtRegistry
open SmtResize
open SmtShift
open SmtSpec

val subtyp_b : ctyp -> styp -> bool

val constants : ctyp list -> value list option

val constant_type : prim -> ctyp list -> ctyp option

val default_type : Big_int_Z.big_int option -> styp -> ctyp option

val too_wide : Big_int_Z.big_int option -> ctyp -> bool

type sprim = { sp_prim : prim; sp_gen : generator;
               sp_type : (ctyp list -> ctyp option) }

val choose_type :
  Big_int_Z.big_int option -> sprim -> ctyp list -> (ctyp * bool) option

val int1_type :
  (Big_int_Z.big_int -> Big_int_Z.big_int) -> ctyp list -> ctyp option

val int2_type :
  (Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int) -> ctyp list
  -> ctyp option

val no_rule : ctyp list -> ctyp option

val bit_type : ctyp list -> ctyp option

val same_width : ctyp list -> ctyp option

val bits_len : Big_int_Z.big_int -> ctyp option

val len2 : ctyp list -> ctyp option

val len1 : ctyp list -> ctyp option

val append_type : ctyp list -> ctyp option

val range_type : ctyp list -> ctyp option

val range_inc_type : ctyp list -> ctyp option

val len3 : ctyp list -> ctyp option

val len1of3 : ctyp list -> ctyp option

val same_third : ctyp list -> ctyp option

val length_type : ctyp list -> ctyp option

val unsigned_type : ctyp list -> ctyp option

val signed_type : ctyp list -> ctyp option

val sprims : (string * sprim) list

val find_sprim : string -> sprim option
