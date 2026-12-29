[@@@warning "-a"]
open Ast
open BinInt
open BinNat
open Datatypes
open PrimBits
open PrimInt
open SmtCtyp
open SmtGen
open Base
open Definitions
open Option

val coq_when : bool -> value -> value option

val mk_prim :
  string -> styp list -> styp -> (value list -> value option) -> prim

val int1 :
  string -> (Big_int_Z.big_int -> bool) -> (Big_int_Z.big_int ->
  Big_int_Z.big_int) -> prim

val int2 :
  string -> (Big_int_Z.big_int -> Big_int_Z.big_int -> bool) ->
  (Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int) -> prim

val int_cmp :
  string -> (Big_int_Z.big_int -> Big_int_Z.big_int -> bool) -> prim

val always1 : Big_int_Z.big_int -> bool

val always2 : Big_int_Z.big_int -> Big_int_Z.big_int -> bool

val add_int_prim : prim

val sub_int_prim : prim

val sub_nat_prim : prim

val neg_int_prim : prim

val mult_int_prim : prim

val abs_int_prim : prim

val max_int_prim : prim

val min_int_prim : prim

val tdiv_int_prim : prim

val tmod_int_prim : prim

val ediv_int_prim : prim

val emod_int_prim : prim

val pow2_prim : prim

val shl_int_prim : prim

val shr_int_prim : prim

val eq_int_prim : prim

val lt_prim : prim

val lteq_prim : prim

val gt_prim : prim

val gteq_prim : prim

val bool2 : string -> (bool -> bool -> bool) -> prim

val eq_bool_prim : prim

val bits1 : string -> (bvn -> bool) -> (bvn -> bvn) -> prim

val bits2_same : string -> (bvn -> bvn -> bvn option) -> prim

val bits_int :
  string -> (bvn -> Big_int_Z.big_int -> bool) -> (bvn -> Big_int_Z.big_int
  -> bvn) -> prim

val bits_cmp : string -> (bvn -> bvn -> bool) -> prim

val always_bits : bvn -> bool

val always_bits_int : bvn -> Big_int_Z.big_int -> bool

val eq_bits_prim : prim

val neq_bits_prim : prim

val length_prim : prim

val not_bits_prim : prim

val and_bits_prim : prim

val or_bits_prim : prim

val xor_bits_prim : prim

val add_bits_prim : prim

val sub_bits_prim : prim

val add_bits_int_prim : prim

val sub_bits_int_prim : prim

val zero_extend_prim : prim

val sign_extend_prim : prim

val truncate_prim : prim

val truncateLSB_prim : prim

val shiftl_prim : prim

val shiftr_prim : prim

val arith_shiftr_prim : prim

val shift_bits_left_prim : prim

val shift_bits_right_prim : prim

val append_prim : prim

val zeros_prim : prim

val ones_prim : prim

val vector_access_prim : prim

val vector_access_inc_prim : prim

val vector_subrange_prim : prim

val vector_subrange_inc_prim : prim

val slice_prim : prim

val slice_inc_prim : prim

val vector_update_prim : prim

val vector_update_inc_prim : prim

val vector_update_subrange_prim : prim

val vector_update_subrange_inc_prim : prim

val unsigned_prim : prim

val signed_prim : prim

val count_leading_zeros_prim : prim

val count_trailing_zeros_prim : prim

val get_slice_int_prim : prim

val set_slice_int_prim : prim

val set_slice_prim : prim
