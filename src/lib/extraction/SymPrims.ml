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

(** val subtyp_b : ctyp -> styp -> bool **)

let subtyp_b ct = function
| ST_int ->
  (match ct with
   | CT_fint _ -> true
   | CT_constant _ -> true
   | _ -> false)
| ST_bits ->
  (match ct with
   | CT_sbits _ -> true
   | CT_fbits _ -> true
   | _ -> false)
| ST_bool -> (match ct with
              | CT_bool -> true
              | _ -> false)

(** val constants : ctyp list -> value list option **)

let constants cts =
  option_all
    (map (fun ct ->
      match ct with
      | CT_constant c -> Some (V_int c)
      | _ -> None) cts)

(** val constant_type : prim -> ctyp list -> ctyp option **)

let constant_type p cts =
  match constants cts with
  | Some vs ->
    (match p.prim_sem vs with
     | Some v -> (match v with
                  | V_int z -> Some (CT_constant z)
                  | _ -> None)
     | None -> None)
  | None -> None

(** val default_type : Big_int_Z.big_int option -> styp -> ctyp option **)

let default_type max0 = function
| ST_int -> (match max0 with
             | Some w -> Some (CT_fint w)
             | None -> None)
| ST_bits -> (match max0 with
              | Some w -> Some (CT_sbits w)
              | None -> None)
| ST_bool -> Some CT_bool

(** val too_wide : Big_int_Z.big_int option -> ctyp -> bool **)

let too_wide max0 ct =
  match max0 with
  | Some w -> (match ct with
               | CT_fint n -> N.ltb w n
               | _ -> false)
  | None -> false

type sprim = { sp_prim : prim; sp_gen : generator;
               sp_type : (ctyp list -> ctyp option) }

(** val choose_type :
    Big_int_Z.big_int option -> sprim -> ctyp list -> (ctyp * bool) option **)

let choose_type max0 p cts =
  let default =
    option_map (fun rt -> (rt, true)) (default_type max0 p.sp_prim.prim_ret)
  in
  let choice =
    match constant_type p.sp_prim cts with
    | Some rt -> Some (rt, false)
    | None ->
      (match p.sp_type cts with
       | Some rt -> if too_wide max0 rt then default else Some (rt, false)
       | None -> default)
  in
  (match choice with
   | Some p0 ->
     let (rt, chk) = p0 in
     if (&&)
          ((&&) (Nat.eqb (length cts) (length p.sp_prim.prim_args))
            (forallb (fun pat -> let (ct, t) = pat in subtyp_b ct t)
              (combine cts p.sp_prim.prim_args)))
          (subtyp_b rt p.sp_prim.prim_ret)
     then Some (rt, chk)
     else None
   | None -> None)

(** val int1_type :
    (Big_int_Z.big_int -> Big_int_Z.big_int) -> ctyp list -> ctyp option **)

let int1_type f = function
| [] -> None
| ct :: l ->
  (match l with
   | [] ->
     (match int_width ct with
      | Some n -> Some (CT_fint (f n))
      | None -> None)
   | _ :: _ -> None)

(** val int2_type :
    (Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int) -> ctyp
    list -> ctyp option **)

let int2_type f = function
| [] -> None
| ct1 :: l ->
  (match l with
   | [] -> None
   | ct2 :: l0 ->
     (match l0 with
      | [] ->
        (match int_width ct1 with
         | Some n ->
           (match int_width ct2 with
            | Some m -> Some (CT_fint (f n m))
            | None -> None)
         | None -> None)
      | _ :: _ -> None))

(** val no_rule : ctyp list -> ctyp option **)

let no_rule _ =
  None

(** val bit_type : ctyp list -> ctyp option **)

let bit_type _ =
  Some (CT_fbits Big_int_Z.unit_big_int)

(** val same_width : ctyp list -> ctyp option **)

let same_width = function
| [] -> None
| ct :: _ ->
  (match ct with
   | CT_sbits _ -> Some ct
   | CT_fbits _ -> Some ct
   | _ -> None)

(** val bits_len : Big_int_Z.big_int -> ctyp option **)

let bits_len z =
  Some (CT_fbits (Z.to_N z))

(** val len2 : ctyp list -> ctyp option **)

let len2 = function
| [] -> None
| _ :: l ->
  (match l with
   | [] -> None
   | c0 :: l0 ->
     (match c0 with
      | CT_constant m -> (match l0 with
                          | [] -> bits_len m
                          | _ :: _ -> None)
      | _ -> None))

(** val len1 : ctyp list -> ctyp option **)

let len1 = function
| [] -> None
| c :: l ->
  (match c with
   | CT_constant m -> (match l with
                       | [] -> bits_len m
                       | _ :: _ -> None)
   | _ -> None)

(** val append_type : ctyp list -> ctyp option **)

let append_type = function
| [] -> None
| c :: l ->
  (match c with
   | CT_fbits n ->
     (match l with
      | [] -> None
      | c0 :: l0 ->
        (match c0 with
         | CT_fbits m ->
           (match l0 with
            | [] -> Some (CT_fbits (N.add n m))
            | _ :: _ -> None)
         | _ -> None))
   | _ -> None)

(** val range_type : ctyp list -> ctyp option **)

let range_type = function
| [] -> None
| _ :: l ->
  (match l with
   | [] -> None
   | c0 :: l0 ->
     (match c0 with
      | CT_constant n ->
        (match l0 with
         | [] -> None
         | c1 :: l1 ->
           (match c1 with
            | CT_constant m ->
              (match l1 with
               | [] -> bits_len (Z.add (Z.sub n m) Big_int_Z.unit_big_int)
               | _ :: _ -> None)
            | _ -> None))
      | _ -> None))

(** val range_inc_type : ctyp list -> ctyp option **)

let range_inc_type = function
| [] -> None
| _ :: l ->
  (match l with
   | [] -> None
   | c0 :: l0 ->
     (match c0 with
      | CT_constant n ->
        (match l0 with
         | [] -> None
         | c1 :: l1 ->
           (match c1 with
            | CT_constant m ->
              (match l1 with
               | [] -> bits_len (Z.add (Z.sub m n) Big_int_Z.unit_big_int)
               | _ :: _ -> None)
            | _ -> None))
      | _ -> None))

(** val len3 : ctyp list -> ctyp option **)

let len3 = function
| [] -> None
| _ :: l ->
  (match l with
   | [] -> None
   | _ :: l0 ->
     (match l0 with
      | [] -> None
      | c1 :: l1 ->
        (match c1 with
         | CT_constant m -> (match l1 with
                             | [] -> bits_len m
                             | _ :: _ -> None)
         | _ -> None)))

(** val len1of3 : ctyp list -> ctyp option **)

let len1of3 = function
| [] -> None
| c :: l ->
  (match c with
   | CT_constant m ->
     (match l with
      | [] -> None
      | _ :: l0 ->
        (match l0 with
         | [] -> None
         | _ :: l1 -> (match l1 with
                       | [] -> bits_len m
                       | _ :: _ -> None)))
   | _ -> None)

(** val same_third : ctyp list -> ctyp option **)

let same_third = function
| [] -> None
| _ :: l ->
  (match l with
   | [] -> None
   | _ :: l0 ->
     (match l0 with
      | [] -> None
      | c1 :: l1 ->
        (match c1 with
         | CT_fbits n ->
           (match l1 with
            | [] -> None
            | _ :: l2 ->
              (match l2 with
               | [] -> None
               | _ :: l3 ->
                 (match l3 with
                  | [] -> Some (CT_fbits n)
                  | _ :: _ -> None)))
         | _ -> None)))

(** val length_type : ctyp list -> ctyp option **)

let length_type = function
| [] -> None
| c :: l ->
  (match c with
   | CT_sbits n ->
     (match l with
      | [] -> Some (CT_fint (signed_width (Z.of_N n)))
      | _ :: _ -> None)
   | CT_fbits n ->
     (match l with
      | [] -> Some (CT_constant (Z.of_N n))
      | _ :: _ -> None)
   | _ -> None)

(** val unsigned_type : ctyp list -> ctyp option **)

let unsigned_type = function
| [] -> None
| c :: l ->
  (match c with
   | CT_fbits n ->
     (match l with
      | [] -> Some (CT_fint (N.add n Big_int_Z.unit_big_int))
      | _ :: _ -> None)
   | _ -> None)

(** val signed_type : ctyp list -> ctyp option **)

let signed_type = function
| [] -> None
| c :: l ->
  (match c with
   | CT_fbits n -> (match l with
                    | [] -> Some (CT_fint n)
                    | _ :: _ -> None)
   | _ -> None)

(** val sprims : (string * sprim) list **)

let sprims =
  ("add_int", { sp_prim = add_int_prim; sp_gen = gen_add_int; sp_type =
    (int2_type (fun n m -> N.add (N.max n m) Big_int_Z.unit_big_int)) }) :: (("sub_int",
    { sp_prim = sub_int_prim; sp_gen = gen_sub_int; sp_type =
    (int2_type (fun n m -> N.add (N.max n m) Big_int_Z.unit_big_int)) }) :: (("sub_nat",
    { sp_prim = sub_nat_prim; sp_gen = gen_sub_nat; sp_type =
    no_rule }) :: (("neg_int", { sp_prim = neg_int_prim; sp_gen =
    gen_neg_int; sp_type =
    (int1_type (fun n -> N.add n Big_int_Z.unit_big_int)) }) :: (("mult_int",
    { sp_prim = mult_int_prim; sp_gen = gen_mult_int; sp_type =
    (int2_type N.add) }) :: (("abs_int", { sp_prim = abs_int_prim; sp_gen =
    gen_abs_int; sp_type =
    (int1_type (fun n -> N.add n Big_int_Z.unit_big_int)) }) :: (("max_int",
    { sp_prim = max_int_prim; sp_gen = gen_max_int; sp_type =
    (int2_type N.max) }) :: (("min_int", { sp_prim = min_int_prim; sp_gen =
    gen_min_int; sp_type = (int2_type N.max) }) :: (("tdiv_int", { sp_prim =
    tdiv_int_prim; sp_gen = gen_tdiv_int; sp_type =
    no_rule }) :: (("tmod_int", { sp_prim = tmod_int_prim; sp_gen =
    gen_tmod_int; sp_type = no_rule }) :: (("ediv_int", { sp_prim =
    ediv_int_prim; sp_gen = gen_ediv_int; sp_type =
    no_rule }) :: (("emod_int", { sp_prim = emod_int_prim; sp_gen =
    gen_emod_int; sp_type = no_rule }) :: (("pow2", { sp_prim = pow2_prim;
    sp_gen = gen_pow2; sp_type = no_rule }) :: (("shl_int", { sp_prim =
    shl_int_prim; sp_gen = gen_shl_int; sp_type = no_rule }) :: (("shr_int",
    { sp_prim = shr_int_prim; sp_gen = gen_shr_int; sp_type =
    no_rule }) :: (("eq_int", { sp_prim = eq_int_prim; sp_gen = gen_eq_int;
    sp_type = no_rule }) :: (("lt", { sp_prim = lt_prim; sp_gen = gen_lt;
    sp_type = no_rule }) :: (("lteq", { sp_prim = lteq_prim; sp_gen =
    gen_lteq; sp_type = no_rule }) :: (("gt", { sp_prim = gt_prim; sp_gen =
    gen_gt; sp_type = no_rule }) :: (("gteq", { sp_prim = gteq_prim; sp_gen =
    gen_gteq; sp_type = no_rule }) :: (("eq_bool", { sp_prim = eq_bool_prim;
    sp_gen = gen_eq_bool; sp_type = no_rule }) :: (("eq_bits", { sp_prim =
    eq_bits_prim; sp_gen = gen_eq_bits; sp_type = no_rule }) :: (("neq_bits",
    { sp_prim = neq_bits_prim; sp_gen = gen_neq_bits; sp_type =
    no_rule }) :: (("length", { sp_prim = length_prim; sp_gen = gen_length;
    sp_type = length_type }) :: (("not_bits", { sp_prim = not_bits_prim;
    sp_gen = gen_not_bits; sp_type = same_width }) :: (("and_bits",
    { sp_prim = and_bits_prim; sp_gen = gen_and_bits; sp_type =
    same_width }) :: (("or_bits", { sp_prim = or_bits_prim; sp_gen =
    gen_or_bits; sp_type = same_width }) :: (("xor_bits", { sp_prim =
    xor_bits_prim; sp_gen = gen_xor_bits; sp_type =
    same_width }) :: (("add_bits", { sp_prim = add_bits_prim; sp_gen =
    gen_add_bits; sp_type = same_width }) :: (("sub_bits", { sp_prim =
    sub_bits_prim; sp_gen = gen_sub_bits; sp_type =
    same_width }) :: (("add_bits_int", { sp_prim = add_bits_int_prim;
    sp_gen = gen_add_bits_int; sp_type = same_width }) :: (("sub_bits_int",
    { sp_prim = sub_bits_int_prim; sp_gen = gen_sub_bits_int; sp_type =
    same_width }) :: (("zero_extend", { sp_prim = zero_extend_prim; sp_gen =
    gen_zero_extend; sp_type = len2 }) :: (("sign_extend", { sp_prim =
    sign_extend_prim; sp_gen = gen_sign_extend; sp_type =
    len2 }) :: (("sail_truncate", { sp_prim = truncate_prim; sp_gen =
    gen_truncate; sp_type = len2 }) :: (("sail_truncateLSB", { sp_prim =
    truncateLSB_prim; sp_gen = gen_truncateLSB; sp_type =
    len2 }) :: (("shiftl", { sp_prim = shiftl_prim; sp_gen = gen_shiftl;
    sp_type = same_width }) :: (("shiftr", { sp_prim = shiftr_prim; sp_gen =
    gen_shiftr; sp_type = same_width }) :: (("arith_shiftr", { sp_prim =
    arith_shiftr_prim; sp_gen = gen_arith_shiftr; sp_type =
    same_width }) :: (("shift_bits_left", { sp_prim = shift_bits_left_prim;
    sp_gen = gen_shift_bits_left; sp_type =
    same_width }) :: (("shift_bits_right", { sp_prim = shift_bits_right_prim;
    sp_gen = gen_shift_bits_right; sp_type = same_width }) :: (("append",
    { sp_prim = append_prim; sp_gen = gen_append; sp_type =
    append_type }) :: (("zeros", { sp_prim = zeros_prim; sp_gen = gen_zeros;
    sp_type = len1 }) :: (("ones", { sp_prim = ones_prim; sp_gen = gen_ones;
    sp_type = len1 }) :: (("vector_access", { sp_prim = vector_access_prim;
    sp_gen = gen_vector_access; sp_type =
    bit_type }) :: (("vector_access_inc", { sp_prim = vector_access_inc_prim;
    sp_gen = gen_vector_access_inc; sp_type =
    bit_type }) :: (("vector_subrange", { sp_prim = vector_subrange_prim;
    sp_gen = gen_vector_subrange; sp_type =
    range_type }) :: (("vector_subrange_inc", { sp_prim =
    vector_subrange_inc_prim; sp_gen = gen_vector_subrange_inc; sp_type =
    range_inc_type }) :: (("slice", { sp_prim = slice_prim; sp_gen =
    gen_slice; sp_type = len3 }) :: (("slice_inc", { sp_prim =
    slice_inc_prim; sp_gen = gen_slice_inc; sp_type =
    len3 }) :: (("vector_update", { sp_prim = vector_update_prim; sp_gen =
    gen_vector_update; sp_type = same_width }) :: (("vector_update_inc",
    { sp_prim = vector_update_inc_prim; sp_gen = gen_vector_update_inc;
    sp_type = same_width }) :: (("vector_update_subrange", { sp_prim =
    vector_update_subrange_prim; sp_gen = gen_vector_update_subrange;
    sp_type = same_width }) :: (("vector_update_subrange_inc", { sp_prim =
    vector_update_subrange_inc_prim; sp_gen = gen_vector_update_subrange_inc;
    sp_type = same_width }) :: (("sail_unsigned", { sp_prim = unsigned_prim;
    sp_gen = gen_unsigned; sp_type = unsigned_type }) :: (("sail_signed",
    { sp_prim = signed_prim; sp_gen = gen_signed; sp_type =
    signed_type }) :: (("count_leading_zeros", { sp_prim =
    count_leading_zeros_prim; sp_gen = gen_count_leading_zeros; sp_type =
    no_rule }) :: (("count_trailing_zeros", { sp_prim =
    count_trailing_zeros_prim; sp_gen = gen_count_trailing_zeros; sp_type =
    no_rule }) :: (("get_slice_int", { sp_prim = get_slice_int_prim; sp_gen =
    gen_get_slice_int; sp_type = len1of3 }) :: (("set_slice_int", { sp_prim =
    set_slice_int_prim; sp_gen = gen_set_slice_int; sp_type =
    no_rule }) :: (("set_slice", { sp_prim = set_slice_prim; sp_gen =
    gen_set_slice; sp_type =
    same_third }) :: []))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

(** val find_sprim : string -> sprim option **)

let find_sprim name =
  match find (fun p -> (=) (fst p) name) sprims with
  | Some p -> Some (snd p)
  | None -> None
