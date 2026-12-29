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

(** val coq_when : bool -> value -> value option **)

let coq_when b v =
  if b then Some v else None

(** val mk_prim :
    string -> styp list -> styp -> (value list -> value option) -> prim **)

let mk_prim name args ret sem =
  { prim_name = name; prim_args = args; prim_ret = ret; prim_sem = sem }

(** val int1 :
    string -> (Big_int_Z.big_int -> bool) -> (Big_int_Z.big_int ->
    Big_int_Z.big_int) -> prim **)

let int1 name pre f =
  mk_prim name (ST_int :: []) ST_int (fun vs ->
    match vs with
    | [] -> None
    | v :: l ->
      (match v with
       | V_int x ->
         (match l with
          | [] -> coq_when (pre x) (V_int (f x))
          | _ :: _ -> None)
       | _ -> None))

(** val int2 :
    string -> (Big_int_Z.big_int -> Big_int_Z.big_int -> bool) ->
    (Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int) -> prim **)

let int2 name pre f =
  mk_prim name (ST_int :: (ST_int :: [])) ST_int (fun vs ->
    match vs with
    | [] -> None
    | v :: l ->
      (match v with
       | V_int x ->
         (match l with
          | [] -> None
          | v0 :: l0 ->
            (match v0 with
             | V_int y ->
               (match l0 with
                | [] -> coq_when (pre x y) (V_int (f x y))
                | _ :: _ -> None)
             | _ -> None))
       | _ -> None))

(** val int_cmp :
    string -> (Big_int_Z.big_int -> Big_int_Z.big_int -> bool) -> prim **)

let int_cmp name f =
  mk_prim name (ST_int :: (ST_int :: [])) ST_bool (fun vs ->
    match vs with
    | [] -> None
    | v :: l ->
      (match v with
       | V_int x ->
         (match l with
          | [] -> None
          | v0 :: l0 ->
            (match v0 with
             | V_int y ->
               (match l0 with
                | [] -> Some (V_bool (f x y))
                | _ :: _ -> None)
             | _ -> None))
       | _ -> None))

(** val always1 : Big_int_Z.big_int -> bool **)

let always1 _ =
  true

(** val always2 : Big_int_Z.big_int -> Big_int_Z.big_int -> bool **)

let always2 _ _ =
  true

(** val add_int_prim : prim **)

let add_int_prim =
  int2 "add_int" always2 add_int

(** val sub_int_prim : prim **)

let sub_int_prim =
  int2 "sub_int" always2 sub_int

(** val sub_nat_prim : prim **)

let sub_nat_prim =
  int2 "sub_nat" (fun x y ->
    (&&) (Z.leb Big_int_Z.zero_big_int x) (Z.leb Big_int_Z.zero_big_int y))
    sub_nat

(** val neg_int_prim : prim **)

let neg_int_prim =
  int1 "neg_int" always1 negate

(** val mult_int_prim : prim **)

let mult_int_prim =
  int2 "mult_int" always2 mult

(** val abs_int_prim : prim **)

let abs_int_prim =
  int1 "abs_int" always1 abs_int

(** val max_int_prim : prim **)

let max_int_prim =
  int2 "max_int" always2 max_int

(** val min_int_prim : prim **)

let min_int_prim =
  int2 "min_int" always2 min_int

(** val tdiv_int_prim : prim **)

let tdiv_int_prim =
  int2 "tdiv_int" always2 tdiv_int

(** val tmod_int_prim : prim **)

let tmod_int_prim =
  int2 "tmod_int" always2 tmod_int

(** val ediv_int_prim : prim **)

let ediv_int_prim =
  int2 "ediv_int" always2 ediv_int

(** val emod_int_prim : prim **)

let emod_int_prim =
  int2 "emod_int" always2 emod_int

(** val pow2_prim : prim **)

let pow2_prim =
  int1 "pow2" always1 pow2

(** val shl_int_prim : prim **)

let shl_int_prim =
  int2 "shl_int" (fun _ n -> Z.leb Big_int_Z.zero_big_int n) shl_int

(** val shr_int_prim : prim **)

let shr_int_prim =
  int2 "shr_int" (fun _ n -> Z.leb Big_int_Z.zero_big_int n) shr_int

(** val eq_int_prim : prim **)

let eq_int_prim =
  int_cmp "eq_int" eq_int

(** val lt_prim : prim **)

let lt_prim =
  int_cmp "lt" lt

(** val lteq_prim : prim **)

let lteq_prim =
  int_cmp "lteq" lteq

(** val gt_prim : prim **)

let gt_prim =
  int_cmp "gt" gt

(** val gteq_prim : prim **)

let gteq_prim =
  int_cmp "gteq" gteq

(** val bool2 : string -> (bool -> bool -> bool) -> prim **)

let bool2 name f =
  mk_prim name (ST_bool :: (ST_bool :: [])) ST_bool (fun vs ->
    match vs with
    | [] -> None
    | v :: l ->
      (match v with
       | V_bool x ->
         (match l with
          | [] -> None
          | v0 :: l0 ->
            (match v0 with
             | V_bool y ->
               (match l0 with
                | [] -> Some (V_bool (f x y))
                | _ :: _ -> None)
             | _ -> None))
       | _ -> None))

(** val eq_bool_prim : prim **)

let eq_bool_prim =
  bool2 "eq_bool" eq_bool

(** val bits1 : string -> (bvn -> bool) -> (bvn -> bvn) -> prim **)

let bits1 name pre f =
  mk_prim name (ST_bits :: []) ST_bits (fun vs ->
    match vs with
    | [] -> None
    | v :: l ->
      (match v with
       | V_bitvector x ->
         (match l with
          | [] -> coq_when (pre x) (V_bitvector (f x))
          | _ :: _ -> None)
       | _ -> None))

(** val bits2_same : string -> (bvn -> bvn -> bvn option) -> prim **)

let bits2_same name f =
  mk_prim name (ST_bits :: (ST_bits :: [])) ST_bits (fun vs ->
    match vs with
    | [] -> None
    | v :: l ->
      (match v with
       | V_bitvector x ->
         (match l with
          | [] -> None
          | v0 :: l0 ->
            (match v0 with
             | V_bitvector y ->
               (match l0 with
                | [] ->
                  fmap (Obj.magic (fun _ _ -> option_fmap)) (fun x0 ->
                    V_bitvector x0) (Obj.magic f x y)
                | _ :: _ -> None)
             | _ -> None))
       | _ -> None))

(** val bits_int :
    string -> (bvn -> Big_int_Z.big_int -> bool) -> (bvn -> Big_int_Z.big_int
    -> bvn) -> prim **)

let bits_int name pre f =
  mk_prim name (ST_bits :: (ST_int :: [])) ST_bits (fun vs ->
    match vs with
    | [] -> None
    | v :: l ->
      (match v with
       | V_bitvector x ->
         (match l with
          | [] -> None
          | v0 :: l0 ->
            (match v0 with
             | V_int n ->
               (match l0 with
                | [] -> coq_when (pre x n) (V_bitvector (f x n))
                | _ :: _ -> None)
             | _ -> None))
       | _ -> None))

(** val bits_cmp : string -> (bvn -> bvn -> bool) -> prim **)

let bits_cmp name f =
  mk_prim name (ST_bits :: (ST_bits :: [])) ST_bool (fun vs ->
    match vs with
    | [] -> None
    | v :: l ->
      (match v with
       | V_bitvector x ->
         (match l with
          | [] -> None
          | v0 :: l0 ->
            (match v0 with
             | V_bitvector y ->
               (match l0 with
                | [] -> coq_when (N.eqb x.bvn_n y.bvn_n) (V_bool (f x y))
                | _ :: _ -> None)
             | _ -> None))
       | _ -> None))

(** val always_bits : bvn -> bool **)

let always_bits _ =
  true

(** val always_bits_int : bvn -> Big_int_Z.big_int -> bool **)

let always_bits_int _ _ =
  true

(** val eq_bits_prim : prim **)

let eq_bits_prim =
  bits_cmp "eq_bits" eq_bits

(** val neq_bits_prim : prim **)

let neq_bits_prim =
  bits_cmp "neq_bits" (fun x y -> negb (eq_bits x y))

(** val length_prim : prim **)

let length_prim =
  mk_prim "length" (ST_bits :: []) ST_int (fun vs ->
    match vs with
    | [] -> None
    | v :: l ->
      (match v with
       | V_bitvector x ->
         (match l with
          | [] -> Some (V_int (width x))
          | _ :: _ -> None)
       | _ -> None))

(** val not_bits_prim : prim **)

let not_bits_prim =
  bits1 "not_bits" always_bits not_bits

(** val and_bits_prim : prim **)

let and_bits_prim =
  bits2_same "and_bits" and_bits

(** val or_bits_prim : prim **)

let or_bits_prim =
  bits2_same "or_bits" or_bits

(** val xor_bits_prim : prim **)

let xor_bits_prim =
  bits2_same "xor_bits" xor_bits

(** val add_bits_prim : prim **)

let add_bits_prim =
  bits2_same "add_bits" add_bits

(** val sub_bits_prim : prim **)

let sub_bits_prim =
  bits2_same "sub_bits" sub_bits

(** val add_bits_int_prim : prim **)

let add_bits_int_prim =
  bits_int "add_bits_int" always_bits_int add_bits_int

(** val sub_bits_int_prim : prim **)

let sub_bits_int_prim =
  bits_int "sub_bits_int" always_bits_int sub_bits_int

(** val zero_extend_prim : prim **)

let zero_extend_prim =
  bits_int "zero_extend" (fun x m -> Z.leb (width x) m) zero_extend

(** val sign_extend_prim : prim **)

let sign_extend_prim =
  bits_int "sign_extend" (fun x m -> Z.leb (width x) m) sign_extend

(** val truncate_prim : prim **)

let truncate_prim =
  bits_int "sail_truncate" (fun x m ->
    (&&) (Z.leb Big_int_Z.zero_big_int m) (Z.leb m (width x))) vector_truncate

(** val truncateLSB_prim : prim **)

let truncateLSB_prim =
  bits_int "sail_truncateLSB" (fun x m ->
    (&&) (Z.leb Big_int_Z.zero_big_int m) (Z.leb m (width x)))
    vector_truncateLSB

(** val shiftl_prim : prim **)

let shiftl_prim =
  bits_int "shiftl" always_bits_int shiftl

(** val shiftr_prim : prim **)

let shiftr_prim =
  bits_int "shiftr" always_bits_int shiftr

(** val arith_shiftr_prim : prim **)

let arith_shiftr_prim =
  bits_int "arith_shiftr" always_bits_int arith_shiftr

(** val shift_bits_left_prim : prim **)

let shift_bits_left_prim =
  mk_prim "shift_bits_left" (ST_bits :: (ST_bits :: [])) ST_bits (fun vs ->
    match vs with
    | [] -> None
    | v :: l ->
      (match v with
       | V_bitvector x ->
         (match l with
          | [] -> None
          | v0 :: l0 ->
            (match v0 with
             | V_bitvector y ->
               (match l0 with
                | [] -> Some (V_bitvector (shift_bits_left x y))
                | _ :: _ -> None)
             | _ -> None))
       | _ -> None))

(** val shift_bits_right_prim : prim **)

let shift_bits_right_prim =
  mk_prim "shift_bits_right" (ST_bits :: (ST_bits :: [])) ST_bits (fun vs ->
    match vs with
    | [] -> None
    | v :: l ->
      (match v with
       | V_bitvector x ->
         (match l with
          | [] -> None
          | v0 :: l0 ->
            (match v0 with
             | V_bitvector y ->
               (match l0 with
                | [] -> Some (V_bitvector (shift_bits_right x y))
                | _ :: _ -> None)
             | _ -> None))
       | _ -> None))

(** val append_prim : prim **)

let append_prim =
  mk_prim "append" (ST_bits :: (ST_bits :: [])) ST_bits (fun vs ->
    match vs with
    | [] -> None
    | v :: l ->
      (match v with
       | V_bitvector x ->
         (match l with
          | [] -> None
          | v0 :: l0 ->
            (match v0 with
             | V_bitvector y ->
               (match l0 with
                | [] -> Some (V_bitvector (append x y))
                | _ :: _ -> None)
             | _ -> None))
       | _ -> None))

(** val zeros_prim : prim **)

let zeros_prim =
  mk_prim "zeros" (ST_int :: []) ST_bits (fun vs ->
    match vs with
    | [] -> None
    | v :: l ->
      (match v with
       | V_int n ->
         (match l with
          | [] ->
            coq_when (Z.leb Big_int_Z.zero_big_int n) (V_bitvector (zeros n))
          | _ :: _ -> None)
       | _ -> None))

(** val ones_prim : prim **)

let ones_prim =
  mk_prim "ones" (ST_int :: []) ST_bits (fun vs ->
    match vs with
    | [] -> None
    | v :: l ->
      (match v with
       | V_int n ->
         (match l with
          | [] ->
            coq_when (Z.leb Big_int_Z.zero_big_int n) (V_bitvector (ones n))
          | _ :: _ -> None)
       | _ -> None))

(** val vector_access_prim : prim **)

let vector_access_prim =
  mk_prim "vector_access" (ST_bits :: (ST_int :: [])) ST_bits (fun vs ->
    match vs with
    | [] -> None
    | v :: l ->
      (match v with
       | V_bitvector x ->
         (match l with
          | [] -> None
          | v0 :: l0 ->
            (match v0 with
             | V_int i ->
               (match l0 with
                | [] ->
                  coq_when
                    ((&&) (Z.leb Big_int_Z.zero_big_int i)
                      (Z.ltb i (width x)))
                    (V_bitvector (access x i))
                | _ :: _ -> None)
             | _ -> None))
       | _ -> None))

(** val vector_access_inc_prim : prim **)

let vector_access_inc_prim =
  mk_prim "vector_access_inc" (ST_bits :: (ST_int :: [])) ST_bits (fun vs ->
    match vs with
    | [] -> None
    | v :: l ->
      (match v with
       | V_bitvector x ->
         (match l with
          | [] -> None
          | v0 :: l0 ->
            (match v0 with
             | V_int i ->
               (match l0 with
                | [] ->
                  coq_when
                    ((&&) (Z.leb Big_int_Z.zero_big_int i)
                      (Z.ltb i (width x)))
                    (V_bitvector (access_inc x i))
                | _ :: _ -> None)
             | _ -> None))
       | _ -> None))

(** val vector_subrange_prim : prim **)

let vector_subrange_prim =
  mk_prim "vector_subrange" (ST_bits :: (ST_int :: (ST_int :: []))) ST_bits
    (fun vs ->
    match vs with
    | [] -> None
    | v :: l ->
      (match v with
       | V_bitvector x ->
         (match l with
          | [] -> None
          | v0 :: l0 ->
            (match v0 with
             | V_int hi ->
               (match l0 with
                | [] -> None
                | v1 :: l1 ->
                  (match v1 with
                   | V_int lo ->
                     (match l1 with
                      | [] ->
                        coq_when
                          ((&&)
                            ((&&) (Z.leb Big_int_Z.zero_big_int lo)
                              (Z.leb lo hi))
                            (Z.ltb hi (width x)))
                          (V_bitvector (subrange x hi lo))
                      | _ :: _ -> None)
                   | _ -> None))
             | _ -> None))
       | _ -> None))

(** val vector_subrange_inc_prim : prim **)

let vector_subrange_inc_prim =
  mk_prim "vector_subrange_inc" (ST_bits :: (ST_int :: (ST_int :: [])))
    ST_bits (fun vs ->
    match vs with
    | [] -> None
    | v :: l ->
      (match v with
       | V_bitvector x ->
         (match l with
          | [] -> None
          | v0 :: l0 ->
            (match v0 with
             | V_int lo ->
               (match l0 with
                | [] -> None
                | v1 :: l1 ->
                  (match v1 with
                   | V_int hi ->
                     (match l1 with
                      | [] ->
                        coq_when
                          ((&&)
                            ((&&) (Z.leb Big_int_Z.zero_big_int lo)
                              (Z.leb lo hi))
                            (Z.ltb hi (width x)))
                          (V_bitvector (subrange_inc x lo hi))
                      | _ :: _ -> None)
                   | _ -> None))
             | _ -> None))
       | _ -> None))

(** val slice_prim : prim **)

let slice_prim =
  mk_prim "slice" (ST_bits :: (ST_int :: (ST_int :: []))) ST_bits (fun vs ->
    match vs with
    | [] -> None
    | v :: l ->
      (match v with
       | V_bitvector x ->
         (match l with
          | [] -> None
          | v0 :: l0 ->
            (match v0 with
             | V_int start ->
               (match l0 with
                | [] -> None
                | v1 :: l1 ->
                  (match v1 with
                   | V_int len ->
                     (match l1 with
                      | [] ->
                        coq_when (Z.leb Big_int_Z.zero_big_int len)
                          (V_bitvector (slice x start len))
                      | _ :: _ -> None)
                   | _ -> None))
             | _ -> None))
       | _ -> None))

(** val slice_inc_prim : prim **)

let slice_inc_prim =
  mk_prim "slice_inc" (ST_bits :: (ST_int :: (ST_int :: []))) ST_bits
    (fun vs ->
    match vs with
    | [] -> None
    | v :: l ->
      (match v with
       | V_bitvector x ->
         (match l with
          | [] -> None
          | v0 :: l0 ->
            (match v0 with
             | V_int start ->
               (match l0 with
                | [] -> None
                | v1 :: l1 ->
                  (match v1 with
                   | V_int len ->
                     (match l1 with
                      | [] ->
                        coq_when
                          ((&&)
                            ((&&)
                              ((&&) (Z.leb Big_int_Z.zero_big_int start)
                                (Z.ltb start (width x)))
                              (Z.leb (Z.add start len) (width x)))
                            (Z.leb Big_int_Z.zero_big_int len))
                          (V_bitvector (slice_inc x start len))
                      | _ :: _ -> None)
                   | _ -> None))
             | _ -> None))
       | _ -> None))

(** val vector_update_prim : prim **)

let vector_update_prim =
  mk_prim "vector_update" (ST_bits :: (ST_int :: (ST_bits :: []))) ST_bits
    (fun vs ->
    match vs with
    | [] -> None
    | v :: l ->
      (match v with
       | V_bitvector x ->
         (match l with
          | [] -> None
          | v0 :: l0 ->
            (match v0 with
             | V_int i ->
               (match l0 with
                | [] -> None
                | v1 :: l1 ->
                  (match v1 with
                   | V_bitvector b ->
                     (match l1 with
                      | [] ->
                        coq_when
                          ((&&)
                            ((&&) (Z.leb Big_int_Z.zero_big_int i)
                              (Z.ltb i (width x)))
                            (Z.eqb (width b) Big_int_Z.unit_big_int))
                          (V_bitvector (set_slice x i b))
                      | _ :: _ -> None)
                   | _ -> None))
             | _ -> None))
       | _ -> None))

(** val vector_update_inc_prim : prim **)

let vector_update_inc_prim =
  mk_prim "vector_update_inc" (ST_bits :: (ST_int :: (ST_bits :: [])))
    ST_bits (fun vs ->
    match vs with
    | [] -> None
    | v :: l ->
      (match v with
       | V_bitvector x ->
         (match l with
          | [] -> None
          | v0 :: l0 ->
            (match v0 with
             | V_int i ->
               (match l0 with
                | [] -> None
                | v1 :: l1 ->
                  (match v1 with
                   | V_bitvector b ->
                     (match l1 with
                      | [] ->
                        coq_when
                          ((&&)
                            ((&&) (Z.leb Big_int_Z.zero_big_int i)
                              (Z.ltb i (width x)))
                            (Z.eqb (width b) Big_int_Z.unit_big_int))
                          (V_bitvector (update_inc x i b))
                      | _ :: _ -> None)
                   | _ -> None))
             | _ -> None))
       | _ -> None))

(** val vector_update_subrange_prim : prim **)

let vector_update_subrange_prim =
  mk_prim "vector_update_subrange"
    (ST_bits :: (ST_int :: (ST_int :: (ST_bits :: [])))) ST_bits (fun vs ->
    match vs with
    | [] -> None
    | v :: l ->
      (match v with
       | V_bitvector x ->
         (match l with
          | [] -> None
          | v0 :: l0 ->
            (match v0 with
             | V_int hi ->
               (match l0 with
                | [] -> None
                | v1 :: l1 ->
                  (match v1 with
                   | V_int lo ->
                     (match l1 with
                      | [] -> None
                      | v2 :: l2 ->
                        (match v2 with
                         | V_bitvector y ->
                           (match l2 with
                            | [] ->
                              coq_when
                                ((&&)
                                  ((&&)
                                    ((&&) (Z.leb Big_int_Z.zero_big_int lo)
                                      (Z.leb lo hi))
                                    (Z.ltb hi (width x)))
                                  (Z.eqb (width y)
                                    (Z.add (Z.sub hi lo)
                                      Big_int_Z.unit_big_int)))
                                (V_bitvector (update_subrange x hi lo y))
                            | _ :: _ -> None)
                         | _ -> None))
                   | _ -> None))
             | _ -> None))
       | _ -> None))

(** val vector_update_subrange_inc_prim : prim **)

let vector_update_subrange_inc_prim =
  mk_prim "vector_update_subrange_inc"
    (ST_bits :: (ST_int :: (ST_int :: (ST_bits :: [])))) ST_bits (fun vs ->
    match vs with
    | [] -> None
    | v :: l ->
      (match v with
       | V_bitvector x ->
         (match l with
          | [] -> None
          | v0 :: l0 ->
            (match v0 with
             | V_int lo ->
               (match l0 with
                | [] -> None
                | v1 :: l1 ->
                  (match v1 with
                   | V_int hi ->
                     (match l1 with
                      | [] -> None
                      | v2 :: l2 ->
                        (match v2 with
                         | V_bitvector y ->
                           (match l2 with
                            | [] ->
                              coq_when
                                ((&&)
                                  ((&&)
                                    ((&&) (Z.leb Big_int_Z.zero_big_int lo)
                                      (Z.leb lo hi))
                                    (Z.ltb hi (width x)))
                                  (Z.eqb (width y)
                                    (Z.add (Z.sub hi lo)
                                      Big_int_Z.unit_big_int)))
                                (V_bitvector (update_subrange_inc x lo hi y))
                            | _ :: _ -> None)
                         | _ -> None))
                   | _ -> None))
             | _ -> None))
       | _ -> None))

(** val unsigned_prim : prim **)

let unsigned_prim =
  mk_prim "sail_unsigned" (ST_bits :: []) ST_int (fun vs ->
    match vs with
    | [] -> None
    | v :: l ->
      (match v with
       | V_bitvector x ->
         (match l with
          | [] -> Some (V_int (uint x))
          | _ :: _ -> None)
       | _ -> None))

(** val signed_prim : prim **)

let signed_prim =
  mk_prim "sail_signed" (ST_bits :: []) ST_int (fun vs ->
    match vs with
    | [] -> None
    | v :: l ->
      (match v with
       | V_bitvector x ->
         (match l with
          | [] ->
            coq_when (Z.ltb Big_int_Z.zero_big_int (width x)) (V_int (sint x))
          | _ :: _ -> None)
       | _ -> None))

(** val count_leading_zeros_prim : prim **)

let count_leading_zeros_prim =
  mk_prim "count_leading_zeros" (ST_bits :: []) ST_int (fun vs ->
    match vs with
    | [] -> None
    | v :: l ->
      (match v with
       | V_bitvector x ->
         (match l with
          | [] ->
            coq_when (Z.leb Big_int_Z.unit_big_int (width x)) (V_int
              (count_leading_zeros x))
          | _ :: _ -> None)
       | _ -> None))

(** val count_trailing_zeros_prim : prim **)

let count_trailing_zeros_prim =
  mk_prim "count_trailing_zeros" (ST_bits :: []) ST_int (fun vs ->
    match vs with
    | [] -> None
    | v :: l ->
      (match v with
       | V_bitvector x ->
         (match l with
          | [] ->
            coq_when (Z.leb Big_int_Z.unit_big_int (width x)) (V_int
              (count_trailing_zeros x))
          | _ :: _ -> None)
       | _ -> None))

(** val get_slice_int_prim : prim **)

let get_slice_int_prim =
  mk_prim "get_slice_int" (ST_int :: (ST_int :: (ST_int :: []))) ST_bits
    (fun vs ->
    match vs with
    | [] -> None
    | v :: l ->
      (match v with
       | V_int w ->
         (match l with
          | [] -> None
          | v0 :: l0 ->
            (match v0 with
             | V_int m ->
               (match l0 with
                | [] -> None
                | v1 :: l1 ->
                  (match v1 with
                   | V_int o ->
                     (match l1 with
                      | [] ->
                        coq_when (Z.leb Big_int_Z.zero_big_int w)
                          (V_bitvector (get_slice_int w m o))
                      | _ :: _ -> None)
                   | _ -> None))
             | _ -> None))
       | _ -> None))

(** val set_slice_int_prim : prim **)

let set_slice_int_prim =
  mk_prim "set_slice_int" (ST_int :: (ST_int :: (ST_int :: (ST_bits :: []))))
    ST_int (fun vs ->
    match vs with
    | [] -> None
    | v :: l ->
      (match v with
       | V_int w ->
         (match l with
          | [] -> None
          | v0 :: l0 ->
            (match v0 with
             | V_int m ->
               (match l0 with
                | [] -> None
                | v1 :: l1 ->
                  (match v1 with
                   | V_int o ->
                     (match l1 with
                      | [] -> None
                      | v2 :: l2 ->
                        (match v2 with
                         | V_bitvector x ->
                           (match l2 with
                            | [] ->
                              coq_when (Z.eqb (width x) w) (V_int
                                (set_slice_int w m o x))
                            | _ :: _ -> None)
                         | _ -> None))
                   | _ -> None))
             | _ -> None))
       | _ -> None))

(** val set_slice_prim : prim **)

let set_slice_prim =
  mk_prim "set_slice"
    (ST_int :: (ST_int :: (ST_bits :: (ST_int :: (ST_bits :: []))))) ST_bits
    (fun vs ->
    match vs with
    | [] -> None
    | v :: l ->
      (match v with
       | V_int n ->
         (match l with
          | [] -> None
          | v0 :: l0 ->
            (match v0 with
             | V_int m ->
               (match l0 with
                | [] -> None
                | v1 :: l1 ->
                  (match v1 with
                   | V_bitvector out ->
                     (match l1 with
                      | [] -> None
                      | v2 :: l2 ->
                        (match v2 with
                         | V_int start ->
                           (match l2 with
                            | [] -> None
                            | v3 :: l3 ->
                              (match v3 with
                               | V_bitvector x ->
                                 (match l3 with
                                  | [] ->
                                    coq_when
                                      ((&&) (Z.eqb (width out) n)
                                        (Z.eqb (width x) m))
                                      (V_bitvector (set_slice out start x))
                                  | _ :: _ -> None)
                               | _ -> None))
                         | _ -> None))
                   | _ -> None))
             | _ -> None))
       | _ -> None))
