[@@@warning "-a"]
open BinInt
open BinNat
open Bool
open Datatypes
open ListDef
open PeanoNat
open SmtExp
open SmtGen
open Base
open Decidable
open Definitions

(** val is_ones : Big_int_Z.big_int -> bv -> bool **)

let is_ones n b =
  Z.eqb b.bv_unsigned (Z.ones (Z.of_N n))

(** val covers :
    Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int -> bool **)

let covers m hi lo =
  let l = Z.of_N (N.add (N.sub hi lo) Big_int_Z.unit_big_int) in
  Z.eqb (Z.coq_land (Z.shiftr m (Z.of_N lo)) (Z.ones l)) (Z.ones l)

(** val step : exp -> exp **)

let step e = match e with
| Eq (e1, e2) ->
  (match e1 with
   | Sbv_mk (l1, c1) ->
     (match e2 with
      | Sbv_mk (l2, c2) -> And ((Eq (l1, l2)), (Eq (c1, c2)))
      | _ -> e)
   | _ -> e)
| Ite (c, t, f) -> (match c with
                    | Bool_lit b -> if b then t else f
                    | _ -> e)
| Binop (op, e1, e2) ->
  (match op with
   | Bvand ->
     (match e1 with
      | Bitvec_lit (n, m) ->
        (match e2 with
         | Bitvec_lit (n0, m0) -> if is_ones n0 m0 then e1 else e
         | _ -> if is_ones n m then e2 else e)
      | _ ->
        (match e2 with
         | Bitvec_lit (n, m) -> if is_ones n m then e1 else e
         | _ -> e))
   | _ -> e)
| Extract (hi, lo, w, e1) ->
  if (&&) (N.eqb lo Big_int_Z.zero_big_int)
       (N.eqb (N.add hi Big_int_Z.unit_big_int) w)
  then e1
  else (match e1 with
        | Binop (op, e2, e0) ->
          (match op with
           | Bvand ->
             (match e0 with
              | Bitvec_lit (_, m) ->
                if covers m.bv_unsigned hi lo
                then Extract (hi, lo, w, e2)
                else e
              | _ -> e)
           | Bvlshr ->
             (match e0 with
              | Bitvec_lit (_, k) ->
                if Z.ltb (Z.add (Z.of_N hi) k.bv_unsigned) (Z.of_N w)
                then Extract ((N.add hi (Z.to_N k.bv_unsigned)),
                       (N.add lo (Z.to_N k.bv_unsigned)), w, e2)
                else e
              | _ -> e)
           | _ -> e)
        | ZeroExtend (w', k, e2) ->
          if (&&) (N.eqb w' w) (N.ltb hi (N.sub w k))
          then Extract (hi, lo, (N.sub w k), e2)
          else e
        | SignExtend (w', k, e2) ->
          if (&&) (N.eqb w' w) (N.ltb hi (N.sub w k))
          then Extract (hi, lo, (N.sub w k), e2)
          else e
        | _ -> e)
| SignExtend (w, k, e0) ->
  (match e0 with
   | ZeroExtend (w', k', e1) ->
     if (&&) (N.ltb Big_int_Z.zero_big_int k') (N.eqb w' (N.sub w k))
     then ZeroExtend (w, (N.add k k'), e1)
     else e
   | _ -> e)
| Sbv_len e0 -> (match e0 with
                 | Sbv_mk (l, _) -> l
                 | _ -> e)
| Sbv_contents e0 -> (match e0 with
                      | Sbv_mk (_, c) -> c
                      | _ -> e)
| _ -> e

(** val closed : exp -> bool **)

let rec closed = function
| Var (_, _) -> false
| Not e0 -> closed e0
| And (e1, e2) -> (&&) (closed e1) (closed e2)
| Or (e1, e2) -> (&&) (closed e1) (closed e2)
| Eq (e1, e2) -> (&&) (closed e1) (closed e2)
| Ite (c, t, f) -> (&&) ((&&) (closed c) (closed t)) (closed f)
| Unop (_, e0) -> closed e0
| Binop (_, e1, e2) -> (&&) (closed e1) (closed e2)
| Cmp (_, e1, e2) -> (&&) (closed e1) (closed e2)
| Concat (e1, e2) -> (&&) (closed e1) (closed e2)
| Extract (_, _, _, e0) -> closed e0
| ZeroExtend (_, _, e0) -> closed e0
| SignExtend (_, _, e0) -> closed e0
| Sbv_mk (e1, e2) -> (&&) (closed e1) (closed e2)
| Sbv_len e0 -> closed e0
| Sbv_contents e0 -> closed e0
| _ -> true

(** val small_shifts : exp -> bool **)

let rec small_shifts = function
| Not e0 -> small_shifts e0
| And (e1, e2) -> (&&) (small_shifts e1) (small_shifts e2)
| Or (e1, e2) -> (&&) (small_shifts e1) (small_shifts e2)
| Eq (e1, e2) -> (&&) (small_shifts e1) (small_shifts e2)
| Ite (c, t, f) ->
  (&&) ((&&) (small_shifts c) (small_shifts t)) (small_shifts f)
| Unop (_, e0) -> small_shifts e0
| Binop (op, e1, e2) ->
  (match op with
   | Bvshl ->
     (&&) (small_shifts e1)
       (match e2 with
        | Bitvec_lit (n, k) -> Z.leb k.bv_unsigned (Z.of_N n)
        | _ -> false)
   | Bvlshr ->
     (&&) (small_shifts e1)
       (match e2 with
        | Bitvec_lit (n, k) -> Z.leb k.bv_unsigned (Z.of_N n)
        | _ -> false)
   | Bvashr ->
     (&&) (small_shifts e1)
       (match e2 with
        | Bitvec_lit (n, k) -> Z.leb k.bv_unsigned (Z.of_N n)
        | _ -> false)
   | _ -> (&&) (small_shifts e1) (small_shifts e2))
| Cmp (_, e1, e2) -> (&&) (small_shifts e1) (small_shifts e2)
| Concat (e1, e2) -> (&&) (small_shifts e1) (small_shifts e2)
| Extract (_, _, _, e0) -> small_shifts e0
| ZeroExtend (_, _, e0) -> small_shifts e0
| SignExtend (_, _, e0) -> small_shifts e0
| Sbv_mk (e1, e2) -> (&&) (small_shifts e1) (small_shifts e2)
| Sbv_len e0 -> small_shifts e0
| Sbv_contents e0 -> small_shifts e0
| _ -> true

(** val fold : exp -> exp **)

let fold e = match e with
| Bool_lit _ -> e
| Bitvec_lit (_, _) -> e
| Var (_, _) -> e
| _ ->
  if (&&) (closed e) (small_shifts e)
  then (match eval default_env e with
        | Some s ->
          (match s with
           | Bool b -> Bool_lit b
           | Bv (n, x) -> Bitvec_lit (n, x)
           | Sbv (_, _, _) -> e)
        | None -> e)
  else e

(** val unop_eq_dec : (unop, unop) coq_RelDecision **)

let unop_eq_dec x y =
  match x with
  | Bvnot -> (match y with
              | Bvnot -> true
              | _ -> false)
  | Bvneg -> (match y with
              | Bvneg -> true
              | _ -> false)
  | Bvclz -> (match y with
              | Bvclz -> true
              | _ -> false)
  | Bvctz -> (match y with
              | Bvctz -> true
              | _ -> false)

(** val binop_eq_dec : (binop, binop) coq_RelDecision **)

let binop_eq_dec x y =
  match x with
  | Bvadd -> (match y with
              | Bvadd -> true
              | _ -> false)
  | Bvsub -> (match y with
              | Bvsub -> true
              | _ -> false)
  | Bvmul -> (match y with
              | Bvmul -> true
              | _ -> false)
  | Bvand -> (match y with
              | Bvand -> true
              | _ -> false)
  | Bvor -> (match y with
             | Bvor -> true
             | _ -> false)
  | Bvxor -> (match y with
              | Bvxor -> true
              | _ -> false)
  | Bvshl -> (match y with
              | Bvshl -> true
              | _ -> false)
  | Bvlshr -> (match y with
               | Bvlshr -> true
               | _ -> false)
  | Bvashr -> (match y with
               | Bvashr -> true
               | _ -> false)
  | Bvudiv -> (match y with
               | Bvudiv -> true
               | _ -> false)
  | Bvurem -> (match y with
               | Bvurem -> true
               | _ -> false)
  | Bvsdiv -> (match y with
               | Bvsdiv -> true
               | _ -> false)
  | Bvsrem -> (match y with
               | Bvsrem -> true
               | _ -> false)

(** val cmpop_eq_dec : (cmpop, cmpop) coq_RelDecision **)

let cmpop_eq_dec x y =
  match x with
  | Bvult -> (match y with
              | Bvult -> true
              | _ -> false)
  | Bvule -> (match y with
              | Bvule -> true
              | _ -> false)
  | Bvslt -> (match y with
              | Bvslt -> true
              | _ -> false)
  | Bvsle -> (match y with
              | Bvsle -> true
              | _ -> false)

(** val exp_eqb : exp -> exp -> bool **)

let rec exp_eqb a b =
  match a with
  | Bool_lit x -> (match b with
                   | Bool_lit y -> eqb x y
                   | _ -> false)
  | Bitvec_lit (n, x) ->
    (match b with
     | Bitvec_lit (m, y) ->
       (&&) (N.eqb n m) (Z.eqb x.bv_unsigned y.bv_unsigned)
     | _ -> false)
  | Var (x, s) ->
    (match b with
     | Var (y, t) ->
       (&&) (Nat.eqb x y) (bool_decide (decide_rel sort_eq_dec s t))
     | _ -> false)
  | Not a0 -> (match b with
               | Not b0 -> exp_eqb a0 b0
               | _ -> false)
  | And (a1, a2) ->
    (match b with
     | And (b1, b2) -> (&&) (exp_eqb a1 b1) (exp_eqb a2 b2)
     | _ -> false)
  | Or (a1, a2) ->
    (match b with
     | Or (b1, b2) -> (&&) (exp_eqb a1 b1) (exp_eqb a2 b2)
     | _ -> false)
  | Eq (a1, a2) ->
    (match b with
     | Eq (b1, b2) -> (&&) (exp_eqb a1 b1) (exp_eqb a2 b2)
     | _ -> false)
  | Ite (a1, a2, a3) ->
    (match b with
     | Ite (b1, b2, b3) ->
       (&&) ((&&) (exp_eqb a1 b1) (exp_eqb a2 b2)) (exp_eqb a3 b3)
     | _ -> false)
  | Unop (o, a0) ->
    (match b with
     | Unop (p, b0) ->
       (&&) (bool_decide (decide_rel unop_eq_dec o p)) (exp_eqb a0 b0)
     | _ -> false)
  | Binop (o, a1, a2) ->
    (match b with
     | Binop (p, b1, b2) ->
       (&&)
         ((&&) (bool_decide (decide_rel binop_eq_dec o p)) (exp_eqb a1 b1))
         (exp_eqb a2 b2)
     | _ -> false)
  | Cmp (o, a1, a2) ->
    (match b with
     | Cmp (p, b1, b2) ->
       (&&)
         ((&&) (bool_decide (decide_rel cmpop_eq_dec o p)) (exp_eqb a1 b1))
         (exp_eqb a2 b2)
     | _ -> false)
  | Concat (a1, a2) ->
    (match b with
     | Concat (b1, b2) -> (&&) (exp_eqb a1 b1) (exp_eqb a2 b2)
     | _ -> false)
  | Extract (i, j, w, a0) ->
    (match b with
     | Extract (i', j', w', b0) ->
       (&&) ((&&) ((&&) (N.eqb i i') (N.eqb j j')) (N.eqb w w'))
         (exp_eqb a0 b0)
     | _ -> false)
  | ZeroExtend (w, k, a0) ->
    (match b with
     | ZeroExtend (w', k', b0) ->
       (&&) ((&&) (N.eqb w w') (N.eqb k k')) (exp_eqb a0 b0)
     | _ -> false)
  | SignExtend (w, k, a0) ->
    (match b with
     | SignExtend (w', k', b0) ->
       (&&) ((&&) (N.eqb w w') (N.eqb k k')) (exp_eqb a0 b0)
     | _ -> false)
  | Sbv_mk (a1, a2) ->
    (match b with
     | Sbv_mk (b1, b2) -> (&&) (exp_eqb a1 b1) (exp_eqb a2 b2)
     | _ -> false)
  | Sbv_len a0 -> (match b with
                   | Sbv_len b0 -> exp_eqb a0 b0
                   | _ -> false)
  | Sbv_contents a0 ->
    (match b with
     | Sbv_contents b0 -> exp_eqb a0 b0
     | _ -> false)

(** val occurs : exp -> exp -> bool **)

let rec occurs x e =
  (||) (exp_eqb x e)
    (match e with
     | And (a, b) -> (||) (occurs x a) (occurs x b)
     | _ -> false)

(** val and_into : exp -> exp -> exp **)

let rec and_into a b =
  if occurs a b
  then b
  else (match a with
        | And (x, y) -> and_into x (and_into y b)
        | _ -> And (a, b))

(** val mk_not : exp -> exp **)

let mk_not a = match a with
| Bool_lit b -> Bool_lit (negb b)
| Not c -> c
| _ -> Not a

(** val mk_and : exp -> exp -> exp **)

let mk_and a b =
  match a with
  | Bool_lit b0 ->
    if b0
    then b
    else (match b with
          | Bool_lit b1 -> if b1 then a else Bool_lit false
          | _ -> Bool_lit false)
  | Bitvec_lit (_, _) ->
    (match b with
     | Bool_lit b1 -> if b1 then a else Bool_lit false
     | _ -> and_into a b)
  | _ ->
    (match b with
     | Bool_lit b0 -> if b0 then a else Bool_lit false
     | _ -> and_into a b)

(** val mk_or : exp -> exp -> exp **)

let mk_or a b =
  match a with
  | Bool_lit b0 ->
    if b0
    then (match b with
          | Bool_lit b1 -> if b1 then Bool_lit true else a
          | _ -> Bool_lit true)
    else b
  | Bitvec_lit (_, _) ->
    (match b with
     | Bool_lit b1 -> if b1 then Bool_lit true else a
     | _ -> Or (a, b))
  | _ ->
    (match b with
     | Bool_lit b0 -> if b0 then Bool_lit true else a
     | _ -> Or (a, b))

(** val steps : Big_int_Z.big_int -> exp -> exp **)

let rec steps fuel e =
  (fun fO fS n -> if Big_int_Z.sign_big_int n <= 0 then fO ()
  else fS (Big_int_Z.pred_big_int n))
    (fun _ -> e)
    (fun fuel0 -> steps fuel0 (step (fold e)))
    fuel

(** val opt : exp -> exp **)

let rec opt e =
  steps (Big_int_Z.succ_big_int (Big_int_Z.succ_big_int
    (Big_int_Z.succ_big_int (Big_int_Z.succ_big_int
    Big_int_Z.zero_big_int))))
    (match e with
     | Not e0 -> mk_not (opt e0)
     | And (e1, e2) -> mk_and (opt e1) (opt e2)
     | Or (e1, e2) -> mk_or (opt e1) (opt e2)
     | Eq (e1, e2) -> Eq ((opt e1), (opt e2))
     | Ite (c, t, f) -> Ite ((opt c), (opt t), (opt f))
     | Unop (op, e0) -> Unop (op, (opt e0))
     | Binop (op, e1, e2) -> Binop (op, (opt e1), (opt e2))
     | Cmp (op, e1, e2) -> Cmp (op, (opt e1), (opt e2))
     | Concat (e1, e2) -> Concat ((opt e1), (opt e2))
     | Extract (hi, lo, w, e0) -> Extract (hi, lo, w, (opt e0))
     | ZeroExtend (w, k, e0) -> ZeroExtend (w, k, (opt e0))
     | SignExtend (w, k, e0) -> SignExtend (w, k, (opt e0))
     | Sbv_mk (l, c) -> Sbv_mk ((opt l), (opt c))
     | Sbv_len e0 -> Sbv_len (opt e0)
     | Sbv_contents e0 -> Sbv_contents (opt e0)
     | _ -> e)

(** val optimize : generator -> generator **)

let optimize g chk cts rt es =
  match g chk cts rt es with
  | Ok a -> let (e, cs) = a in Ok ((opt e), (map opt cs))
  | Error msg -> Error msg
