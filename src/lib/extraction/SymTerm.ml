[@@@warning "-a"]
open Datatypes
open List0
open ListDef
open SmtCtyp
open SmtExp
open SymOracle
open Base

(** val list_env : sval list -> env **)

let list_env ss =
  { env_val = (fun x srt ->
    match nth_error ss x with
    | Some s ->
      if decide (decide_rel sort_eq_dec (sort_of s) srt)
      then s
      else default_sval srt
    | None -> default_sval srt) }

(** val subst : (sort * exp) list -> exp -> exp **)

let rec subst es e = match e with
| Var (x, srt) ->
  (match nth_error es x with
   | Some p ->
     let (srt', e0) = p in
     if decide (decide_rel sort_eq_dec srt' srt) then e0 else default_exp srt
   | None -> default_exp srt)
| Not e0 -> Not (subst es e0)
| And (a, b) -> And ((subst es a), (subst es b))
| Or (a, b) -> Or ((subst es a), (subst es b))
| Eq (a, b) -> Eq ((subst es a), (subst es b))
| Ite (c, a, b) -> Ite ((subst es c), (subst es a), (subst es b))
| Unop (op, e0) -> Unop (op, (subst es e0))
| Binop (op, a, b) -> Binop (op, (subst es a), (subst es b))
| Cmp (op, a, b) -> Cmp (op, (subst es a), (subst es b))
| Concat (a, b) -> Concat ((subst es a), (subst es b))
| Extract (hi, lo, w, e0) -> Extract (hi, lo, w, (subst es e0))
| ZeroExtend (w, k, e0) -> ZeroExtend (w, k, (subst es e0))
| SignExtend (w, k, e0) -> SignExtend (w, k, (subst es e0))
| Sbv_mk (a, b) -> Sbv_mk ((subst es a), (subst es b))
| Sbv_len e0 -> Sbv_len (subst es e0)
| Sbv_contents e0 -> Sbv_contents (subst es e0)
| _ -> e

(** val unify : sterm -> sterm -> exp **)

let rec unify a b =
  match a with
  | Leaf l ->
    let (ct1, e1) = l in
    (match b with
     | Leaf l0 ->
       let (ct2, e2) = l0 in
       if decide (decide_rel ctyp_eq_dec ct1 ct2)
       then Eq (e1, e2)
       else Bool_lit false
     | Node (_, _) -> Bool_lit false)
  | Node (g, cs) ->
    (match b with
     | Leaf _ -> Bool_lit false
     | Node (h, ds) ->
       if decide (decide_rel tag_eq_dec g h)
       then let rec go cs0 ds0 =
              match cs0 with
              | [] ->
                (match ds0 with
                 | [] -> Bool_lit true
                 | _ :: _ -> Bool_lit false)
              | c :: cs1 ->
                (match ds0 with
                 | [] -> Bool_lit false
                 | d :: ds1 -> And ((unify c d), (go cs1 ds1)))
            in go cs ds
       else Bool_lit false)

(** val map2 : (gterm -> gterm -> gterm) -> Raw.raw -> Raw.raw -> Raw.raw **)

let map2 f r s =
  flat_map (fun a -> map (f a) s) r

(** val gterm_meet : gterm -> gterm -> gterm **)

let gterm_meet a b =
  match snd a with
  | Some x ->
    (match snd b with
     | Some y -> ((And ((And ((fst a), (fst b))), (unify x y))), (Some x))
     | None -> ((And ((fst a), (fst b))), (snd a)))
  | None -> ((And ((fst a), (fst b))), (snd b))
