(****************************************************************************)
(*     Sail                                                                 *)
(*                                                                          *)
(*  Sail and the Sail architecture models here, comprising all files and    *)
(*  directories except the ASL-derived Sail code in the aarch64 directory,  *)
(*  are subject to the BSD two-clause licence below.                        *)
(*                                                                          *)
(*  The ASL derived parts of the ARMv8.3 specification in                   *)
(*  aarch64/no_vector and aarch64/full are copyright ARM Ltd.               *)
(*                                                                          *)
(*  Copyright (c) 2013-2021                                                 *)
(*    Kathyrn Gray                                                          *)
(*    Shaked Flur                                                           *)
(*    Stephen Kell                                                          *)
(*    Gabriel Kerneis                                                       *)
(*    Robert Norton-Wright                                                  *)
(*    Christopher Pulte                                                     *)
(*    Peter Sewell                                                          *)
(*    Alasdair Armstrong                                                    *)
(*    Brian Campbell                                                        *)
(*    Thomas Bauereiss                                                      *)
(*    Anthony Fox                                                           *)
(*    Jon French                                                            *)
(*    Dominic Mulligan                                                      *)
(*    Stephen Kell                                                          *)
(*    Mark Wassell                                                          *)
(*    Alastair Reid (Arm Ltd)                                               *)
(*                                                                          *)
(*  All rights reserved.                                                    *)
(*                                                                          *)
(*  This work was partially supported by EPSRC grant EP/K008528/1 <a        *)
(*  href="http://www.cl.cam.ac.uk/users/pes20/rems">REMS: Rigorous          *)
(*  Engineering for Mainstream Systems</a>, an ARM iCASE award, EPSRC IAA   *)
(*  KTF funding, and donations from Arm.  This project has received         *)
(*  funding from the European Research Council (ERC) under the European     *)
(*  Union’s Horizon 2020 research and innovation programme (grant           *)
(*  agreement No 789108, ELVER).                                            *)
(*                                                                          *)
(*  This software was developed by SRI International and the University of  *)
(*  Cambridge Computer Laboratory (Department of Computer Science and       *)
(*  Technology) under DARPA/AFRL contracts FA8650-18-C-7809 ("CIFV")        *)
(*  and FA8750-10-C-0237 ("CTSRD").                                         *)
(*                                                                          *)
(*  SPDX-License-Identifier: BSD-2-Clause                                   *)
(****************************************************************************)

open Ast
open Ast_compare
open Ast_util
module V = Extraction.SmtExp
module C = Extraction.SmtCtyp
module T = Extraction.SymOracle

let lint_width = 128
let lbits_width = 64

(** The solver, and the symbolic variables. *)
module Solver = struct
  open Smt_gen.Verified

  let opt_timeout = ref 5000

  let opt_trace = ref false

  let queries = ref 0

  let unknowns = ref 0

  (* The sort and name of each variable. Variables are never removed, so a
     term always has the same meaning. *)
  let vars : (sort * Smt_exp.smt_exp option) array ref = ref [||]

  let results : (V.exp, bool) Hashtbl.t = Hashtbl.create 1024

  let process = ref None

  let send (_, out_chan) str =
    if !opt_trace then prerr_endline str;
    output_string out_chan str;
    output_char out_chan '\n'

  let smt_sort = function Bool -> "Bool" | Bv n -> Printf.sprintf "(_ BitVec %d)" n | Sbv _ -> "Bits"

  let pp exp = Pretty_print_sail.Document.to_string (Smt_exp.pp_smt_exp exp)

  let declare p (sort, name) =
    match name with
    | Some name -> send p (Printf.sprintf "(declare-const %s %s)" (pp name) (smt_sort sort))
    | None -> ()

  let start () =
    match !process with
    | Some p -> p
    | None ->
        let p = Unix.open_process "z3 -in -smt2" in
        send p (Printf.sprintf "(set-option :timeout %d)" !opt_timeout);
        send p
          (Printf.sprintf "(declare-datatypes ((Bits 0)) (((Bits (len (_ BitVec %s)) (contents (_ BitVec %d))))))"
             (Z.to_string (V.required_width (Z.of_int lbits_width)))
             lbits_width
          );
        Array.iter (declare p) !vars;
        process := Some p;
        p

  let fresh v_sort =
    let sort = sort_of_v v_sort in
    let n = Array.length !vars in
    let name = Smt_exp.Var (Jib_util.name (mk_id ("v" ^ string_of_int n))) in
    let var = (sort, match sort with Bv 0 -> None | _ -> Some name) in
    vars := Array.append !vars [| var |];
    Option.iter (fun p -> declare p var) !process;
    V.Var (Z.of_int n, v_sort)

  let lower exp = snd (lower ~lbits:lbits_width !vars exp)

  let string_of_exp exp = match lower exp with Some exp -> pp exp | None -> "(empty)"

  (* Check whether a formula can be true. *)
  let check p exp =
    incr queries;
    send p "(push)";
    send p (Printf.sprintf "(assert %s)" (string_of_exp exp));
    send p "(check-sat)";
    flush (snd p);
    let result = input_line (fst p) in
    if !opt_trace then prerr_endline ("; " ^ result);
    match result with
    | "sat" -> `Sat
    | "unsat" -> `Unsat
    | "unknown" | "timeout" ->
        incr unknowns;
        `Unknown
    | err -> Reporting.unreachable Parse_ast.Unknown __POS__ ("Unexpected response from SMT solver: " ^ err)

  (* If the solver gives up we say that the formula isn't valid. The result is
     that we might explore paths which are impossible. *)
  let valid = function
    | V.Bool_lit b -> b
    | exp -> (
        match Hashtbl.find_opt results exp with
        | Some result -> result
        | None ->
            let p = start () in
            let result = check p (V.Not exp) = `Unsat in
            send p "(pop)";
            Hashtbl.add results exp result;
            result
      )

  (* The variables in a term, in order *)
  let variables exp =
    let rec go acc = function
      | V.Var (n, _) -> Util.IntSet.add (Z.to_int n) acc
      | V.Bool_lit _ | V.Bitvec_lit _ -> acc
      | V.Not e
      | V.Unop (_, e)
      | V.Extract (_, _, _, e)
      | V.ZeroExtend (_, _, e)
      | V.SignExtend (_, _, e)
      | V.Sbv_len e
      | V.Sbv_contents e ->
          go acc e
      | V.And (a, b)
      | V.Or (a, b)
      | V.Eq (a, b)
      | V.Binop (_, a, b)
      | V.Cmp (_, a, b)
      | V.Concat (a, b)
      | V.Sbv_mk (a, b) ->
          go (go acc a) b
      | V.Ite (a, b, c) -> go (go (go acc a) b) c
    in
    Util.IntSet.elements (go Util.IntSet.empty exp)

  (* Values for the variables that make a formula true. *)
  let model exp =
    let p = start () in
    let result =
      match check p exp with
      | `Sat ->
          variables exp
          |> List.filter_map (fun n ->
              let _, name = !vars.(n) in
              Option.map
                (fun name ->
                  send p (Printf.sprintf "(eval %s)" (pp name));
                  flush (snd p);
                  (pp name, input_line (fst p))
                )
                name
          )
          |> Option.some
      | _ -> None
    in
    send p "(pop)";
    result
end

(* These implement the assumptions made in SymOracle.v *)
module Oracle = struct
  let valid = Solver.valid
end

module Quotient (S : Extraction.SymOracle.SETOID) = struct
  type t = S.t

  let mk r = r

  let lift f x = f x
end

module Value = struct
  module D = Extraction.SymDomain.SymDomain (Oracle) (Quotient (T.Raw)) (Quotient (T.Cond))
  include D

  (* The representation of a value *)
  let alternatives (Extraction.Specif.Coq_exist raw : t) = raw

  let formula (Extraction.Specif.Coq_exist exp : cond) = exp

  (* [x], assuming that the boolean [c] is true *)
  let assuming_true c x = restrict (fst (test c)) x

  let leaf ctyp exp = of_raw [(V.Bool_lit true, Some (T.Leaf (ctyp, exp)))]

  let fresh ctyp = leaf ctyp (Solver.fresh (C.ctyp_sort ctyp))

  (* The type for integers without a known range *)
  let lint = C.CT_fint (Z.of_int lint_width)

  let signed n z = if Z.testbit z (n - 1) then Z.sub z (Z.shift_left Z.one n) else z

  let string_of_leaf ctyp exp =
    match (ctyp, exp) with
    | C.CT_constant z, _ -> Z.to_string z
    | C.CT_fint _, V.Bitvec_lit (n, b) -> Z.to_string (signed (Z.to_int n) b.Extraction.Definitions.bv_unsigned)
    | _, V.Bool_lit b -> string_of_bool b
    | _ -> Solver.string_of_exp exp

  let string_of_id_aux id = string_of_id (Id_aux (id, Parse_ast.Unknown))

  let rec string_of_structure = function
    | T.Leaf (ctyp, exp) -> string_of_leaf ctyp exp
    | T.Node (tag, xs) -> (
        let args () = Util.string_of_list ", " string_of_structure xs in
        match tag with
        | T.T_unit -> "()"
        | T.T_vector -> "[" ^ args () ^ "]"
        | T.T_list -> "[|" ^ args () ^ "|]"
        | T.T_tuple -> "(" ^ args () ^ ")"
        | T.T_ctor id -> string_of_id_aux id ^ "(" ^ args () ^ ")"
        | T.T_record fields ->
            "struct { "
            ^ Util.string_of_list ", "
                (fun (f, x) -> string_of_id_aux f ^ " = " ^ string_of_structure x)
                (List.combine fields xs)
            ^ " }"
        | T.T_ref id -> "ref " ^ string_of_id_aux id
        | T.T_member id -> string_of_id_aux id
        | T.T_string str -> "\"" ^ String.escaped str ^ "\""
        | T.T_real q -> Sail_lib.string_of_real (Util.Rational.from_rocq q.Extraction.Qcanon.this)
      )

  let string_of_alternative = function None -> "unknown" | Some x -> string_of_structure x

  let string_of_value (v : t) =
    match alternatives v with
    | [] -> "impossible"
    | [(V.Bool_lit true, x)] -> string_of_alternative x
    | alts -> Util.string_of_list " | " (fun (g, x) -> string_of_alternative x ^ " when " ^ Solver.string_of_exp g) alts

  let bitvector_of_bits bits = abst (V_bitvector (Extraction.Bit.Bits.to_bvn bits))

  let extern_target = "smt"

  (* Whether some of the alternatives for a value aren't represented *)
  let has_unknown (v : t) = List.exists (fun (_, x) -> x = None) (alternatives v)

  let default_order env =
    Option.value ~default:(Ord_aux (Ord_dec, Parse_ast.Unknown)) (Type_check.Env.get_default_order_opt env)

  let choice alternatives = List.fold_left join bot alternatives

  (* [n] conditions where exactly one is true, and an assumption needed for that *)
  let select n =
    let width = Z.of_int (Z.numbits (Z.of_int n)) in
    let var = Solver.fresh (V.SBitVec width) in
    let lit i = V.Bitvec_lit (width, { Extraction.Definitions.bv_unsigned = Z.of_int i }) in
    (List.init n (fun i -> leaf C.CT_bool (V.Eq (var, lit i))), leaf C.CT_bool (V.Cmp (V.Bvult, var, lit n)))

  (* An unknown integer in a range, with the assumptions needed for that *)
  let int_between lo hi =
    let width = 1 + max (Z.numbits (Z.abs lo)) (Z.numbits (Z.abs hi)) in
    let v = fresh (C.CT_fint (Z.of_int width)) in
    (v, [call "lteq" [vint lo; v]; call "lteq" [v; vint hi]])

  (* An unknown value of a type. Types which we can't represent become [top]. *)
  let rec unknown env typ : t * t list =
    let typ = Type_check.Env.expand_synonyms env typ in
    let all typs =
      let vs = List.map (unknown env) typs in
      (List.map fst vs, List.concat_map snd vs)
    in
    match Type_check.destruct_vector env typ with
    | Some (Nexp_aux (Nexp_constant n, _), elem) ->
        let vs, assumptions = all (List.init (Z.to_int n) (fun _ -> elem)) in
        (mk_vector vs, assumptions)
    | _ -> (
        match Type_check.destruct_bitvector env typ with
        | Some (Nexp_aux (Nexp_constant n, _)) -> (fresh (C.CT_fbits n), [])
        | _ -> (
            match Type_check.destruct_range env typ with
            | Some (_, _, Nexp_aux (Nexp_constant lo, _), Nexp_aux (Nexp_constant hi, _)) when Z.equal lo hi ->
                (vint lo, [])
            | Some (_, _, Nexp_aux (Nexp_constant lo, _), Nexp_aux (Nexp_constant hi, _)) -> int_between lo hi
            | _ -> (
                match typ with
                | Typ_aux (Typ_tuple typs, _) ->
                    let vs, assumptions = all typs in
                    (mk_tuple vs, assumptions)
                | Typ_aux (Typ_app (id, _), _) when string_of_id id = "atom_bool" -> (fresh C.CT_bool, [])
                | Typ_aux (Typ_id id, _) -> unknown_id env id
                | _ -> (top, [])
              )
          )
      )

  and unknown_id env id =
    let open Type_check in
    match string_of_id id with
    | "bool" -> (fresh C.CT_bool, [])
    | "unit" -> (mk_unit (), [])
    | "int" -> (fresh lint, [])
    | "nat" ->
        let v = fresh lint in
        (v, [call "lteq" [vint Z.zero; v]])
    | _ -> (
        let id_aux (Id_aux (id, _)) = id in
        match
          ( Option.map IdSet.elements (Bindings.find_opt id (Env.get_enums env)),
            Bindings.find_opt id (Env.get_records env),
            Bindings.find_opt id (Env.get_variants env)
          )
        with
        | Some members, _, _ ->
            let conds, assumption = select (List.length members) in
            (choice (List.map2 (fun m c -> assuming_true c (mk_member (id_aux m))) members conds), [assumption])
        | None, Some (_, fields), _ ->
            let fields = List.map (fun (typ, f) -> (id_aux f, unknown env typ)) fields in
            (mk_record (List.map (fun (f, (v, _)) -> (f, v)) fields), List.concat_map (fun (_, (_, a)) -> a) fields)
        | None, None, Some (_, ctors) ->
            let conds, assumption = select (List.length ctors) in
            let ctors = List.map (fun (Tu_aux (Tu_ty_id (typ, c), _)) -> (id_aux c, unknown env typ)) ctors in
            ( choice (List.map2 (fun (c, (v, _)) cond -> assuming_true cond (mk_ctor c [v])) ctors conds),
              assumption :: List.concat_map (fun (_, (_, a)) -> a) ctors
            )
        | None, None, None -> (top, [])
      )

  let undefined = unknown

  let initial_register = unknown

  let disj x y = vnot (conj (vnot x) (vnot y))

  (* Equality for enumerations *)
  let eq_member (x : t) y =
    if has_unknown x then top
    else (
      let members =
        List.filter_map (function _, Some (T.Node (T.T_member m, [])) -> Some m | _ -> None) (alternatives x)
        |> List.sort_uniq compare
      in
      if members = [] then top
      else (
        let is m v = is_node (T.T_member m) Z.zero v in
        List.fold_left (fun acc m -> disj acc (conj (is m x) (is m y))) (vbool false) members
      )
    )

  let unsupported = ref Util.StringSet.empty

  let concrete_int v =
    match alternatives v with [(V.Bool_lit true, Some (T.Leaf (C.CT_constant z, _)))] -> Some z | _ -> None

  (* The width to use for the result of a primitive when it can't be bounded using the types of the arguments *)
  let max_width p =
    match p.Extraction.SymPrims.sp_prim.Extraction.SmtGen.prim_ret with
    | C.ST_int -> Some (Z.of_int lint_width)
    | C.ST_bits -> Some (Z.of_int lbits_width)
    | C.ST_bool -> None

  let primop env name args =
    let open Partial_eval in
    let assuming assumptions value = Some { value; missing = None; assumptions } in
    let ok = assuming [] in
    let verified name args =
      match Extraction.SymPrims.find_sprim name with
      | Some p ->
          let max = max_width p in
          Some { value = prim_result max p args; missing = Some (prim_overflow max p args); assumptions = [] }
      | None -> None
    in
    let has_prefix prefix = String.starts_with ~prefix name in
    match (name, args) with
    | "not", [x] -> ok (vnot x)
    | "and_bool", [x; y] -> ok (conj x y)
    | "or_bool", [x; y] -> ok (disj x y)
    | "eq_unit", _ -> ok (vbool true)
    | "eq_anything", [x; y] -> ok (eq_member x y)
    | ("vector_access" | "vector_access_inc" | "bitvector_access" | "bitvector_access_inc"), [v; i] ->
        ok (get_elem (default_order env) v i)
    | ("vector_update" | "vector_update_inc"), [v; i; x] -> ok (set_elem (default_order env) v i x)
    | "append_64", _ -> verified "append" args
    | "eq_bit", _ -> verified "eq_bits" args
    | "undefined_bool", _ -> ok (fresh C.CT_bool)
    | "undefined_unit", _ -> ok (mk_unit ())
    (* An unknown element of a list. Used for [undefined] at enumeration types. *)
    | "internal_pick", [v] -> (
        match alternatives v with
        | [(V.Bool_lit true, Some (T.Node (T.T_list, (_ :: _ as xs))))] ->
            let conds, assumption = select (List.length xs) in
            assuming [assumption] (choice (List.mapi (fun i c -> assuming_true c (child (Z.of_int i) v)) conds))
        | _ -> ok top
      )
    | "undefined_bit", _ -> ok (fresh (C.CT_fbits Z.one))
    | "undefined_int", _ -> ok (fresh lint)
    | "undefined_nat", _ ->
        let v = fresh lint in
        assuming [call "lteq" [vint Z.zero; v]] v
    | "undefined_range", [lo; hi] ->
        let v, assumptions =
          match (concrete_int lo, concrete_int hi) with
          | Some lo, Some hi -> int_between lo hi
          | _ ->
              let v = fresh lint in
              (v, [call "lteq" [lo; v]; call "lteq" [v; hi]])
        in
        assuming assumptions v
    | "undefined_bitvector", [n] when Option.is_some (concrete_int n) ->
        ok (fresh (C.CT_fbits (Option.get (concrete_int n))))
    | _ when has_prefix "print" || has_prefix "prerr" -> ok (mk_unit ())
    | _ -> (
        match verified name args with
        | Some result -> Some result
        | None ->
            unsupported := Util.StringSet.add name !unsupported;
            ok top
      )

  let choose_branch ~path ~cond =
    let possible c = not (Solver.valid (Extraction.SmtOpt.opt (V.Not (formula (both path c))))) in
    let if_true, if_false = test cond in
    let choices =
      List.filter_map
        (fun (branch, c) -> if possible c then Some branch else None)
        Extraction.Monad.[(Take_true, if_true); (Take_false, if_false)]
    in
    let note =
      if has_unknown (restrict path cond) then Some "Might be impossible, as it depends on a value that isn't supported"
      else None
    in
    (choices, note)

  (* Remove guards which always hold when a path is taken *)
  let simplify_under path v =
    let implied g = Solver.valid (Extraction.SmtOpt.opt (V.Or (V.Not path, g))) in
    match alternatives v with [(g, x)] when implied g -> of_raw [(V.Bool_lit true, x)] | _ -> v
end

module Run = Partial_eval.Make (Value)

type outcome = { result : Value.t option; path : V.exp; notes : string list; finished : bool }

(** Follow every path, depth first. Paths that take more than [max_steps] steps are abandoned. *)
let explore ?(max_steps = 100000) gstate exp =
  let step = Run.step_paths ~inlining:false gstate in
  let outcome ~finished result p =
    let path = Value.formula (Run.path_condition p) in
    let result = Option.map (Value.simplify_under path) result in
    let notes = Run.notes p @ if finished then [] else ["Gave up, as the path is too long"] in
    { result; path; notes; finished }
  in
  let rec go outcomes = function
    | [] -> List.rev outcomes
    | (n, p) :: rest -> (
        match Run.is_finished p with
        | Some v -> go (outcome ~finished:true v.Run.Zinterp.R.this p :: outcomes) rest
        | None when n >= max_steps -> go (outcome ~finished:false None p :: outcomes) rest
        | None -> go outcomes (List.map (fun p -> (n + 1, p)) (step p) @ rest)
      )
  in
  go [] [(0, Run.from_exp_with_globals gstate exp)]

let unsupported_primitives () = Util.StringSet.elements !Value.unsupported

let print_outcome n { result; path; notes; _ } =
  Printf.printf "Path %d: %s\n" n
    (match result with Some v -> Value.string_of_value v | None -> "does not finish normally");
  ( match path with
  | V.Bool_lit true -> ()
  | _ -> (
      Printf.printf "  when %s\n" (Solver.string_of_exp path);
      match Solver.model path with
      | Some model -> Printf.printf "  e.g. %s\n" (Util.string_of_list ", " (fun (x, v) -> x ^ " = " ^ v) model)
      | None -> ()
    )
  );
  List.iter (fun note -> Printf.printf "  Note: %s\n" note) (List.sort_uniq compare notes)
