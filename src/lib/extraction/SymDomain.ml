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

module SymDomain =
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
 struct
  type t = Q.t

  (** val simp_sterm : sterm -> sterm **)

  let rec simp_sterm = function
  | Leaf l -> let (ct, e) = l in Leaf (ct, (opt e))
  | Node (g, cs) -> Node (g, (map simp_sterm cs))

  (** val simp_gterm : gterm -> gterm **)

  let simp_gterm a =
    ((opt (fst a)), (option_map simp_sterm (snd a)))

  (** val possible : gterm -> bool **)

  let possible a =
    match fst a with
    | Bool_lit b -> b
    | _ -> true

  (** val prune : Raw.raw -> Raw.raw **)

  let prune r =
    List0.filter possible (map simp_gterm r)

  (** val split_tops : Raw.raw -> exp option * Raw.raw **)

  let rec split_tops = function
  | [] -> (None, [])
  | a :: r0 ->
    let (g, s) = split_tops r0 in
    (match snd a with
     | Some _ -> (g, (a :: s))
     | None ->
       ((Some (match g with
               | Some h -> Or ((fst a), h)
               | None -> fst a)), s))

  (** val merge_tops : Raw.raw -> Raw.raw **)

  let merge_tops r =
    let (o, s) = split_tops r in
    (match o with
     | Some g -> (g, None) :: s
     | None -> s)

  (** val simp_raw : Raw.raw -> Raw.raw **)

  let simp_raw r =
    merge_tops (prune r)

  type op1 = { o1 : (Raw.raw -> Raw.raw) }

  (** val o1 : op1 -> Raw.raw -> Raw.raw **)

  let o1 o =
    o.o1

  (** val raw1 : op1 -> Raw.t -> Raw.t **)

  let raw1 o r =
    Coq_exist (simp_raw (o.o1 (let Coq_exist a = r in a)))

  (** val lift1 : op1 -> t -> t **)

  let lift1 o =
    Q.lift (fun r -> Q.mk (raw1 o r))

  type op2 = { o2 : (Raw.raw -> Raw.raw -> Raw.raw) }

  (** val o2 : op2 -> Raw.raw -> Raw.raw -> Raw.raw **)

  let o2 o =
    o.o2

  (** val raw2 : op2 -> Raw.t -> Raw.t -> Raw.t **)

  let raw2 o r s =
    Coq_exist
      (simp_raw (o.o2 (let Coq_exist a = r in a) (let Coq_exist a = s in a)))

  (** val lift2 : op2 -> t -> t -> t **)

  let lift2 o x y =
    Q.lift (fun r -> Q.lift (fun s -> Q.mk (raw2 o r s)) y) x

  (** val op_join : op2 **)

  let op_join =
    { o2 = app }

  (** val op_meet : op2 **)

  let op_meet =
    { o2 = (map2 gterm_meet) }

  (** val join : t -> t -> t **)

  let join =
    lift2 op_join

  (** val meet : t -> t -> t **)

  let meet =
    lift2 op_meet

  (** val of_raw : Raw.raw -> t **)

  let of_raw r =
    Q.mk (Coq_exist r)

  (** val top : t **)

  let top =
    of_raw (((Bool_lit true), None) :: [])

  (** val bot : t **)

  let bot =
    of_raw []

  (** val big_or : exp list -> exp **)

  let big_or es =
    fold_right (fun x x0 -> Or (x, x0)) (Bool_lit false) es

  (** val big_and : exp list -> exp **)

  let big_and es =
    fold_right (fun x x0 -> And (x, x0)) (Bool_lit true) es

  (** val gterm_has : gterm -> gterm -> exp **)

  let gterm_has a b =
    match snd a with
    | Some x ->
      (match snd b with
       | Some y -> And ((fst b), (unify x y))
       | None -> fst b)
    | None -> (match snd b with
               | Some _ -> Bool_lit false
               | None -> fst b)

  (** val gterm_incl : Raw.raw -> gterm -> exp **)

  let gterm_incl s a =
    Or ((Not (fst a)), (big_or (map (gterm_has a) s)))

  (** val incl : Raw.raw -> Raw.raw -> exp **)

  let incl r s =
    big_and (map (gterm_incl s) r)

  (** val rleb : Raw.t -> Raw.t -> bool **)

  let rleb r s =
    O.valid (opt (incl (let Coq_exist a = r in a) (let Coq_exist a = s in a)))

  (** val leb : t -> t -> bool **)

  let leb x y =
    Q.lift (fun r -> Q.lift (fun s -> rleb r s) y) x

  type outcome =
  | Unknown
  | Nothing
  | Is of dval

  (** val outcome_rect : 'a1 -> 'a1 -> (dval -> 'a1) -> outcome -> 'a1 **)

  let outcome_rect unknown0 nothing is = function
  | Unknown -> unknown0
  | Nothing -> nothing
  | Is d -> is d

  (** val outcome_rec : 'a1 -> 'a1 -> (dval -> 'a1) -> outcome -> 'a1 **)

  let outcome_rec unknown0 nothing is = function
  | Unknown -> unknown0
  | Nothing -> nothing
  | Is d -> is d

  (** val guard : exp -> gterm -> gterm **)

  let guard g a =
    ((And (g, (fst a))), (snd a))

  (** val unknown : gterm **)

  let unknown =
    ((Bool_lit true), None)

  type fn1 = { f_sym : (sterm -> gterm); f_sem : (dval -> outcome) }

  (** val f_sym : fn1 -> sterm -> gterm **)

  let f_sym f =
    f.f_sym

  (** val f_sem : fn1 -> dval -> outcome **)

  let f_sem f =
    f.f_sem

  (** val sem1 : fn1 -> result -> outcome **)

  let sem1 f = function
  | Some d -> f.f_sem d
  | None -> Unknown

  (** val gterm1 : fn1 -> gterm -> gterm **)

  let gterm1 f a =
    match snd a with
    | Some x -> guard (fst a) (f.f_sym x)
    | None -> a

  (** val op_fn1 : fn1 -> op1 **)

  let op_fn1 f =
    { o1 = (map (gterm1 f)) }

  (** val apply1 : fn1 -> t -> t **)

  let apply1 f =
    lift1 (op_fn1 f)

  type fn2 = { h_sym : (sterm -> sterm -> gterm);
               h_sem : (dval -> dval -> outcome) }

  (** val h_sym : fn2 -> sterm -> sterm -> gterm **)

  let h_sym f =
    f.h_sym

  (** val h_sem : fn2 -> dval -> dval -> outcome **)

  let h_sem f =
    f.h_sem

  (** val sem2 : fn2 -> result -> result -> outcome **)

  let sem2 f a b =
    match a with
    | Some d -> (match b with
                 | Some e -> f.h_sem d e
                 | None -> Unknown)
    | None -> Unknown

  (** val gterm2 : fn2 -> gterm -> gterm -> gterm **)

  let gterm2 f a b =
    guard (And ((fst a), (fst b)))
      (match snd a with
       | Some x -> (match snd b with
                    | Some y -> f.h_sym x y
                    | None -> unknown)
       | None -> unknown)

  (** val op_fn2 : fn2 -> op2 **)

  let op_fn2 f =
    { o2 = (map2 (gterm2 f)) }

  (** val apply2 : fn2 -> t -> t -> t **)

  let apply2 f =
    lift2 (op_fn2 f)

  (** val fn_cons : fn2 **)

  let fn_cons =
    { h_sym = (fun x y ->
      match y with
      | Leaf _ -> unknown
      | Node (g, cs) -> ((Bool_lit true), (Some (Node (g, (x :: cs))))));
      h_sem = (fun d e ->
      match e with
      | Leaf _ -> Unknown
      | Node (g, ds) -> Is (Node (g, (d :: ds)))) }

  (** val node : tag -> t list -> t **)

  let node g xs =
    fold_right (apply2 fn_cons)
      (of_raw (((Bool_lit true), (Some (Node (g, [])))) :: [])) xs

  (** val tuple : t list -> t **)

  let tuple xs =
    node T_tuple xs

  type tmpl = (Big_int_Z.big_int list, bool) sum tree

  (** val lookup_path :
      Big_int_Z.big_int list -> 'a1 tree -> 'a1 tree option **)

  let rec lookup_path p x =
    match p with
    | [] -> Some x
    | i :: p0 ->
      (match x with
       | Leaf _ -> None
       | Node (_, cs) ->
         (match nth_error cs i with
          | Some c -> lookup_path p0 c
          | None -> None))

  (** val inst : (bool -> 'a1) -> 'a1 tree -> tmpl -> 'a1 tree option **)

  let rec inst lit0 x = function
  | Leaf l ->
    (match l with
     | Coq_inl p -> lookup_path p x
     | Coq_inr b -> Some (Leaf (lit0 b)))
  | Node (g, ms) ->
    option_map (fun x0 -> Node (g, x0)) (option_all (map (inst lit0 x) ms))

  (** val sym_lit : bool -> ctyp * exp **)

  let sym_lit b =
    (CT_bool, (Bool_lit b))

  (** val sem_lit : bool -> ctyp * sval **)

  let sem_lit b =
    (CT_bool, (Bool b))

  (** val shape : (ctyp * 'a1) tree -> ctyp tree **)

  let rec shape = function
  | Leaf l -> let (ct, _) = l in Leaf ct
  | Node (g, cs) -> Node (g, (map shape cs))

  (** val fn_shape : (ctyp tree -> tmpl option) -> fn1 **)

  let fn_shape f =
    { f_sym = (fun x ->
      match f (shape x) with
      | Some m ->
        (match inst sym_lit x m with
         | Some y -> ((Bool_lit true), (Some y))
         | None -> unknown)
      | None -> unknown); f_sem = (fun d ->
      match f (shape d) with
      | Some m ->
        (match inst sem_lit d m with
         | Some e -> Is e
         | None -> Unknown)
      | None -> Unknown) }

  (** val fn_if : (ctyp tree -> bool) -> fn1 -> fn1 -> fn1 **)

  let fn_if c f g =
    { f_sym = (fun x -> if c (shape x) then f.f_sym x else g.f_sym x);
      f_sem = (fun d -> if c (shape d) then f.f_sem d else g.f_sem d) }

  (** val args : 'a1 tree -> 'a1 list option **)

  let args = function
  | Leaf _ -> None
  | Node (g, cs) ->
    (match g with
     | T_tuple ->
       option_all
         (map (fun c -> match c with
                        | Leaf l -> Some l
                        | Node (_, _) -> None)
           cs)
     | _ -> None)

  type prog = { p_run : (ctyp list -> ((exp * ctyp) * exp) option) }

  (** val p_run : prog -> ctyp list -> ((exp * ctyp) * exp) option **)

  let p_run p =
    p.p_run

  (** val prog_sem : prog -> (ctyp * sval) list -> outcome **)

  let prog_sem p ks =
    match p.p_run (map fst ks) with
    | Some p0 ->
      let (p1, e) = p0 in
      let (k, rt) = p1 in
      (match eval (list_env (map snd ks)) k with
       | Some s0 ->
         (match s0 with
          | Bool b ->
            if b
            then (match eval (list_env (map snd ks)) e with
                  | Some s -> Is (Leaf (rt, s))
                  | None -> Nothing)
            else Nothing
          | _ -> Nothing)
       | None -> Nothing)
    | None -> Unknown

  (** val arg_terms : (ctyp * exp) list -> (sort * exp) list **)

  let arg_terms ls =
    map (fun l -> ((ctyp_sort (fst l)), (snd l))) ls

  (** val fn_prog_sym : prog -> sterm -> gterm **)

  let fn_prog_sym p x =
    match args x with
    | Some ls ->
      (match p.p_run (map fst ls) with
       | Some p0 ->
         let (p1, e) = p0 in
         let (k, rt) = p1 in
         ((subst (arg_terms ls) k), (Some (Leaf (rt,
         (subst (arg_terms ls) e)))))
       | None -> unknown)
    | None -> unknown

  (** val fn_prog : prog -> fn1 **)

  let fn_prog p =
    { f_sym = (fn_prog_sym p); f_sem = (fun d ->
      match args d with
      | Some ks -> prog_sem p ks
      | None -> Unknown) }

  (** val insert_field :
      id_aux -> 'a1 -> (id_aux * 'a1) list -> (id_aux * 'a1) list **)

  let rec insert_field k x = function
  | [] -> (k, x) :: []
  | p :: fs0 ->
    let (k', y) = p in
    (match Aux.compare k k' with
     | Datatypes.Eq -> (k, x) :: fs0
     | Lt -> (k, x) :: ((k', y) :: fs0)
     | Gt -> (k', y) :: (insert_field k x fs0))

  (** val sort_fields : (id_aux * 'a1) list -> (id_aux * 'a1) list **)

  let sort_fields fs =
    fold_left (fun acc pat0 -> let (k, x) = pat0 in insert_field k x acc) fs
      []

  (** val abst_sterm : value -> sterm **)

  let rec abst_sterm = function
  | V_bitvector b ->
    Leaf ((CT_fbits b.bvn_n), (Bitvec_lit (b.bvn_n, b.bvn_val)))
  | V_vector vs -> Node (T_vector, (map abst_sterm vs))
  | V_list vs -> Node (T_list, (map abst_sterm vs))
  | V_int i ->
    Leaf ((CT_constant i), (Bitvec_lit ((signed_width i),
      (coq_Z_to_bv (signed_width i) i))))
  | V_real q -> Node ((T_real (coq_Q2Qc q)), [])
  | V_bool b -> Leaf (CT_bool, (Bool_lit b))
  | V_tuple vs -> Node (T_tuple, (map abst_sterm vs))
  | V_unit -> Node (T_unit, [])
  | V_string s -> Node ((T_string s), [])
  | V_ref r -> Node ((T_ref (Aux.unwrap r)), [])
  | V_member m -> Node ((T_member (Aux.unwrap m)), [])
  | V_ctor (c, vs) -> Node ((T_ctor (Aux.unwrap c)), (map abst_sterm vs))
  | V_record fs ->
    let fs0 =
      sort_fields
        (map (fun f -> ((Aux.unwrap (fst f)), (abst_sterm (snd f)))) fs)
    in
    Node ((T_record (map fst fs0)), (map snd fs0))

  (** val abst : AstValue.t -> t **)

  let abst v =
    of_raw (((Bool_lit true), (Some (abst_sterm v))) :: [])

  (** val no_overflow : exp list -> exp **)

  let no_overflow cs =
    fold_right (fun c a -> And ((Not c), a)) (Bool_lit true) cs

  (** val vars_from : Big_int_Z.big_int -> ctyp list -> exp list **)

  let rec vars_from n = function
  | [] -> []
  | ct :: cts0 ->
    (Var (n, (ctyp_sort ct))) :: (vars_from (Big_int_Z.succ_big_int n) cts0)

  (** val vars : ctyp list -> exp list **)

  let vars =
    vars_from Big_int_Z.zero_big_int

  (** val run :
      Big_int_Z.big_int option -> sprim -> ctyp list -> ((ctyp * exp) * exp
      list) option **)

  let run max0 p cts =
    match choose_type max0 p cts with
    | Some p0 ->
      let (rt, chk) = p0 in
      (match p.sp_gen chk cts rt (vars cts) with
       | Ok a -> let (e, cs) = a in Some ((rt, e), cs)
       | Error _ -> None)
    | None -> None

  (** val prog_result : Big_int_Z.big_int option -> sprim -> prog **)

  let prog_result max0 p =
    { p_run = (fun cts ->
      match run max0 p cts with
      | Some p0 ->
        let (p1, cs) = p0 in
        let (rt, e) = p1 in Some (((no_overflow cs), rt), e)
      | None -> None) }

  (** val prog_overflow : Big_int_Z.big_int option -> sprim -> prog **)

  let prog_overflow max0 p =
    { p_run = (fun cts ->
      match run max0 p cts with
      | Some p0 ->
        let (_, cs) = p0 in
        Some (((Bool_lit true), CT_bool), (Not (no_overflow cs)))
      | None -> None) }

  (** val prim_result : Big_int_Z.big_int option -> sprim -> t list -> t **)

  let prim_result max0 p xs =
    apply1 (fn_prog (prog_result max0 p)) (tuple xs)

  (** val prim_overflow : Big_int_Z.big_int option -> sprim -> t list -> t **)

  let prim_overflow max0 p xs =
    apply1 (fn_prog (prog_overflow max0 p)) (tuple xs)

  (** val fn_named : string -> fn1 **)

  let fn_named name =
    match find_sprim name with
    | Some p -> fn_prog (prog_result None p)
    | None -> fn_shape (fun _ -> None)

  (** val call : string -> t list -> t **)

  let call name xs =
    apply1 (fn_named name) (tuple xs)

  (** val vbool : bool -> t **)

  let vbool b =
    abst (V_bool b)

  (** val vint : Big_int_Z.big_int -> t **)

  let vint z =
    abst (V_int z)

  (** val prog_not : prog **)

  let prog_not =
    { p_run = (fun cts ->
      match cts with
      | [] -> None
      | c :: l ->
        (match c with
         | CT_bool ->
           (match l with
            | [] ->
              Some (((Bool_lit true), CT_bool), (Not (Var
                (Big_int_Z.zero_big_int, SBool))))
            | _ :: _ -> None)
         | _ -> None)) }

  (** val vnot : t -> t **)

  let vnot x =
    apply1 (fn_prog prog_not) (tuple (x :: []))

  type cond = C.t

  (** val mk_cond : exp -> cond **)

  let mk_cond e =
    C.mk (Coq_exist (opt e))

  (** val always : cond **)

  let always =
    mk_cond (Bool_lit true)

  (** val connect_raw : (exp -> exp -> exp) -> Cond.t -> Cond.t -> cond **)

  let connect_raw f p q =
    mk_cond (f (let Coq_exist a = p in a) (let Coq_exist a = q in a))

  (** val connect : (exp -> exp -> exp) -> cond -> cond -> cond **)

  let connect f p q =
    C.lift (fun p0 -> C.lift (connect_raw f p0) q) p

  (** val both : cond -> cond -> cond **)

  let both =
    connect (fun x x0 -> And (x, x0))

  (** val either : cond -> cond -> cond **)

  let either =
    connect (fun x x0 -> Or (x, x0))

  (** val gterm_may_be : bool -> gterm -> exp **)

  let gterm_may_be b a =
    match snd a with
    | Some s ->
      (match s with
       | Leaf l ->
         let (c, e) = l in
         (match c with
          | CT_bool -> And ((fst a), (if b then e else Not e))
          | _ -> Bool_lit false)
       | Node (_, _) -> Bool_lit false)
    | None -> fst a

  (** val raw_may_be : bool -> Raw.t -> cond **)

  let raw_may_be b r =
    mk_cond (big_or (map (gterm_may_be b) (let Coq_exist a = r in a)))

  (** val may_be : bool -> t -> cond **)

  let may_be b =
    Q.lift (raw_may_be b)

  (** val test : t -> cond * cond **)

  let test v =
    ((may_be true v), (may_be false v))

  (** val op_guard : Cond.t -> op1 **)

  let op_guard p =
    { o1 = (map (guard (let Coq_exist a = p in a))) }

  (** val restrict : cond -> t -> t **)

  let restrict p x =
    C.lift (fun p0 -> lift1 (op_guard p0) x) p

  (** val join_on : cond -> t -> cond -> t -> t **)

  let join_on p x q y =
    join (restrict p x) (restrict q y)

  type env = SmtExp.env

  (** val is_unit : t -> bool **)

  let is_unit v =
    leb v (abst V_unit)

  (** val is_true : t -> bool **)

  let is_true v =
    leb v (vbool true)

  (** val is_false : t -> bool **)

  let is_false v =
    leb v (vbool false)

  (** val conj : t -> t -> t **)

  let conj x y =
    let (p, q) = test x in join_on p y q (vbool false)

  (** val of_lit : lit -> t **)

  let of_lit l =
    abst (value_of_lit l)

  (** val mk_unit : unit -> t **)

  let mk_unit _ =
    node T_unit []

  (** val mk_list : t list -> t **)

  let mk_list =
    node T_list

  (** val mk_tuple : t list -> t **)

  let mk_tuple =
    node T_tuple

  (** val mk_vector : t list -> t **)

  let mk_vector =
    node T_vector

  (** val mk_ref : id_aux -> t **)

  let mk_ref r =
    node (T_ref r) []

  (** val mk_member : id_aux -> t **)

  let mk_member m =
    node (T_member m) []

  (** val mk_ctor : id_aux -> t list -> t **)

  let mk_ctor c =
    node (T_ctor c)

  (** val mk_bitvector : t list -> t **)

  let mk_bitvector = function
  | [] -> abst (V_bitvector (zeros Big_int_Z.zero_big_int))
  | x :: xs0 ->
    fold_left (fun acc x0 -> call "append" (acc :: (x0 :: []))) xs0 x

  (** val kids : Big_int_Z.big_int list -> Big_int_Z.big_int -> tmpl list **)

  let kids base n =
    map (fun i -> Leaf (Coq_inl (app base (i :: []))))
      (seq Big_int_Z.zero_big_int n)

  (** val at_path : Big_int_Z.big_int list -> tmpl **)

  let at_path p =
    Leaf (Coq_inl p)

  (** val const_bool : bool -> tmpl **)

  let const_bool b =
    Leaf (Coq_inr b)

  (** val matches : tag -> Big_int_Z.big_int -> ctyp tree -> bool **)

  let matches g n = function
  | Leaf _ -> false
  | Node (h, cs) ->
    (&&) (bool_decide (decide_rel tag_eq_dec g h))
      (Nat.eqb (Datatypes.length cs) n)

  (** val child : Big_int_Z.big_int -> t -> t **)

  let child i x =
    apply1 (fn_shape (fun _ -> Some (at_path (i :: [])))) x

  (** val is_node : tag -> Big_int_Z.big_int -> t -> t **)

  let is_node g n x =
    apply1 (fn_shape (fun s -> Some (const_bool (matches g n s)))) x

  (** val cons : t -> t -> t **)

  let cons h tl0 =
    apply1
      (fn_shape (fun s ->
        match s with
        | Leaf _ -> None
        | Node (g, cs0) ->
          (match g with
           | T_tuple ->
             (match cs0 with
              | [] -> None
              | _ :: l ->
                (match l with
                 | [] -> None
                 | t0 :: l0 ->
                   (match t0 with
                    | Leaf _ -> None
                    | Node (g0, cs) ->
                      (match g0 with
                       | T_list ->
                         (match l0 with
                          | [] ->
                            Some (Node (T_list,
                              ((at_path (Big_int_Z.zero_big_int :: [])) :: 
                              (kids ((Big_int_Z.succ_big_int
                                Big_int_Z.zero_big_int) :: [])
                                (Datatypes.length cs)))))
                          | _ :: _ -> None)
                       | _ -> None))))
           | _ -> None)))
      (tuple (h :: (tl0 :: [])))

  (** val is_cons : t -> t **)

  let is_cons x =
    apply1
      (fn_shape (fun s ->
        match s with
        | Leaf _ -> None
        | Node (g, cs) ->
          (match g with
           | T_list ->
             Some
               (const_bool
                 (negb (Nat.eqb (Datatypes.length cs) Big_int_Z.zero_big_int)))
           | _ -> None)))
      x

  (** val tail : t -> t **)

  let tail x =
    apply1
      (fn_shape (fun s ->
        match s with
        | Leaf _ -> None
        | Node (g, cs0) ->
          (match g with
           | T_list ->
             (match cs0 with
              | [] -> None
              | _ :: cs ->
                Some (Node (T_list,
                  (tl
                    (kids [] (Big_int_Z.succ_big_int (Datatypes.length cs)))))))
           | _ -> None)))
      x

  (** val field_index : id_aux -> id_aux list -> Big_int_Z.big_int option **)

  let field_index f fs =
    option_map fst
      (List_misc.Coq_list.list_find (decide_rel Aux.eq_eqdec f) fs)

  (** val lookup_field : t -> id_aux -> t **)

  let lookup_field r f =
    apply1
      (fn_shape (fun s ->
        match s with
        | Leaf _ -> None
        | Node (g, _) ->
          (match g with
           | T_record fs ->
             option_map (fun i -> at_path (i :: [])) (field_index f fs)
           | _ -> None)))
      r

  (** val set_field : t -> id_aux -> t -> t **)

  let set_field r f v =
    apply1
      (fn_shape (fun s ->
        match s with
        | Leaf _ -> None
        | Node (g, cs0) ->
          (match g with
           | T_tuple ->
             (match cs0 with
              | [] -> None
              | t0 :: l ->
                (match t0 with
                 | Leaf _ -> None
                 | Node (g0, cs) ->
                   (match g0 with
                    | T_record fs ->
                      (match l with
                       | [] -> None
                       | _ :: l0 ->
                         (match l0 with
                          | [] ->
                            option_map (fun i -> Node ((T_record fs),
                              (insert List_basics.Coq_list.list_insert i
                                (at_path ((Big_int_Z.succ_big_int
                                  Big_int_Z.zero_big_int) :: []))
                                (kids (Big_int_Z.zero_big_int :: [])
                                  (Datatypes.length cs)))))
                              (field_index f fs)
                          | _ :: _ -> None))
                    | _ -> None)))
           | _ -> None)))
      (tuple (r :: (v :: [])))

  (** val mk_record : (id_aux * t) list -> t **)

  let mk_record fs =
    let fs0 = sort_fields fs in node (T_record (map fst fs0)) (map snd fs0)

  (** val update_record : t -> (id_aux * t) list -> t option **)

  let update_record r fs =
    Some
      (fold_left (fun r0 pat0 -> let (f, v) = pat0 in set_field r0 f v) fs r)

  (** val is_inc : order -> bool **)

  let is_inc = function
  | Ord_aux (o, _) -> (match o with
                       | Ord_inc -> true
                       | Ord_dec -> false)

  (** val named : order -> string -> string **)

  let named ord name =
    if is_inc ord then (^) name "_inc" else name

  (** val position :
      order -> Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int
      option **)

  let position ord len i =
    if (&&) (Z.leb Big_int_Z.zero_big_int i) (Z.ltb i (Z.of_nat len))
    then Some
           (if is_inc ord
            then Z.to_nat i
            else sub
                   (sub len (Big_int_Z.succ_big_int Big_int_Z.zero_big_int))
                   (Z.to_nat i))
    else None

  (** val generic_vector : ctyp tree -> bool **)

  let generic_vector = function
  | Leaf _ -> false
  | Node (g, cs) ->
    (match g with
     | T_tuple ->
       (match cs with
        | [] -> false
        | t0 :: _ ->
          (match t0 with
           | Leaf _ -> false
           | Node (g0, _) -> (match g0 with
                              | T_vector -> true
                              | _ -> false)))
     | _ -> false)

  (** val get_elem : order -> t -> t -> t **)

  let get_elem ord v i =
    apply1
      (fn_if generic_vector
        (fn_shape (fun s ->
          match s with
          | Leaf _ -> None
          | Node (g, cs0) ->
            (match g with
             | T_tuple ->
               (match cs0 with
                | [] -> None
                | t0 :: l ->
                  (match t0 with
                   | Leaf _ -> None
                   | Node (g0, cs) ->
                     (match g0 with
                      | T_vector ->
                        (match l with
                         | [] -> None
                         | t1 :: l0 ->
                           (match t1 with
                            | Leaf l1 ->
                              (match l1 with
                               | CT_constant i0 ->
                                 (match l0 with
                                  | [] ->
                                    option_map (fun i1 ->
                                      at_path
                                        (Big_int_Z.zero_big_int :: (i1 :: [])))
                                      (position ord (Datatypes.length cs) i0)
                                  | _ :: _ -> None)
                               | _ -> None)
                            | Node (_, _) -> None))
                      | _ -> None)))
             | _ -> None)))
        (fn_named (named ord "vector_access")))
      (tuple (v :: (i :: [])))

  (** val set_elem : order -> t -> t -> t -> t **)

  let set_elem ord v i x =
    apply1
      (fn_if generic_vector
        (fn_shape (fun s ->
          match s with
          | Leaf _ -> None
          | Node (g, cs0) ->
            (match g with
             | T_tuple ->
               (match cs0 with
                | [] -> None
                | t0 :: l ->
                  (match t0 with
                   | Leaf _ -> None
                   | Node (g0, cs) ->
                     (match g0 with
                      | T_vector ->
                        (match l with
                         | [] -> None
                         | t1 :: l0 ->
                           (match t1 with
                            | Leaf l1 ->
                              (match l1 with
                               | CT_constant i0 ->
                                 (match l0 with
                                  | [] -> None
                                  | _ :: l2 ->
                                    (match l2 with
                                     | [] ->
                                       option_map (fun i1 -> Node (T_vector,
                                         (insert
                                           List_basics.Coq_list.list_insert
                                           i1
                                           (at_path ((Big_int_Z.succ_big_int
                                             (Big_int_Z.succ_big_int
                                             Big_int_Z.zero_big_int)) :: []))
                                           (kids
                                             (Big_int_Z.zero_big_int :: [])
                                             (Datatypes.length cs)))))
                                         (position ord (Datatypes.length cs)
                                           i0)
                                     | _ :: _ -> None))
                               | _ -> None)
                            | Node (_, _) -> None))
                      | _ -> None)))
             | _ -> None)))
        (fn_named (named ord "vector_update")))
      (tuple (v :: (i :: (x :: []))))

  (** val vector_length : t -> t **)

  let vector_length v =
    apply1 (fn_named "length") (tuple (v :: []))

  (** val read_place : order -> t place -> t -> t **)

  let rec read_place ord p v =
    match p with
    | PL_vector (p0, i) -> get_elem ord (read_place ord p0 v) i
    | PL_vector_range (p0, n, m) ->
      call (named ord "vector_subrange")
        ((read_place ord p0 v) :: (n :: (m :: [])))
    | PL_field (p0, f) -> lookup_field (read_place ord p0 v) (Aux.unwrap f)
    | _ -> v

  (** val update_place : order -> t place -> t -> t -> t **)

  let rec update_place ord p x v =
    match p with
    | PL_vector (p0, i) ->
      update_place ord p0 (set_elem ord (read_place ord p0 v) i x) v
    | PL_vector_range (p0, n, m) ->
      update_place ord p0
        (call (named ord "vector_update_subrange")
          ((read_place ord p0 v) :: (n :: (m :: (x :: [])))))
        v
    | PL_field (p0, f) ->
      update_place ord p0 (set_field (read_place ord p0 v) (Aux.unwrap f) x) v
    | _ -> x

  (** val bits_at : t -> Big_int_Z.big_int -> Big_int_Z.big_int -> t **)

  let bits_at v lo len =
    call "slice"
      (v :: ((vint (Z.of_nat lo)) :: ((vint (Z.of_nat len)) :: [])))

  (** val total_split :
      Types.vector_concat_split list -> Big_int_Z.big_int option **)

  let total_split ss =
    fold_right (fun s acc ->
      match s with
      | Types.No_split -> None
      | Types.Split n ->
        (match acc with
         | Some m -> Some (add n m)
         | None -> None))
      (Some Big_int_Z.zero_big_int) ss

  (** val destructure_assignment :
      t destructure -> t -> (t place * t) list **)

  let rec destructure_assignment d v =
    match d with
    | DL_tuple ds ->
      let rec go ds0 i =
        match ds0 with
        | [] -> []
        | d0 :: ds1 ->
          app (destructure_assignment d0 (child i v))
            (go ds1 (Big_int_Z.succ_big_int i))
      in go ds Big_int_Z.zero_big_int
    | DL_vector_concat ds ->
      let total = total_split (map fst ds) in
      let rec go ds0 hi =
        match ds0 with
        | [] -> []
        | p :: ds1 ->
          let (v0, d0) = p in
          (match v0 with
           | Types.No_split -> app (destructure_assignment d0 top) (go ds1 hi)
           | Types.Split n ->
             app
               (destructure_assignment d0
                 (match total with
                  | Some _ -> bits_at v (sub hi n) n
                  | None -> top))
               (go ds1 (sub hi n)))
      in go ds (match total with
                | Some n -> n
                | None -> Big_int_Z.zero_big_int)
    | DL_place p -> (p, v) :: []

  (** val ref_of : gterm -> id_aux option **)

  let ref_of a =
    match snd a with
    | Some s ->
      (match s with
       | Leaf _ -> None
       | Node (g, cs) ->
         (match g with
          | T_ref r -> (match cs with
                        | [] -> Some r
                        | _ :: _ -> None)
          | _ -> None))
    | None -> None

  (** val only_ref : Raw.t -> id_aux -> bool **)

  let only_ref x r =
    rleb x (Coq_exist (((Bool_lit true), (Some (Node ((T_ref r),
      [])))) :: []))

  (** val raw_ref : Raw.t -> id_aux option **)

  let raw_ref x =
    if rleb x (Coq_exist [])
    then None
    else find (only_ref x)
           (omap (Obj.magic (fun _ _ -> Coq_list.list_omap)) ref_of
             (let Coq_exist a = Obj.magic x in a))

  (** val concrete_ref : t -> id_aux option **)

  let concrete_ref =
    Q.lift raw_ref

  (** val place_root : t place -> id option **)

  let rec place_root = function
  | PL_id (id0, _) -> Some id0
  | PL_register r ->
    option_map (fun r0 -> Id_aux (r0, Parse_ast.Unknown)) (concrete_ref r)
  | PL_vector (p0, _) -> place_root p0
  | PL_vector_range (p0, _, _) -> place_root p0
  | PL_field (p0, _) -> place_root p0

  (** val complete : t binding -> t **)

  let complete = function
  | Complete v -> v
  | Partial n ->
    let Non_empty (part, parts) = n in
    let parts0 = part :: parts in
    let hi =
      fold_left (fun hi pat0 ->
        let (y, m) = pat0 in let (_, n0) = y in Z.max hi (Z.max n0 m)) parts0
        Big_int_Z.zero_big_int
    in
    fold_left (fun acc pat0 ->
      let (y, m) = pat0 in
      let (v, n0) = y in
      call "vector_update_subrange"
        (acc :: ((vint (Z.max n0 m)) :: ((vint (Z.min n0 m)) :: (v :: [])))))
      parts0 (call "zeros" ((vint (Z.add hi Big_int_Z.unit_big_int)) :: []))

  module Matching =
   functor (Tannot:S) ->
   struct
    type bindings = t binding IdMap.t

    (** val no_bindings : bindings **)

    let no_bindings =
      empty_bindings

    (** val match_parts :
        (Tannot.t pat -> t -> t * bindings) -> (Big_int_Z.big_int -> t) ->
        Tannot.t pat list -> t * bindings **)

    let match_parts f part ps =
      let (p, _) =
        fold_left (fun pat0 p ->
          let (y, i) = pat0 in
          let (c, _UU03b2_) = y in
          let (c', _UU03b2_') = f p (part i) in
          (((conj c c'), (merge_bindings _UU03b2_ _UU03b2_')),
          (Big_int_Z.succ_big_int i))) ps (((vbool true), no_bindings),
          Big_int_Z.zero_big_int)
      in
      p

    (** val match_node :
        (Tannot.t pat -> t -> t * bindings) -> tag -> t -> Tannot.t pat list
        -> t * bindings **)

    let match_node f g v ps =
      let c = is_node g (Datatypes.length ps) v in
      let v0 = restrict (fst (test c)) v in
      let (c', _UU03b2_) = match_parts f (fun i -> child i v0) ps in
      ((conj c c'), _UU03b2_)

    (** val match_lit : lit -> t -> t **)

    let match_lit l v =
      let L_aux (aux, _) = l in
      (match aux with
       | L_unit -> is_node T_unit Big_int_Z.zero_big_int v
       | L_true -> v
       | L_false -> vnot v
       | L_num n -> call "eq_int" (v :: ((vint n) :: []))
       | L_string s -> is_node (T_string s) Big_int_Z.zero_big_int v
       | L_real r -> is_node (T_real (coq_Q2Qc r)) Big_int_Z.zero_big_int v
       | _ -> call "eq_bits" (v :: ((of_lit l) :: [])))

    (** val split_of : Tannot.t pat -> Types.vector_concat_split **)

    let split_of = function
    | P_aux (_, annot) -> Tannot.get_split (snd annot)

    (** val offsets :
        Big_int_Z.big_int list -> (Big_int_Z.big_int * Big_int_Z.big_int) list **)

    let rec offsets = function
    | [] -> []
    | n :: ns0 ->
      ((fold_right Nat.add Big_int_Z.zero_big_int ns0), n) :: (offsets ns0)

    (** val split_lengths :
        Tannot.t pat list -> Big_int_Z.big_int list option **)

    let split_lengths ps =
      option_all
        (map (fun p ->
          match split_of p with
          | Types.No_split -> None
          | Types.Split n -> Some n) ps)

    (** val vector_elem : t -> Big_int_Z.big_int -> Big_int_Z.big_int -> t **)

    let vector_elem v n i =
      apply1
        (fn_if generic_vector
          (fn_shape (fun _ -> Some
            (at_path (Big_int_Z.zero_big_int :: (i :: [])))))
          (fn_named "slice"))
        (tuple
          (v :: ((vint
                   (Z.of_nat
                     (sub
                       (sub n (Big_int_Z.succ_big_int Big_int_Z.zero_big_int))
                       i))) :: ((vint Big_int_Z.unit_big_int) :: []))))

    (** val match_value : Tannot.t pat -> t -> t * bindings **)

    let rec match_value p v =
      let P_aux (aux, annot) = p in
      (match aux with
       | P_lit l -> ((match_lit l v), no_bindings)
       | P_wild -> ((vbool true), no_bindings)
       | P_as (p0, id0) ->
         let (c, _UU03b2_) = match_value p0 v in
         (c, (IdMap.add id0 (Complete v) _UU03b2_))
       | P_typ (_, p0) -> match_value p0 v
       | P_id id0 ->
         (match Tannot.get_id_type (snd annot) id0 with
          | Types.Enum_member ->
            ((is_node (T_member (Aux.unwrap id0)) Big_int_Z.zero_big_int v),
              no_bindings)
          | _ -> ((vbool true), (IdMap.add id0 (Complete v) no_bindings)))
       | P_var (p0, _) -> match_value p0 v
       | P_app (c, ps) -> match_node match_value (T_ctor (Aux.unwrap c)) v ps
       | P_vector ps ->
         match_parts match_value (vector_elem v (Datatypes.length ps)) ps
       | P_vector_concat ps ->
         (match split_lengths ps with
          | Some ns ->
            let os = offsets ns in
            match_parts match_value (fun i ->
              match nth_error os i with
              | Some p0 -> let (lo, n) = p0 in bits_at v lo n
              | None -> top) ps
          | None -> (top, no_bindings))
       | P_vector_subrange (id0, n, m) ->
         ((vbool true),
           (IdMap.add id0 (Partial (Non_empty (((v, n), m), []))) no_bindings))
       | P_tuple ps ->
         (match ps with
          | [] -> ((is_node T_unit Big_int_Z.zero_big_int v), no_bindings)
          | _ :: _ -> match_node match_value T_tuple v ps)
       | P_list ps -> match_node match_value T_list v ps
       | P_cons (h, tl0) ->
         let c = is_cons v in
         let v0 = restrict (fst (test c)) v in
         let (c1, _UU03b2_1) = match_value h (child Big_int_Z.zero_big_int v0)
         in
         let (c2, _UU03b2_2) = match_value tl0 (tail v0) in
         ((conj c (conj c1 c2)), (merge_bindings _UU03b2_1 _UU03b2_2))
       | P_struct (_, fs, _) ->
         fold_left (fun pat0 pat1 ->
           let (c, _UU03b2_) = pat0 in
           let (f, p0) = pat1 in
           let (c', _UU03b2_') =
             match_value p0 (lookup_field v (Aux.unwrap f))
           in
           ((conj c c'), (merge_bindings _UU03b2_ _UU03b2_'))) fs
           ((vbool true), no_bindings)
       | _ -> (top, no_bindings))

    (** val match_cond : Tannot.t pat -> t -> t **)

    let match_cond p v =
      fst (match_value p v)

    (** val pattern_match : Tannot.t pat -> cond -> t -> t match_result **)

    let pattern_match p path v =
      let (c, _UU03b2_) = match_value p v in
      let c0 = restrict path c in
      if is_true c0
      then Matched _UU03b2_
      else if is_false c0 then Unmatched else MaybeMatched _UU03b2_
   end
 end
