(* ************************************************************************ *)
(*  Sail and the Sail architecture models here, comprising all files and    *)
(*  directories except the ASL-derived Sail code in the aarch64 directory,  *)
(*  are subject to the BSD two-clause licence below.                        *)
(*                                                                          *)
(*  The ASL derived parts of the ARMv8.3 specification in                   *)
(*  aarch64/no_vector and aarch64/full are copyright ARM Ltd.               *)
(*                                                                          *)
(*  Copyright (c) 2013-2026                                                 *)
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
(*  This work was partially supported by EPSRC grant EP/K008528/1 REMS:     *)
(*  Rigorous Engineering for Mainstream Systems, an ARM iCASE award, EPSRC  *)
(*  IAA KTF funding, and donations from Arm. This project has received      *)
(*  funding from the European Research Council (ERC) under the European     *)
(*  Union's Horizon 2020 research and innovation programme (grant agreement *)
(*  No 789108, ELVER).                                                      *)
(*                                                                          *)
(*  This software was developed by SRI International and the University of  *)
(*  Cambridge Computer Laboratory (Department of Computer Science and       *)
(*  Technology) under DARPA/AFRL contracts FA8650-18-C-7809 ("CIFV")        *)
(*  and FA8750-10-C-0237 ("CTSRD").                                         *)
(*                                                                          *)
(*  SPDX-License-Identifier: BSD-2-Clause                                   *)
(* ************************************************************************ *)

(** * The symbolic domain

The operations on values that the evaluator in [ZAst] needs, for symbolic
values. Most are built from the operations in [SymValue], so they don't depend
on how values are represented. *)

From Stdlib Require Import ZArith String.
From Stdlib Require Import PropExtensionality.
From stdpp Require Import base list.
From stdpp Require Import bitvector.definitions.
From Sail Require Import OptionUtil IdUtil Domain.Lattice.
From Sail Require Import Smt.SmtExp Smt.SmtEval Smt.SmtCtyp Smt.SmtGen Smt.SmtOpt.
From Sail Require Import Symex.SymOracle Symex.SymTerm Symex.SymPrims Symex.SymValue.
From Sail Require Ast Assignment BitList PatternMatch PrimBits TypeAnnot ValueType.

(* Triggered inside std++'s [naive_solver], not by our own proof scripts. *)
Set Warnings "-clear-no-such-hyp".

Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Unset Program Cases.

Module SymDomain (O : ORACLE) (Q : QUOTIENT Raw) (C : QUOTIENT Cond) <: SAIL_VALUE.
  Import Q (mk, mk_eq, lift, lift_mk).
  Include SymValue O Q.

  (** ** Primitives *)
  Definition no_overflow (cs : list exp) : exp := fold_right (λ c a, And (Not c) a) (Bool_lit true) cs.

  Lemma no_overflow_holds ρ cs : holds ρ (no_overflow cs) ↔ checks_pass ρ cs.
  Proof.
    unfold checks_pass. induction cs as [| c cs IH]; simpl; [split; [constructor | done] |].
    rewrite holds_and, holds_not, IH, Forall_cons_iff. done.
  Qed.

  Lemma no_overflow_sort ρ cs : Forall (λ c, has_sort ρ c SBool) cs → has_sort ρ (no_overflow cs) SBool.
  Proof. induction 1; simpl; [apply sort_lit | by apply sort_and, IHForall; apply sort_not]. Qed.

  (** Variables for arguments of the given types, numbered from [n]. *)
  Fixpoint vars_from (n : nat) (cts : list ctyp) : list exp :=
    match cts with
    | [] => []
    | ct :: cts => Var n (ctyp_sort ct) :: vars_from (S n) cts
    end.

  Definition vars : list ctyp → list exp := vars_from 0.

  Lemma vars_length cts : length (vars cts) = length cts.
  Proof. unfold vars. generalize 0. induction cts; intros n; simpl; auto. Qed.

  Lemma vars_sorts ρ cts : Forall2 (λ ct e, has_sort ρ e (ctyp_sort ct)) cts (vars cts).
  Proof. unfold vars. generalize 0. induction cts; intros n; simpl; constructor; [apply has_sort_var | done]. Qed.

  Lemma vars_eval cts ss : Forall2 (λ ct s, sort_of s = ctyp_sort ct) cts ss →
    Forall2 (λ e s, eval (list_env ss) e = Some s) (vars cts) ss.
  Proof.
    intros H. enough (∀ pre, Forall2 (λ e s, eval (list_env (pre ++ ss)) e = Some s) (vars_from (length pre) cts) ss) as H'
      by apply (H' []).
    induction H as [| ct s cts ss Hs _ IH]; intros pre; simpl; constructor.
    - simpl. rewrite nth_error_app2, Nat.sub_diag by lia. simpl. by rewrite decide_True.
    - specialize (IH (pre ++ [s])). rewrite <- app_assoc, length_app, Nat.add_1_r in IH. exact IH.
  Qed.

  Lemma terms_args ρ (ks : list (ctyp * sval)) vs es : Forall2 (λ k v, repr (fst k) (snd k) v) ks vs →
    Forall2 (λ e s, eval ρ e = Some s) es (map snd ks) → Forall3 (arg_ok ρ) (map fst ks) es vs.
  Proof.
    intros H. revert es. induction H as [| k v ks vs Hk _ IH]; intros es Hes; inversion Hes; subst; constructor; [by exists (snd k) | auto].
  Qed.

  (** The generator for a primitive only sees variables for its arguments. The
  maximum width [max] is for results that can't be bounded using the types of
  the arguments, see [choose_type]. *)
  Definition run (max : option N) (p : sprim) (cts : list ctyp) : option (ctyp * exp * list exp) :=
    match choose_type max p cts with
    | Some (rt, chk) =>
        match sp_gen p chk cts rt (vars cts) with Ok (e, cs) => Some (rt, e, cs) | Error _ => None end
    | None => None
    end.

  Lemma run_wf max p cts rt e cs ρ : run max p cts = Some (rt, e, cs) → result_wf ρ rt e cs.
  Proof.
    intros Hr. unfold run in Hr. destruct (choose_type _ p cts) as [[rt' chk]|] eqn:E; [| done].
    destruct (choose_type_subtyp _ p _ _ _ E) as [Hcts Hrt].
    destruct (sp_ok p chk cts rt' (vars cts)) as (e' & cs' & He & Hwf & _); [done | done | apply vars_length |].
    rewrite He in Hr. injection Hr as -> -> ->. apply Hwf, vars_sorts.
  Qed.

  Program Definition prog_result (max : option N) (p : sprim) : prog := {|
    p_run := λ cts, match run max p cts with Some (rt, e, cs) => Some (no_overflow cs, rt, e) | None => None end |}.

  Next Obligation.
    intros max p cts k rt e Hr ρ. cbv beta in Hr. destruct (run max p cts) as [[[rt' e'] cs]|] eqn:E; [| done].
    injection Hr as <- <- <-. destruct (run_wf max p _ _ _ _ ρ E). split; [by apply no_overflow_sort | done].
  Qed.

  (** Whether the result was too big for the type chosen for it. *)
  Program Definition prog_overflow (max : option N) (p : sprim) : prog := {|
    p_run := λ cts, match run max p cts with Some (rt, e, cs) => Some (Bool_lit true, CT_bool, Not (no_overflow cs)) | None => None end |}.

  Next Obligation.
    intros max p cts k rt e Hr ρ. cbv beta in Hr. destruct (run max p cts) as [[[rt' e'] cs]|] eqn:E; [| done].
    injection Hr as <- <- <-. destruct (run_wf max p _ _ _ _ ρ E). split; [apply sort_lit | by apply sort_not, no_overflow_sort].
  Qed.

  (** The primitive applied to arguments [ks] representing [vs], when it is
  defined on them, gives a representation of the result, or [Nothing] exactly
  when the result does not fit, which is what the second program says. *)
  Theorem prim_correct max (p : sprim) ks vs v rt chk :
    choose_type max p (map fst ks) = Some (rt, chk) →
    Forall2 (λ k v, repr (fst k) (snd k) v) ks vs →
    prim_sem (sp_prim p) vs = Some v →
    ∃ b, prog_sem (prog_overflow max p) ks = Is (Leaf (CT_bool, Bool b)) ∧
         (b = false ↔ valid rt v) ∧
         if b then prog_sem (prog_result max p) ks = Nothing
         else ∃ s, prog_sem (prog_result max p) ks = Is (Leaf (rt, s)) ∧ repr rt s v.
  Proof.
    intros E Hks Hsem. destruct (choose_type_subtyp _ p _ _ _ E) as [Hcts Hrt].
    assert (Hv : typed chk rt v).
    { eapply choose_type_typed; [exact E | | exact Hsem]. clear -Hks.
      induction Hks as [| k v ks vs [Hf _] _ IH]; simpl; by constructor. }
    set (ss := map snd ks).
    destruct (sp_ok p chk (map fst ks) rt (vars (map fst ks))) as (e & cs & He & _ & Hok); [done | done | apply vars_length |].
    destruct (Hok (list_env ss) vs v) as (Hcwf & Hsound & Hexact); [| done | done |].
    { apply terms_args; [done |]. apply vars_eval. subst ss. clear -Hks.
      induction Hks as [| k v ks vs Hk _ IH]; simpl; constructor; [by eapply repr_sort | done]. }
    assert (Hrun : run max p (map fst ks) = Some (rt, e, cs)) by (unfold run; by rewrite E, He).
    unfold prog_sem. simpl. rewrite Hrun. fold ss.
    assert (Hb : ∃ b, eval (list_env ss) (no_overflow cs) = Some (Bool b)).
    { destruct (no_overflow_sort (list_env ss) cs) as (b & Hb & Hs); [| destruct b; try done; eauto].
      eapply Forall_impl; [| exact Hcwf]. intros c (b & Hc). by eexists. }
    destruct Hb as [b Hb]. simpl. rewrite Hb. exists (negb b). split; [done |].
    destruct b; simpl.
    - apply no_overflow_holds in Hb. destruct (Hsound Hb) as (s & Hs & Hrepr). rewrite Hs.
      split; [split; [intros _; by eapply repr_valid | done] | eauto].
    - split; [| done]. split; [done |]. intros Hf. apply Hexact, no_overflow_holds in Hf. unfold holds in Hf. congruence.
  Qed.

  Definition prim_result (max : option N) (p : sprim) (xs : list t) : t := apply1 (fn_prog (prog_result max p)) (tuple xs).

  Definition prim_overflow (max : option N) (p : sprim) (xs : list t) : t := apply1 (fn_prog (prog_overflow max p)) (tuple xs).

  (** The primitives used by the domain itself don't need a maximum width. *)
  Definition fn_named (name : string) : fn1 :=
    match find_sprim name with
    | Some p => fn_prog (prog_result None p)
    | None => fn_shape (λ _, None)
    end.

  Definition call (name : string) (xs : list t) : t := apply1 (fn_named name) (tuple xs).

  (** ** Booleans *)
  Definition vbool (b : bool) : t := abst (Ast.V_bool b).

  Definition vint (z : Z) : t := abst (Ast.V_int z).

  Program Definition prog_not : prog := {|
    p_run := λ cts, match cts with [CT_bool] => Some (Bool_lit true, CT_bool, Not (Var 0 SBool)) | _ => None end |}.

  Next Obligation.
    intros cts k rt e Hr ρ. cbv beta in Hr. destruct cts as [| [] [|]]; try done. injection Hr as <- <- <-.
    split; [apply sort_lit | apply sort_not, has_sort_var].
  Qed.

  Definition vnot (x : t) : t := apply1 (fn_prog prog_not) (tuple [x]).

  Lemma denP_bool ρ v b : denP ρ v (vbool b) ↔ v = Some (Leaf (CT_bool, Bool b)).
  Proof.
    unfold vbool, abst, of_raw. rewrite denP_mk. simpl. unfold Raw.den. simpl. split.
    - intros (? & [<- | []] & Hd). by apply (one_den ρ _ (Leaf (CT_bool, Bool b))) in Hd.
    - intros ->. eexists. split; [by left |]. by apply (one_den ρ _ (Leaf (CT_bool, Bool b))).
  Qed.

  (** ** Conditions

  A condition is a formula, up to equivalence so that [test] can give equal
  conditions for equal values. *)
  Definition cond : Set := C.t.

  Definition mk_cond (e : exp) (H : ∀ ρ, has_sort ρ e SBool) : cond :=
    C.mk (exist (λ e, ∀ ρ, has_sort ρ e SBool) (opt e) (λ ρ, has_sort_opt _ _ _ (H ρ))).

  Lemma cond_sort ρ (p : Cond.t) : has_sort ρ (`p) SBool.
  Proof. exact (proj2_sig p ρ). Qed.

  Definition holdsP (ρ : SmtExp.env) : cond → Prop :=
    C.lift (λ p, holds ρ (`p)) (λ p q E, propositional_extensionality _ _ (E ρ)).

  Lemma holdsP_mk ρ p : holdsP ρ (C.mk p) = holds ρ (`p).
  Proof. unfold holdsP. by rewrite C.lift_mk. Qed.

  Lemma holdsP_mk_cond ρ e H : holdsP ρ (mk_cond e H) ↔ holds ρ e.
  Proof. unfold mk_cond. rewrite holdsP_mk. apply (holds_opt _ _ _ (H ρ)). Qed.

  Lemma cond_ext p q : (∀ ρ, holdsP ρ p ↔ holdsP ρ q) → p = q.
  Proof.
    revert p. refine (C.ind _ _); intros p. revert q. refine (C.ind _ _); intros q.
    intros H. apply C.mk_eq. intros ρ. specialize (H ρ). by rewrite !holdsP_mk in H.
  Qed.

  Definition always : cond := mk_cond (Bool_lit true) (λ ρ, sort_lit ρ true).

  Lemma holdsP_always ρ : holdsP ρ always.
  Proof. by apply holdsP_mk_cond. Qed.

  (** Lift a connective to conditions. *)
  Section connective.
    Context (f : exp → exp → exp) (F : Prop → Prop → Prop).
    Context (f_sort : ∀ ρ a b, has_sort ρ a SBool → has_sort ρ b SBool → has_sort ρ (f a b) SBool).
    Context (f_holds : ∀ ρ a b, has_sort ρ a SBool → has_sort ρ b SBool → holds ρ (f a b) ↔ F (holds ρ a) (holds ρ b)).
    Context (F_ext : ∀ P P' R R', (P ↔ P') → (R ↔ R') → (F P R ↔ F P' R')).

    Definition connect_raw (p q : Cond.t) : cond :=
      mk_cond (f (`p) (`q)) (λ ρ, f_sort _ _ _ (cond_sort ρ p) (cond_sort ρ q)).

    Lemma connect_raw_holds ρ p q : holdsP ρ (connect_raw p q) ↔ F (holds ρ (`p)) (holds ρ (`q)).
    Proof. unfold connect_raw. rewrite holdsP_mk_cond. apply f_holds; apply cond_sort. Qed.

    Lemma connect_raw_r p q q' : Cond.equiv q q' → connect_raw p q = connect_raw p q'.
    Proof. intros E. apply cond_ext. intros ρ. rewrite !connect_raw_holds. by apply F_ext. Qed.

    Lemma connect_raw_l q p p' : Cond.equiv p p' →
      C.lift (connect_raw p) (connect_raw_r p) q = C.lift (connect_raw p') (connect_raw_r p') q.
    Proof.
      intros E. revert q. refine (C.ind _ _); intros q. rewrite !C.lift_mk.
      apply cond_ext. intros ρ. rewrite !connect_raw_holds. by apply F_ext.
    Qed.

    Definition connect (p q : cond) : cond :=
      C.lift (λ p, C.lift (connect_raw p) (connect_raw_r p) q) (connect_raw_l q) p.

    Lemma connect_holds ρ p q : holdsP ρ (connect p q) ↔ F (holdsP ρ p) (holdsP ρ q).
    Proof.
      revert p. refine (C.ind _ _); intros p. revert q. refine (C.ind _ _); intros q.
      unfold connect. rewrite !C.lift_mk, connect_raw_holds. by rewrite !holdsP_mk.
    Qed.
  End connective.

  Lemma or_holds ρ a b : has_sort ρ a SBool → has_sort ρ b SBool → holds ρ (Or a b) ↔ holds ρ a ∨ holds ρ b.
  Proof. intros. apply holds_or; by apply sort_bool. Qed.

  Lemma and_ext P P' R R' : (P ↔ P') → (R ↔ R') → (P ∧ R ↔ P' ∧ R').
  Proof. tauto. Qed.

  Lemma or_ext P P' R R' : (P ↔ P') → (R ↔ R') → (P ∨ R ↔ P' ∨ R').
  Proof. tauto. Qed.

  Definition both : cond → cond → cond :=
    connect And and sort_and (λ ρ a b _ _, holds_and ρ a b) and_ext.

  Definition either : cond → cond → cond :=
    connect Or or sort_or or_holds or_ext.

  (** When an alternative can be the boolean [b]. *)
  Definition gterm_may_be (b : bool) (a : gterm) : exp :=
    match snd a with
    | None => fst a
    | Some (Leaf (CT_bool, e)) => And (fst a) (if b then e else Not e)
    | Some _ => Bool_lit false
    end.

  Lemma gterm_may_be_sort ρ b a : wf_gterm ρ a → has_sort ρ (gterm_may_be b a) SBool.
  Proof.
    destruct a as [g [[[ct e] | tg cs] |]]; intros [Hg Hx]; unfold gterm_may_be; simpl in *; try done; try apply sort_lit.
    destruct ct; try apply sort_lit. inversion Hx; subst. apply sort_and; [done |].
    destruct b; [done | by apply sort_not].
  Qed.

  Lemma gterm_may_be_holds ρ b a : wf_gterm ρ a →
    holds ρ (gterm_may_be b a) ↔ gterm_den ρ a (Some (Leaf (CT_bool, Bool b))).
  Proof.
    destruct a as [g [[[ct e] | tg cs] |]]; intros [Hg Hx]; unfold gterm_may_be, gterm_den; cbn [fst snd] in *; [| | tauto].
    - setoid_rewrite eval_leaf. destruct ct;
        try (split; [by intros ?%holds_false | by intros (_ & ? & [= <-] & ? & [=] & _)]).
      rewrite holds_and. destruct b; [unfold holds at 2 | rewrite holds_not]; naive_solver.
    - setoid_rewrite eval_node. split; [by intros ?%holds_false | by intros (_ & ? & [= <-] & ? & [=] & _)].
  Qed.

  Lemma may_be_sorts ρ b r : Raw.wf r → Forall (λ e, has_sort ρ e SBool) (map (gterm_may_be b) r).
  Proof. intros H. rewrite Forall_map. eapply Forall_impl; [| exact (H ρ)]. intros a. apply gterm_may_be_sort. Qed.

  Definition raw_may_be (b : bool) (r : Raw.t) : cond :=
    mk_cond (big_or (map (gterm_may_be b) (`r))) (λ ρ, big_or_sort _ _ (may_be_sorts ρ b _ (proj2_sig r))).

  Lemma raw_may_be_holds ρ b r : holdsP ρ (raw_may_be b r) ↔ Raw.den ρ (`r) (Some (Leaf (CT_bool, Bool b))).
  Proof.
    unfold raw_may_be. rewrite holdsP_mk_cond, big_or_holds by (apply may_be_sorts, proj2_sig).
    setoid_rewrite in_map_iff. unfold Raw.den. split.
    - intros (? & (a & <- & Ha) & H). exists a. split; [done |].
      by apply gterm_may_be_holds in H; [| by apply (wf_in ρ _ _ (proj2_sig r))].
    - intros (a & Ha & H). eexists. split; [by exists a |].
      by apply gterm_may_be_holds; [apply (wf_in ρ _ _ (proj2_sig r)) |].
  Qed.

  Lemma raw_may_be_equiv b r s : Raw.equiv r s → raw_may_be b r = raw_may_be b s.
  Proof. intros E. apply cond_ext. intros ρ. rewrite !raw_may_be_holds. apply E. Qed.

  Definition may_be (b : bool) : t → cond := lift (raw_may_be b) (raw_may_be_equiv b).

  Lemma may_be_holds ρ b x : holdsP ρ (may_be b x) ↔ denP ρ (Some (Leaf (CT_bool, Bool b))) x.
  Proof.
    revert x. refine (Q.ind _ _); intros r. unfold may_be. by rewrite lift_mk, denP_mk, raw_may_be_holds.
  Qed.

  Definition test (v : t) : cond * cond := (may_be true v, may_be false v).

  Program Definition op_guard (p : Cond.t) : op1 := {| o1 := map (guard (`p)); o1_den := λ P ρ v, holds ρ (`p) ∧ P v |}.

  Next Obligation. intros p r. apply wf_map. intros ρ a. apply guard_wf, cond_sort. Qed.

  Next Obligation. naive_solver. Qed.

  Next Obligation. intros p ρ r v _. rewrite den_map. setoid_rewrite guard_den. unfold Raw.den. naive_solver. Qed.

  Lemma guard_equiv x p q : Cond.equiv p q → lift1 (op_guard p) x = lift1 (op_guard q) x.
  Proof. intros E. apply ext. intros ρ v. rewrite !denP_lift1. simpl. by rewrite (E ρ). Qed.

  Definition restrict (p : cond) (x : t) : t := C.lift (λ p, lift1 (op_guard p) x) (guard_equiv x) p.

  Lemma denP_restrict ρ v p x : denP ρ v (restrict p x) ↔ holdsP ρ p ∧ denP ρ v x.
  Proof.
    revert p. refine (C.ind _ _); intros p. unfold restrict. by rewrite C.lift_mk, denP_lift1, holdsP_mk.
  Qed.

  Lemma denP_join ρ v x y : denP ρ v (join x y) ↔ denP ρ v x ∨ denP ρ v y.
  Proof. unfold join. by rewrite denP_lift2. Qed.

  Definition join_on (p : cond) (x : t) (q : cond) (y : t) : t := join (restrict p x) (restrict q y).

  (** Joining two branches is exactly if-then-else. *)
  Theorem join_branches ρ v c x y :
    denP ρ v (join_on (fst (test c)) x (snd (test c)) y) ↔
    (denP ρ (Some (Leaf (CT_bool, Bool true))) c ∧ denP ρ v x) ∨
    (denP ρ (Some (Leaf (CT_bool, Bool false))) c ∧ denP ρ v y).
  Proof. unfold join_on. rewrite denP_join, !denP_restrict. simpl. by rewrite !may_be_holds. Qed.

  (** *** The meaning of values and conditions *)
  Definition env : Type := SmtExp.env.

  Definition holds : env → cond → Prop := holdsP.

  Definition γ (ρ : env) (x : t) (a : Ast.value) : Prop := ∀ v, denP ρ v (abst a) → denP ρ v x.

  Lemma abst_inhabited ρ a : ∃ v, denP ρ v (abst a).
  Proof.
    pose proof (abst_wf a ρ) as H. inversion H as [| ? ? Ha _]; subst.
    destruct (gterm_den_inhabited ρ _ Ha) as (v & Hv & _); [done |].
    exists v. unfold abst, of_raw. rewrite denP_mk. eexists. split; [by left | exact Hv].
  Qed.

  Lemma γ_abst : ∀ ρ a, γ ρ (abst a) a. Proof. by intros ρ a v. Qed.

  Lemma γ_mono : ∀ ρ x y a, le x y → γ ρ x a → γ ρ y a.
  Proof. intros ρ x y a H Hx v Hv. rewrite le_den in H. by apply H, Hx. Qed.

  Lemma holds_always : ∀ ρ, holds ρ always. Proof. exact holdsP_always. Qed.

  Lemma holds_both : ∀ ρ p q, holds ρ (both p q) ↔ holds ρ p ∧ holds ρ q.
  Proof. intros. apply connect_holds. Qed.

  Lemma holds_either : ∀ ρ p q, holds ρ (either p q) ↔ holds ρ p ∨ holds ρ q.
  Proof. intros. apply connect_holds. Qed.

  Lemma test_may_be_true : ∀ ρ v, γ ρ v (Ast.V_bool true) → holds ρ (fst (test v)).
  Proof. intros ρ v H. by apply may_be_holds, H, denP_bool. Qed.

  Lemma test_may_be_false : ∀ ρ v, γ ρ v (Ast.V_bool false) → holds ρ (snd (test v)).
  Proof. intros ρ v H. by apply may_be_holds, H, denP_bool. Qed.

  Lemma test_true : ∀ ρ, ¬ holds ρ (snd (test (abst (Ast.V_bool true)))).
  Proof. intros ρ H. by apply may_be_holds, denP_bool in H. Qed.

  Lemma test_false : ∀ ρ, ¬ holds ρ (fst (test (abst (Ast.V_bool false)))).
  Proof. intros ρ H. by apply may_be_holds, denP_bool in H. Qed.

  Lemma restrict_spec : ∀ ρ p x a, γ ρ (restrict p x) a ↔ holds ρ p ∧ γ ρ x a.
  Proof.
    intros ρ p x a. unfold γ. setoid_rewrite denP_restrict. split; [| naive_solver].
    intros H. destruct (abst_inhabited ρ a) as [v Hv]. split; [by apply (H v) | intros w Hw; by apply H].
  Qed.

  Lemma join_on_l : ∀ ρ p x q y a, holds ρ p → γ ρ x a → γ ρ (join_on p x q y) a.
  Proof. intros ρ p x q y a Hp Hx v Hv. apply denP_join. left. apply denP_restrict. auto. Qed.

  Lemma join_on_r : ∀ ρ p x q y a, holds ρ q → γ ρ y a → γ ρ (join_on p x q y) a.
  Proof. intros ρ p x q y a Hq Hy v Hv. apply denP_join. right. apply denP_restrict. auto. Qed.

  Definition is_unit (v : t) : bool := leb v (abst Ast.V_unit).

  Definition is_true (v : t) : bool := leb v (vbool true).

  Definition is_false (v : t) : bool := leb v (vbool false).

  (** Short-circuiting conjunction. The second argument only matters when the
  first is true. *)
  Definition conj (x y : t) : t := let (p, q) := test x in join_on p y q (vbool false).

  (** ** Structures *)
  Definition of_lit (l : Ast.lit) : t := abst (ValueType.value_of_lit l).

  Definition mk_unit (_ : unit) : t := node T_unit [].

  Definition mk_list : list t → t := node T_list.

  Definition mk_tuple : list t → t := node T_tuple.

  Definition mk_vector : list t → t := node T_vector.

  Definition mk_ref (r : Ast.id_aux) : t := node (T_ref r) [].

  Definition mk_member (m : Ast.id_aux) : t := node (T_member m) [].

  Definition mk_ctor (c : Ast.id_aux) : list t → t := node (T_ctor c).

  Definition mk_bitvector (xs : list t) : t :=
    match xs with
    | [] => abst (Ast.V_bitvector (PrimBits.zeros 0))
    | x :: xs => fold_left (λ acc x, call "append" [acc; x]) xs x
    end.

  (** Paths to the first [n] components of the structure at [base]. *)
  Definition kids (base : list nat) (n : nat) : list tmpl := map (λ i, Leaf (inl (base ++ [i]))) (List.seq 0 n).

  Definition at_path (p : list nat) : tmpl := Leaf (inl p).

  Definition const_bool (b : bool) : tmpl := Leaf (inr b).

  Definition matches (g : tag) (n : nat) (s : tree ctyp) : bool :=
    match s with Node h cs => bool_decide (g = h) && Nat.eqb (length cs) n | Leaf _ => false end.

  Definition child (i : nat) (x : t) : t := apply1 (fn_shape (λ _, Some (at_path [i]))) x.

  Definition is_node (g : tag) (n : nat) (x : t) : t := apply1 (fn_shape (λ s, Some (const_bool (matches g n s)))) x.

  Definition cons (h tl : t) : t :=
    apply1 (fn_shape (λ s,
      match s with
      | Node T_tuple [_; Node T_list cs] => Some (Node T_list (at_path [0] :: kids [1] (length cs)))
      | _ => None
      end)) (tuple [h; tl]).

  Definition is_cons (x : t) : t :=
    apply1 (fn_shape (λ s, match s with Node T_list cs => Some (const_bool (negb (Nat.eqb (length cs) 0))) | _ => None end)) x.

  Definition tail (x : t) : t :=
    apply1 (fn_shape (λ s, match s with Node T_list (_ :: cs) => Some (Node T_list (List.tl (kids [] (S (length cs))))) | _ => None end)) x.

  Definition field_index (f : Ast.id_aux) (fs : list Ast.id_aux) : option nat := option_map fst (list_find (eq f) fs).

  Definition lookup_field (r : t) (f : Ast.id_aux) : t :=
    apply1 (fn_shape (λ s,
      match s with Node (T_record fs) _ => option_map (λ i, at_path [i]) (field_index f fs) | _ => None end)) r.

  Definition set_field (r : t) (f : Ast.id_aux) (v : t) : t :=
    apply1 (fn_shape (λ s,
      match s with
      | Node T_tuple [Node (T_record fs) cs; _] =>
          option_map (λ i, Node (T_record fs) (<[i := at_path [1]]> (kids [0] (length cs)))) (field_index f fs)
      | _ => None
      end)) (tuple [r; v]).

  Definition mk_record (fs : list (Ast.id_aux * t)) : t :=
    let fs := sort_fields fs in node (T_record (map fst fs)) (map snd fs).

  Definition update_record (r : t) (fs : list (Ast.id_aux * t)) : option t :=
    Some (fold_left (λ r '(f, v), set_field r f v) fs r).

  (** ** Vectors

  A bitvector is a leaf, and other vectors are structures. The components of a
  structure start with the first element as written in a literal, whatever the
  order. *)
  Definition is_inc (ord : Ast.order) : bool :=
    match ord with Ast.Ord_aux Ast.Ord_inc _ => true | Ast.Ord_aux Ast.Ord_dec _ => false end.

  Definition named (ord : Ast.order) (name : string) : string := if is_inc ord then (name ++ "_inc")%string else name.

  Definition position (ord : Ast.order) (len : nat) (i : Z) : option nat :=
    if ((0 <=? i) && (i <? Z.of_nat len))%Z
    then Some (if is_inc ord then Z.to_nat i else len - 1 - Z.to_nat i)
    else None.

  Definition generic_vector (s : tree ctyp) : bool :=
    match s with Node T_tuple (Node T_vector _ :: _) => true | _ => false end.

  Definition get_elem (ord : Ast.order) (v i : t) : t :=
    apply1 (fn_if generic_vector
      (fn_shape (λ s,
         match s with
         | Node T_tuple [Node T_vector cs; Leaf (CT_constant i)] =>
             option_map (λ i, at_path [0; i]) (position ord (length cs) i)
         | _ => None
         end))
      (fn_named (named ord "vector_access"))) (tuple [v; i]).

  Definition set_elem (ord : Ast.order) (v i x : t) : t :=
    apply1 (fn_if generic_vector
      (fn_shape (λ s,
         match s with
         | Node T_tuple [Node T_vector cs; Leaf (CT_constant i); _] =>
             option_map (λ i, Node T_vector (<[i := at_path [2]]> (kids [0] (length cs)))) (position ord (length cs) i)
         | _ => None
         end))
      (fn_named (named ord "vector_update"))) (tuple [v; i; x]).

  Definition vector_length (v : t) : t :=
    apply1 (fn_named "length") (tuple [v]).

  Fixpoint read_place (ord : Ast.order) (p : Assignment.place t) (v : t) : t :=
    match p with
    | Assignment.PL_id _ _ | Assignment.PL_register _ => v
    | Assignment.PL_field p f => lookup_field (read_place ord p v) (Aux.unwrap f)
    | Assignment.PL_vector p i => get_elem ord (read_place ord p v) i
    | Assignment.PL_vector_range p n m => call (named ord "vector_subrange") [read_place ord p v; n; m]
    end.

  Fixpoint update_place (ord : Ast.order) (p : Assignment.place t) (x v : t) : t :=
    match p with
    | Assignment.PL_id _ _ | Assignment.PL_register _ => x
    | Assignment.PL_field p f => update_place ord p (set_field (read_place ord p v) (Aux.unwrap f) x) v
    | Assignment.PL_vector p i => update_place ord p (set_elem ord (read_place ord p v) i x) v
    | Assignment.PL_vector_range p n m =>
        update_place ord p (call (named ord "vector_update_subrange") [read_place ord p v; n; m; x]) v
    end.

  (** [bits_at v lo len] is the [len] bits of [v] starting from bit [lo], where
  bit 0 is the least significant. *)
  Definition bits_at (v : t) (lo len : nat) : t := call "slice" [v; vint (Z.of_nat lo); vint (Z.of_nat len)].

  Definition total_split (ss : list TypeAnnot.Types.vector_concat_split) : option nat :=
    fold_right (λ s acc,
      match s, acc with TypeAnnot.Types.Split n, Some m => Some (n + m) | _, _ => None end) (Some 0) ss.

  Fixpoint destructure_assignment (d : Assignment.destructure t) (v : t) : list (Assignment.place t * t) :=
    match d with
    | Assignment.DL_place p => [(p, v)]
    | Assignment.DL_tuple ds =>
        (fix go (ds : list (Assignment.destructure t)) (i : nat) :=
           match ds with
           | [] => []
           | d :: ds => destructure_assignment d (child i v) ++ go ds (S i)
           end) ds 0
    | Assignment.DL_vector_concat ds =>
        let total := total_split (map fst ds) in
        (fix go (ds : list (TypeAnnot.Types.vector_concat_split * Assignment.destructure t)) (hi : nat) :=
           match ds with
           | [] => []
           | (TypeAnnot.Types.Split n, d) :: ds =>
               destructure_assignment d (match total with Some _ => bits_at v (hi - n) n | None => top end) ++ go ds (hi - n)
           | (TypeAnnot.Types.No_split, d) :: ds => destructure_assignment d top ++ go ds hi
           end) ds (match total with Some n => n | None => 0 end)
    end.

  (** ** Register references

  Which register a value certainly refers to. This has to return an identifier
  rather than a value, so it looks for one in the representation, and then uses
  the solver to check that it is the only possibility. *)
  Definition ref_of (a : gterm) : option Ast.id_aux :=
    match snd a with Some (Node (T_ref r) []) => Some r | _ => None end.

  Lemma wf_ref r : Raw.wf [(Bool_lit true, Some (Node (T_ref r) []))]. Proof. exact (wf_node0 (T_ref r)). Qed.

  Definition only_ref (x : Raw.t) (r : Ast.id_aux) : bool := rleb x (exist _ _ (wf_ref r)).

  Definition raw_ref (x : Raw.t) : option Ast.id_aux :=
    if rleb x (exist _ _ wf_nil) then None else List.find (only_ref x) (omap ref_of (`x)).

  Lemma only_ref_spec x r : only_ref x r = true ↔
    ∀ ρ v, Raw.den ρ (`x) v → v = Some (Node (T_ref r) []).
  Proof.
    unfold only_ref. rewrite rleb_spec. simpl.
    assert (H1 : ∀ ρ v, Raw.den ρ [(Bool_lit true, Some (Node (T_ref r) []))] v ↔ v = Some (Node (T_ref r) [])).
    { intros ρ v. unfold Raw.den. simpl. split.
      - intros (? & [<- | []] & Hd). by apply (one_den ρ _ (Node (T_ref r) [])) in Hd.
      - intros ->. eexists. split; [by left |]. by apply (one_den ρ _ (Node (T_ref r) [])). }
    split; intros H ρ v Hv; apply H1 || apply (H1 ρ v); eauto.
  Qed.

  Lemma raw_ref_equiv x y : Raw.equiv x y → raw_ref x = raw_ref y.
  Proof.
    intros E. unfold raw_ref. rewrite (rleb_equiv x y _ _ E (equiv_refl _)).
    destruct (rleb y _) eqn:Hy; [done |].
    assert (Ho : ∀ r, only_ref x r = only_ref y r) by (intros r; by apply rleb_equiv, equiv_refl).
    assert (Hne : ¬ ∀ ρ v, ¬ Raw.den ρ (`y) v).
    { intros Hn. apply Bool.not_true_iff_false in Hy. apply Hy, rleb_spec. intros ρ v Hv. by destruct (Hn ρ v). }
    (* There is a possible value, so if a register is the only one then it must be in the representation *)
    assert (Hin : ∀ z r, Raw.equiv z y → only_ref z r = true → In r (omap ref_of (`z))).
    { intros z r Ez Hr. apply list_elem_of_In. destruct (decide (r ∈ omap ref_of (`z))) as [| Hnin]; [done |].
      exfalso. apply Hne. intros ρ v Hv. apply Hnin. apply Ez in Hv.
      pose proof (proj1 (only_ref_spec z r) Hr ρ v Hv) as ->. destruct Hv as ([g [a|]] & Ha & Hg & Hd).
      - destruct Hd as (d & [= <-] & Hd). destruct a as [[ct e] | tg cs]; [by apply eval_leaf in Hd as (? & ? & _) |].
        apply eval_node in Hd as (ds & [= <- <-] & Hds). inversion Hds; subst.
        apply list_elem_of_omap. exists (g, Some (Node (T_ref r) [])). split; [by apply list_elem_of_In | done].
      - (* Anything is possible, which contradicts it being the only one *)
        assert (Hnone : Raw.den ρ (`z) None) by (exists (g, None); done).
        by apply (proj1 (only_ref_spec z r) Hr ρ None) in Hnone. }
    (* and there is at most one *)
    assert (Huniq : ∀ r r', only_ref y r = true → only_ref y r' = true → r = r').
    { intros r r' Hr Hr'. destruct (decide (r = r')) as [| Hrr]; [done |]. exfalso. apply Hne. intros ρ v Hv.
      pose proof (proj1 (only_ref_spec y r) Hr ρ v Hv). pose proof (proj1 (only_ref_spec y r') Hr' ρ v Hv). congruence. }
    destruct (List.find (only_ref x) _) as [r|] eqn:Fx, (List.find (only_ref y) _) as [r'|] eqn:Fy; [| | | done].
    - apply find_some in Fx as [_ Fx], Fy as [_ Fy]. f_equal. apply Huniq; [by rewrite <- Ho | done].
    - apply find_some in Fx as [_ Fx]. rewrite Ho in Fx.
      pose proof (find_none _ _ Fy r (Hin y r (equiv_refl y) Fx)). congruence.
    - apply find_some in Fy as [_ Fy]. rewrite <- Ho in Fy.
      pose proof (find_none _ _ Fx r' (Hin x r' E Fy)). congruence.
  Qed.

  Definition concrete_ref : t → option Ast.id_aux := lift raw_ref raw_ref_equiv.

  Fixpoint place_root (p : Assignment.place t) : option Ast.id :=
    match p with
    | Assignment.PL_id id _ => Some id
    | Assignment.PL_register r => option_map (λ r, Ast.Id_aux r Ast.ext_unknown_loc) (concrete_ref r)
    | Assignment.PL_vector p _ | Assignment.PL_vector_range p _ _ | Assignment.PL_field p _ => place_root p
    end.

  (** ** Patterns *)
  Definition complete (b : PatternMatch.binding t) : t :=
    match b with
    | PatternMatch.Complete v => v
    | PatternMatch.Partial (Ast.Non_empty part parts) =>
        let parts := part :: parts in
        let hi := fold_left (λ hi '(_, n, m), Z.max hi (Z.max n m)) parts 0%Z in
        fold_left (λ acc '(v, n, m), call "vector_update_subrange" [acc; vint (Z.max n m); vint (Z.min n m); v])
          parts (call "zeros" [vint (hi + 1)])
    end.

  Module Matching (Tannot : TypeAnnot.S).
    Import PatternMatch.
    Definition bindings : Type := IdMap.t (binding t).
    Definition no_bindings : bindings := empty_bindings t.

    (** Match against a list of patterns, where [part i] is the value for the
    [i]th. *)
    Definition match_parts (f : Ast.pat Tannot.t → t → t * bindings) (part : nat → t) (ps : list (Ast.pat Tannot.t)) :
        t * bindings :=
      let '(c, β, _) :=
        fold_left (λ '(c, β, i) p, let '(c', β') := f p (part i) in (conj c c', merge_bindings β β', S i))
          ps (vbool true, no_bindings, 0) in
      (c, β).

    (** A structure with a particular tag. Its components are only looked at
    where the value has that tag. *)
    Definition match_node (f : Ast.pat Tannot.t → t → t * bindings) (g : tag) (v : t) (ps : list (Ast.pat Tannot.t)) :
        t * bindings :=
      let c := is_node g (length ps) v in
      let v := restrict (fst (test c)) v in
      let '(c', β) := match_parts f (λ i, child i v) ps in
      (conj c c', β).

    Definition match_lit (l : Ast.lit) (v : t) : t :=
      let 'Ast.L_aux aux _ := l in
      match aux with
      | Ast.L_true => v
      | Ast.L_false => vnot v
      | Ast.L_num n => call "eq_int" [v; vint n]
      | Ast.L_hex _ | Ast.L_bin _ => call "eq_bits" [v; of_lit l]
      | Ast.L_unit => is_node T_unit 0 v
      | Ast.L_string s => is_node (T_string s) 0 v
      | Ast.L_real r => is_node (T_real (Qcanon.Q2Qc r)) 0 v
      end.

    Definition split_of (p : Ast.pat Tannot.t) : TypeAnnot.Types.vector_concat_split :=
      let 'Ast.P_aux _ annot := p in Tannot.get_split (snd annot).
    (** The offsets from the end of the pieces of a bitvector, with their
    lengths. *)
    Fixpoint offsets (ns : list nat) : list (nat * nat) :=
      match ns with [] => [] | n :: ns => (fold_right Nat.add 0 ns, n) :: offsets ns end.
    Definition split_lengths (ps : list (Ast.pat Tannot.t)) : option (list nat) :=
      option_all (map (λ p, match split_of p with TypeAnnot.Types.Split n => Some n | _ => None end) ps).
    (** Element [i] of a vector with [n] elements, counting from the first. *)
    Definition vector_elem (v : t) (n i : nat) : t :=
      apply1 (fn_if generic_vector (fn_shape (λ _, Some (at_path [0; i]))) (fn_named "slice"))
        (tuple [v; vint (Z.of_nat (n - 1 - i)); vint 1]).

    (** Whether the pattern matches, and the variables that it binds. *)
    Fixpoint match_value (p : Ast.pat Tannot.t) (v : t) {struct p} : t * bindings :=
      let 'Ast.P_aux aux annot := p in
      match aux with
      | Ast.P_lit l => (match_lit l v, no_bindings)
      | Ast.P_wild => (vbool true, no_bindings)
      | Ast.P_id id =>
          match Tannot.get_id_type (snd annot) id with
          | TypeAnnot.Types.Enum_member => (is_node (T_member (Aux.unwrap id)) 0 v, no_bindings)
          | _ => (vbool true, IdMap.add id (Complete v) no_bindings)
          end
      | Ast.P_typ _ p | Ast.P_var p _ => match_value p v
      | Ast.P_as p id => let '(c, β) := match_value p v in (c, IdMap.add id (Complete v) β)
      | Ast.P_tuple [] => (is_node T_unit 0 v, no_bindings)
      | Ast.P_tuple ps => match_node match_value T_tuple v ps
      | Ast.P_app c ps => match_node match_value (T_ctor (Aux.unwrap c)) v ps
      | Ast.P_list ps => match_node match_value T_list v ps
      | Ast.P_cons h tl =>
          let c := is_cons v in
          let v := restrict (fst (test c)) v in
          let '(c1, β1) := match_value h (child 0 v) in
          let '(c2, β2) := match_value tl (tail v) in
          (conj c (conj c1 c2), merge_bindings β1 β2)
      | Ast.P_struct _ fs _ =>
          fold_left (λ '(c, β) '(f, p),
            let '(c', β') := match_value p (lookup_field v (Aux.unwrap f)) in (conj c c', merge_bindings β β'))
            fs (vbool true, no_bindings)
      | Ast.P_vector ps => match_parts match_value (vector_elem v (length ps)) ps
      | Ast.P_vector_concat ps =>
          match split_lengths ps with
          | Some ns =>
              let os := offsets ns in
              match_parts match_value
                (λ i, match nth_error os i with Some (lo, n) => bits_at v lo n | None => top end) ps
          | None => (top, no_bindings)
          end
      | Ast.P_vector_subrange id n m => (vbool true, IdMap.add id (Partial (Ast.Non_empty (v, n, m) [])) no_bindings)
      (* These are removed by rewrites *)
      | Ast.P_or _ _ | Ast.P_not _ | Ast.P_string_append _ => (top, no_bindings)
      end.

    Definition match_cond (p : Ast.pat Tannot.t) (v : t) : t := fst (match_value p v).
    Definition pattern_match (p : Ast.pat Tannot.t) (path : cond) (v : t) : match_result t :=
      let '(c, β) := match_value p v in
      let c := restrict path c in
      if is_true c then Matched β else if is_false c then Unmatched else MaybeMatched β.

    Lemma match_cond_matched : ∀ p path v β,
      pattern_match p path v = Matched β → le (restrict path (match_cond p v)) (abst (Ast.V_bool true)).
    Proof.
      intros p path v β. unfold pattern_match, match_cond. destruct (match_value p v) as [c β']. simpl.
      destruct (is_true _) eqn:E; [intros _; by apply leb_le | by destruct (is_false _)].
    Qed.
    Lemma match_cond_unmatched : ∀ p path v,
      pattern_match p path v = Unmatched → le (restrict path (match_cond p v)) (abst (Ast.V_bool false)).
    Proof.
      intros p path v. unfold pattern_match, match_cond. destruct (match_value p v) as [c β']. simpl.
      destruct (is_true _); [done |]. destruct (is_false _) eqn:E; [| done]. intros _. by apply leb_le.
    Qed.
  End Matching.
End SymDomain.
