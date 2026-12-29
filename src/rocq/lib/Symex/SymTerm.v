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

(** * Operations on symbolic terms

Lemmas about conditions, substitution, unification, and the operations on
guarded terms that symbolic values are built from. *)

From Stdlib Require Import ZArith.

From stdpp Require Import base list numbers.
From stdpp Require Import bitvector.definitions.

From Sail Require Import OptionUtil.
From Sail Require Import Smt.SmtExp Smt.SmtEval Smt.SmtCtyp Smt.SmtGen.
From Sail Require Import Symex.SymOracle.

(* Triggered inside std++'s [naive_solver], not by our own proof scripts. *)
Set Warnings "-clear-no-such-hyp".

Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ** Substitution *)

(** The environment where each variable has the value at its position in a list.
Variables which aren't in the list, or have a different sort to their value,
have a default value. *)
Definition list_env (ss : list sval) : env.
Proof.
  refine {|
    env_val := λ x srt,
      match nth_error ss x with
      | Some s => if decide (sort_of s = srt) then s else default_sval srt
      | None => default_sval srt
      end
  |}.
  abstract (intros x srt; destruct (nth_error ss x); [case_decide; [done |] |]; by destruct srt).
Defined.

(** Substitution of terms for variables. Each term is given with its sort, and
only replaces variables of that sort. This matches [list_env], so [eval_subst]
does not need the variables in [e] to have the right sorts. *)
Fixpoint subst (es : list (sort * exp)) (e : exp) : exp :=
  match e with
  | Bool_lit _ | Bitvec_lit _ _ => e
  | Var x srt =>
      match nth_error es x with
      | Some (srt', e) => if decide (srt' = srt) then e else default_exp srt
      | None => default_exp srt
      end
  | Not e => Not (subst es e)
  | And a b => And (subst es a) (subst es b)
  | Or a b => Or (subst es a) (subst es b)
  | Eq a b => Eq (subst es a) (subst es b)
  | Ite c a b => Ite (subst es c) (subst es a) (subst es b)
  | Unop op e => Unop op (subst es e)
  | Binop op a b => Binop op (subst es a) (subst es b)
  | Cmp op a b => Cmp op (subst es a) (subst es b)
  | Concat a b => Concat (subst es a) (subst es b)
  | Extract hi lo w e => Extract hi lo w (subst es e)
  | ZeroExtend w k e => ZeroExtend w k (subst es e)
  | SignExtend w k e => SignExtend w k (subst es e)
  | Sbv_mk a b => Sbv_mk (subst es a) (subst es b)
  | Sbv_len e => Sbv_len (subst es e)
  | Sbv_contents e => Sbv_contents (subst es e)
  end.

(** An argument of the right sort, and its value. *)
Definition arg_eval (ρ : env) (a : sort * exp) (s : sval) : Prop :=
  eval ρ (snd a) = Some s ∧ sort_of s = fst a.

(** The result of a term after substitution depends only on the values of the
arguments, not on the terms that compute them. *)
Lemma eval_subst ρ es ss e : Forall2 (arg_eval ρ) es ss → eval ρ (subst es e) = eval (list_env ss) e.
Proof.
  intros H. induction e; cbn [subst eval];
    repeat match goal with IH : eval ρ (subst es _) = _ |- _ => rewrite IH; clear IH end; try reflexivity.
  simpl. revert x. induction H as [| [srt' e] s es ss [He Hs] _ IH]; intros [| x]; simpl in *;
    [apply eval_default_exp.. | | done].
  subst srt'. case_decide; [done | apply eval_default_exp].
Qed.

(** ** Unification *)

(** The condition for two structures to be equal. *)
Fixpoint unify (a b : sterm) : exp :=
  match a, b with
  | Leaf (ct1, e1), Leaf (ct2, e2) => if decide (ct1 = ct2) then Eq e1 e2 else Bool_lit false
  | Node g cs, Node h ds =>
      if decide (g = h) then
        (fix go cs ds :=
           match cs, ds with
           | [], [] => Bool_lit true
           | c :: cs, d :: ds => And (unify c d) (go cs ds)
           | _, _ => Bool_lit false
           end) cs ds
      else Bool_lit false
  | _, _ => Bool_lit false
  end.

Lemma unify_holds ρ a : ∀ b, holds ρ (unify a b) ↔ ∃ v, eval_sterm ρ a = Some v ∧ eval_sterm ρ b = Some v.
Proof.
  induction a as [[ct1 e1] | g cs IH] using tree_ind'; intros [[ct2 e2] | h ds]; cbn [unify].
  - destruct (decide _) as [<- | Hne].
    + rewrite holds_eq. setoid_rewrite eval_leaf. naive_solver.
    + setoid_rewrite eval_leaf. split; [by intros ?%holds_false | naive_solver].
  - setoid_rewrite eval_leaf. setoid_rewrite eval_node. split; [by intros ?%holds_false | naive_solver].
  - setoid_rewrite eval_leaf. setoid_rewrite eval_node. split; [by intros ?%holds_false | naive_solver].
  - setoid_rewrite eval_node. destruct (decide _) as [<- | Hne]; [| split; [by intros ?%holds_false | naive_solver]].
    transitivity (∃ vs, Forall2 (λ c d, eval_sterm ρ c = Some d) cs vs ∧ Forall2 (λ c d, eval_sterm ρ c = Some d) ds vs);
      [| naive_solver].
    revert ds. induction IH as [| c cs Hc _ IH]; intros [| d ds].
    + split; [intros _; exists []; by repeat constructor | done].
    + split; [by intros ?%holds_false |]. intros (vs & H1 & H2). inversion H1; subst. inversion H2.
    + split; [by intros ?%holds_false |]. intros (vs & H1 & H2). inversion H2; subst. inversion H1.
    + rewrite holds_and, Hc, IH. split.
      * intros [(v & ? & ?) (vs & ? & ?)]. exists (v :: vs). by repeat constructor.
      * intros (vs & H1 & H2). inversion H1; subst. inversion H2; subst. eauto 10.
Qed.

Lemma sort_unify ρ a : ∀ b, wf_sterm ρ a → wf_sterm ρ b → has_sort ρ (unify a b) SBool.
Proof.
  induction a as [[ct1 e1] | g cs IH] using tree_ind'; intros [[ct2 e2] | h ds] Ha Hb; cbn [unify]; try apply sort_lit.
  - destruct (decide _) as [<- |]; [| apply sort_lit]. inversion Ha; inversion Hb; subst. by eapply sort_eq.
  - destruct (decide _) as [<- |]; [| apply sort_lit].
    inversion Ha as [| ? ? Hcs]; inversion Hb as [| ? ? Hds]; subst. clear Ha Hb.
    revert ds Hds. induction IH as [| c cs Hc _ IH]; intros [| d ds] Hds; try apply sort_lit.
    inversion Hcs; inversion Hds; subst. apply sort_and; auto.
Qed.

(** ** Operations on alternatives *)

Lemma den_join ρ r s v : Raw.den ρ (r ++ s) v ↔ Raw.den ρ r v ∨ Raw.den ρ s v.
Proof. unfold Raw.den. setoid_rewrite in_app_iff. naive_solver. Qed.

(** An operation on each alternative, and each pair of alternatives. *)
Lemma den_map ρ (f : gterm → gterm) r v : Raw.den ρ (map f r) v ↔ ∃ a, In a r ∧ gterm_den ρ (f a) v.
Proof. unfold Raw.den. setoid_rewrite in_map_iff. naive_solver. Qed.

Definition map2 (f : gterm → gterm → gterm) (r s : Raw.raw) : Raw.raw := flat_map (λ a, map (f a) s) r.

Lemma den_map2 ρ f r s v : Raw.den ρ (map2 f r s) v ↔ ∃ a b, In a r ∧ In b s ∧ gterm_den ρ (f a b) v.
Proof. unfold Raw.den, map2. setoid_rewrite in_flat_map. setoid_rewrite in_map_iff. naive_solver. Qed.

Definition gterm_meet (a b : gterm) : gterm :=
  match snd a, snd b with
  | None, _ => (And (fst a) (fst b), snd b)
  | _, None => (And (fst a) (fst b), snd a)
  | Some x, Some y => (And (And (fst a) (fst b)) (unify x y), Some x)
  end.

Lemma gterm_meet_den ρ a b v : gterm_den ρ (gterm_meet a b) v ↔ gterm_den ρ a v ∧ gterm_den ρ b v.
Proof.
  destruct a as [g [x|]], b as [h [y|]]; unfold gterm_den, gterm_meet; cbn [fst snd];
    rewrite ?holds_and, ?unify_holds; naive_solver congruence.
Qed.

Lemma den_meet ρ r s v : Raw.den ρ (map2 gterm_meet r s) v ↔ Raw.den ρ r v ∧ Raw.den ρ s v.
Proof. rewrite den_map2. setoid_rewrite gterm_meet_den. unfold Raw.den. naive_solver. Qed.
