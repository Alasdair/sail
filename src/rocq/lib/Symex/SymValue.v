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

From Stdlib Require Import ZArith.
From Stdlib Require Import PropExtensionality.

From stdpp Require Import base list numbers.
From stdpp Require Import bitvector.definitions.

From Sail Require Import OptionUtil IdUtil Domain.Lattice.
From Sail Require Import Smt.SmtExp Smt.SmtEval Smt.SmtCtyp Smt.SmtGen Smt.SmtOpt.
From Sail Require Import Symex.SymOracle Symex.SymTerm.
From Sail Require Ast ValueType.

(* Triggered inside std++'s [naive_solver], not by our own proof scripts. *)
Set Warnings "-clear-no-such-hyp".

Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Unset Program Cases.

Module SymValue (O : ORACLE) (Q : QUOTIENT Raw) <: DOMAIN AstValue.
  Import Q (mk, mk_eq, lift, lift_mk).
  Definition t := Q.t.

  (** What a value can be in a given environment. *)
  Definition denP (ρ : env) (v : result) : t → Prop :=
    lift (λ r, Raw.den ρ (`r) v) (λ r s E, propositional_extensionality _ _ (E ρ v)).

  Lemma denP_mk ρ v r : denP ρ v (mk r) = Raw.den ρ (`r) v.
  Proof. unfold denP. by rewrite lift_mk. Qed.

  Lemma mk_inj r s : mk r = mk s → Raw.equiv r s.
  Proof. intros H ρ v. by rewrite <- !(denP_mk ρ), H. Qed.

  (** Values with the same meaning are equal. *)
  Lemma ext x y : (∀ ρ v, denP ρ v x ↔ denP ρ v y) → x = y.
  Proof.
    revert x. refine (Q.ind _ _); intros r. revert y. refine (Q.ind _ _); intros s.
    intros H. apply mk_eq. intros ρ v. specialize (H ρ v). by rewrite !denP_mk in H.
  Qed.

  Lemma wf_in ρ r a : Raw.wf r → In a r → wf_gterm ρ a.
  Proof. intros Hr Ha. specialize (Hr ρ). rewrite Forall_forall in Hr. by apply Hr. Qed.

  (** An alternative that is possible has a value, which is [None] if
  anything is possible. *)
  Lemma gterm_den_inhabited ρ a : wf_gterm ρ a → holds ρ (fst a) →
    ∃ r, gterm_den ρ a r ∧ (snd a = None → r = None).
  Proof.
    intros [_ Hx] Hg. destruct a as [g [x|]]; simpl in *; [| by exists None].
    destruct (wf_sterm_eval ρ x Hx) as [d Hd]. exists (Some d). split; [| done]. split; [done |]. by exists d.
  Qed.

  (** ** Simplification

  Every operation simplifies its result, and removes alternatives which are
  never possible. *)
  Fixpoint simp_sterm (x : sterm) : sterm :=
    match x with Leaf (ct, e) => Leaf (ct, opt e) | Node g cs => Node g (map simp_sterm cs) end.

  Definition simp_gterm (a : gterm) : gterm := (opt (fst a), option_map simp_sterm (snd a)).

  Definition possible (a : gterm) : bool := match fst a with Bool_lit false => false | _ => true end.

  Definition prune (r : Raw.raw) : Raw.raw := List.filter possible (map simp_gterm r).

  Lemma simp_sterm_eval ρ x : wf_sterm ρ x → eval_sterm ρ (simp_sterm x) = eval_sterm ρ x.
  Proof.
    induction x as [[ct e] | g cs IH] using tree_ind'; intros Hx; inversion Hx as [? ? He | ? ? Hcs]; subst; simpl.
    - by rewrite (eval_opt _ _ _ He).
    - do 2 f_equal. clear Hx. rewrite map_map. induction IH as [| c cs Hc _ IH]; [done |].
      inversion Hcs; subst. simpl. rewrite Hc by done. f_equal. by apply IH.
  Qed.

  Lemma simp_sterm_wf ρ x : wf_sterm ρ x → wf_sterm ρ (simp_sterm x).
  Proof.
    induction x as [[ct e] | g cs IH] using tree_ind'; intros Hx; inversion Hx as [? ? He | ? ? Hcs]; subst; simpl.
    - constructor. by apply has_sort_opt.
    - constructor. clear Hx. induction IH; inversion Hcs; subst; constructor; auto.
  Qed.

  Lemma simp_gterm_wf ρ a : wf_gterm ρ a → wf_gterm ρ (simp_gterm a).
  Proof.
    destruct a as [g [x|]]; intros [Hg Hx]; (split; [exact (has_sort_opt _ _ _ Hg) |]); [| done].
    exact (simp_sterm_wf _ _ Hx).
  Qed.

  Lemma simp_gterm_den ρ a v : wf_gterm ρ a → gterm_den ρ (simp_gterm a) v ↔ gterm_den ρ a v.
  Proof.
    destruct a as [g x]. intros [Hg Hx]. unfold gterm_den, simp_gterm. simpl in *. rewrite (holds_opt _ _ _ Hg).
    destruct x as [x|]; simpl; [| done]. by rewrite simp_sterm_eval.
  Qed.

  Lemma prune_wf r : Raw.wf r → Raw.wf (prune r).
  Proof.
    intros H ρ. pose proof (H ρ) as F. unfold prune. clear H.
    induction F as [| a r Ha _ IH]; simpl; [constructor |].
    destruct (possible _); [constructor; [by apply simp_gterm_wf | done] | done].
  Qed.

  Lemma prune_den ρ r v : Raw.wf r → Raw.den ρ (prune r) v ↔ Raw.den ρ r v.
  Proof.
    intros Hr. unfold Raw.den, prune. setoid_rewrite filter_In. setoid_rewrite in_map_iff. split.
    - intros (b & ((a & <- & Ha) & _) & Hd). exists a. split; [done |].
      exact (proj1 (simp_gterm_den ρ a v (wf_in ρ r a Hr Ha)) Hd).
    - intros (a & Ha & Hd). apply (simp_gterm_den ρ a v (wf_in ρ r a Hr Ha)) in Hd.
      exists (simp_gterm a). split; [| done]. split; [by exists a |]. destruct Hd as [Hg _].
      unfold possible. destruct (fst (simp_gterm a)) as [[]| | | | | | | | | | | | | | | | |]; done.
  Qed.

  (** Combine the alternatives where anything is possible, so that a condition
  always has at most one alternative. *)
  Fixpoint split_tops (r : Raw.raw) : option exp * Raw.raw :=
    match r with
    | [] => (None, [])
    | a :: r =>
        let '(g, s) := split_tops r in
        match snd a with
        | None => (Some (match g with None => fst a | Some h => Or (fst a) h end), s)
        | Some _ => (g, a :: s)
        end
    end.

  Definition merge_tops (r : Raw.raw) : Raw.raw :=
    match split_tops r with (None, s) => s | (Some g, s) => (g, None) :: s end.

  Lemma split_tops_ok ρ r : Forall (wf_gterm ρ) r →
    let '(g, s) := split_tops r in
    Forall (wf_gterm ρ) s ∧ (∀ h, g = Some h → has_sort ρ h SBool) ∧
    ∀ v, Raw.den ρ r v ↔ (∃ h, g = Some h ∧ holds ρ h) ∨ Raw.den ρ s v.
  Proof.
    induction 1 as [| a r Ha _ IH]; simpl.
    - split; [constructor |]. split; [done |]. intros v. split; [by intros (? & [] & _) |]. by intros [(? & ? & _) | (? & [] & _)].
    - destruct (split_tops r) as [g s]. destruct IH as (Hs & Hg & Hden).
      assert (Hcons : ∀ v, Raw.den ρ (a :: r) v ↔ gterm_den ρ a v ∨ Raw.den ρ r v)
        by (intros v; unfold Raw.den; simpl; naive_solver).
      destruct a as [ga [x|]]; simpl.
      + split; [by constructor |]. split; [done |]. intros v. rewrite Hcons, Hden. unfold Raw.den. simpl. naive_solver.
      + destruct Ha as [Hga _]. simpl in Hga. split; [done |]. split.
        * intros h [= <-]. destruct g as [h|]; [apply sort_or; auto | done].
        * intros v. rewrite Hcons, Hden. unfold gterm_den. simpl. destruct g as [h|].
          -- assert (Ho : holds ρ (Or ga h) ↔ holds ρ ga ∨ holds ρ h) by (apply holds_or; apply sort_bool; auto).
             split.
             ++ intros [[? _] | [(? & [= <-] & ?) | ?]]; [left | left | by right]; (eexists; split; [done | apply Ho; auto]).
             ++ intros [(? & [= <-] & [? | ?]%Ho) | ?]; [by left | right; left; eauto | by right; right].
          -- split; [intros [[? _] | [(? & ? & _) | ?]]; [left; eauto | done | by right] |].
             intros [(? & [= <-] & ?) | ?]; [by left | by right; right].
  Qed.

  Definition simp_raw (r : Raw.raw) : Raw.raw := merge_tops (prune r).

  Lemma simp_raw_wf r : Raw.wf r → Raw.wf (simp_raw r).
  Proof.
    intros H ρ. pose proof (split_tops_ok ρ _ (prune_wf r H ρ)) as Hs. unfold simp_raw, merge_tops.
    destruct (split_tops _) as [[g|] s]; destruct Hs as (Hs & Hg & _); [| done].
    constructor; [| done]. split; [by apply Hg | done].
  Qed.

  Lemma simp_raw_den ρ r v : Raw.wf r → Raw.den ρ (simp_raw r) v ↔ Raw.den ρ r v.
  Proof.
    intros H. rewrite <- (prune_den ρ r v H).
    pose proof (split_tops_ok ρ _ (prune_wf r H ρ)) as Hs. unfold simp_raw, merge_tops.
    destruct (split_tops _) as [[g|] s]; destruct Hs as (_ & _ & Hden); rewrite Hden.
    - unfold Raw.den, gterm_den. simpl. split.
      + intros (a & [<- | Ha] & Hg & Hd); [left; eauto | right; eauto].
      + intros [(? & [= <-] & Hg) | (a & Ha & Hd)]; [exists (g, None); split; [by left | done] | exists a; split; [by right | exact Hd]].
    - split; [by right | intros [(? & ? & _) | ?]; done].
  Qed.

  (** ** Lifting operations

  An operation on raw values can be lifted if it keeps them well sorted, and its
  meaning is a function of the meaning of its arguments. *)
  Record op1 := {
    o1 : Raw.raw → Raw.raw;
    o1_wf : ∀ r, Raw.wf r → Raw.wf (o1 r);
    o1_den : (result → Prop) → env → result → Prop;
    o1_ext : ∀ ρ P P', (∀ d, P d ↔ P' d) → ∀ v, o1_den P ρ v → o1_den P' ρ v;
    o1_ok : ∀ ρ r v, Raw.wf r → Raw.den ρ (o1 r) v ↔ o1_den (Raw.den ρ r) ρ v }.

  Definition raw1 (o : op1) (r : Raw.t) : Raw.t := exist _ (simp_raw (o1 o (`r))) (simp_raw_wf _ (o1_wf o _ (proj2_sig r))).

  Lemma raw1_equiv o r s : Raw.equiv r s → Raw.equiv (raw1 o r) (raw1 o s).
  Proof.
    intros E ρ v. simpl. rewrite !simp_raw_den, !(o1_ok o) by (done || apply proj2_sig || (apply o1_wf; apply proj2_sig)).
    split; apply o1_ext; intros d; [| symmetry]; by apply E.
  Qed.

  Definition lift1 (o : op1) : t → t := lift (λ r, mk (raw1 o r)) (λ r s E, mk_eq _ _ (raw1_equiv o r s E)).

  Lemma denP_lift1 o ρ v x : denP ρ v (lift1 o x) ↔ o1_den o (λ d, denP ρ d x) ρ v.
  Proof.
    revert x. refine (Q.ind _ _); intros r. unfold lift1. rewrite lift_mk, denP_mk. simpl.
    rewrite simp_raw_den, (o1_ok o) by (done || apply proj2_sig || (apply o1_wf; apply proj2_sig)).
    split; apply o1_ext; intros d; by rewrite denP_mk.
  Qed.

  Record op2 := {
    o2 : Raw.raw → Raw.raw → Raw.raw;
    o2_wf : ∀ r s, Raw.wf r → Raw.wf s → Raw.wf (o2 r s);
    o2_den : (result → Prop) → (result → Prop) → result → Prop;
    o2_ext : ∀ P P' R R', (∀ d, P d ↔ P' d) → (∀ d, R d ↔ R' d) → ∀ v, o2_den P R v → o2_den P' R' v;
    o2_ok : ∀ ρ r s v, Raw.wf r → Raw.wf s → Raw.den ρ (o2 r s) v ↔ o2_den (Raw.den ρ r) (Raw.den ρ s) v }.

  Definition raw2 (o : op2) (r s : Raw.t) : Raw.t :=
    exist _ (simp_raw (o2 o (`r) (`s))) (simp_raw_wf _ (o2_wf o _ _ (proj2_sig r) (proj2_sig s))).

  Lemma raw2_equiv o r r' s s' : Raw.equiv r r' → Raw.equiv s s' → Raw.equiv (raw2 o r s) (raw2 o r' s').
  Proof.
    intros E F ρ v. simpl. rewrite !simp_raw_den, !(o2_ok o) by (done || apply proj2_sig || (apply o2_wf; apply proj2_sig)).
    pose proof (E ρ) as E'. pose proof (F ρ) as F'.
    split; apply o2_ext; intros d; first [exact (E' d) | exact (F' d) | symmetry; first [exact (E' d) | exact (F' d)]].
  Qed.

  Lemma equiv_refl r : Raw.equiv r r. Proof. by intros ??. Qed.

  Lemma lift2_ok o y r r' : Raw.equiv r r' →
    lift (λ s, mk (raw2 o r s)) (λ s s' E, mk_eq _ _ (raw2_equiv o r r s s' (equiv_refl r) E)) y =
    lift (λ s, mk (raw2 o r' s)) (λ s s' E, mk_eq _ _ (raw2_equiv o r' r' s s' (equiv_refl r') E)) y.
  Proof. intros E. revert y. refine (Q.ind _ _); intros s. rewrite !lift_mk. by apply mk_eq, raw2_equiv, equiv_refl. Qed.

  Definition lift2 (o : op2) (x y : t) : t :=
    lift (λ r, lift (λ s, mk (raw2 o r s)) (λ s s' E, mk_eq _ _ (raw2_equiv o r r s s' (equiv_refl r) E)) y) (lift2_ok o y) x.

  Lemma denP_lift2 o ρ v x y :
    denP ρ v (lift2 o x y) ↔ o2_den o (λ d, denP ρ d x) (λ d, denP ρ d y) v.
  Proof.
    revert x. refine (Q.ind _ _); intros r. revert y. refine (Q.ind _ _); intros s.
    unfold lift2. rewrite !lift_mk, denP_mk. simpl. rewrite simp_raw_den, (o2_ok o) by (done || apply proj2_sig || (apply o2_wf; apply proj2_sig)).
    split; apply o2_ext; intros d; by rewrite denP_mk.
  Qed.

  Lemma wf_map f r : (∀ ρ a, wf_gterm ρ a → wf_gterm ρ (f a)) → Raw.wf r → Raw.wf (map f r).
  Proof. intros H Hr ρ. pose proof (Hr ρ) as F. clear Hr. induction F; cbn [map]; constructor; auto. Qed.

  Lemma wf_map2 f r s : (∀ ρ a b, wf_gterm ρ a → wf_gterm ρ b → wf_gterm ρ (f a b)) → Raw.wf r → Raw.wf s → Raw.wf (map2 f r s).
  Proof.
    intros H Hr Hs ρ. specialize (Hr ρ). specialize (Hs ρ). rewrite Forall_forall in *.
    unfold map2. intros c. rewrite in_flat_map. setoid_rewrite in_map_iff.
    intros (a & Ha & b & <- & Hb). apply H; auto.
  Qed.

  (** ** Lattice operations *)
  Program Definition op_join : op2 := {| o2 := app; o2_den := λ P Q v, P v ∨ Q v |}.

  Next Obligation. intros r s Hr Hs ρ. apply Forall_app. auto. Qed.

  Next Obligation. naive_solver. Qed.

  Next Obligation. intros. apply den_join. Qed.

  Program Definition op_meet : op2 := {| o2 := map2 gterm_meet; o2_den := λ P Q v, P v ∧ Q v |}.

  Next Obligation.
    intros r s. apply wf_map2. intros ρ [g [x|]] [h [y|]] [Hg Hx] [Hh Hy]; split; simpl in *; try done;
      repeat apply sort_and; try done. by apply sort_unify.
  Qed.

  Next Obligation. naive_solver. Qed.

  Next Obligation. intros. apply den_meet. Qed.

  Lemma wf_one ρ x : (match x with None => True | Some x => wf_sterm ρ x end) → Forall (wf_gterm ρ) [(Bool_lit true, x)].
  Proof. intros. repeat constructor; [apply sort_lit | done]. Qed.

  Definition join := lift2 op_join.

  Definition meet := lift2 op_meet.

  Definition of_raw (r : Raw.raw) (H : Raw.wf r) : t := mk (exist _ r H).

  Lemma wf_top : Raw.wf [(Bool_lit true, None)]. Proof. intros ρ. by apply wf_one. Qed.

  Lemma wf_nil : Raw.wf []. Proof. intros ρ. constructor. Qed.

  Definition top : t := of_raw _ wf_top.

  Definition bot : t := of_raw _ wf_nil.

  Lemma denP_top ρ v : denP ρ v top ↔ True.
  Proof. unfold top, of_raw. rewrite denP_mk. split; [done |]. intros _. eexists. split; [by left | done]. Qed.

  Lemma denP_bot ρ v : denP ρ v bot ↔ False.
  Proof. unfold bot, of_raw. rewrite denP_mk. split; [by intros (? & [] & _) | done]. Qed.

  Ltac law := intros; apply ext; intros; unfold join, meet;
    repeat (rewrite denP_lift2; cbn [o2_den op_join op_meet]); rewrite ?denP_top, ?denP_bot; tauto.

  Lemma join_comm : ∀ x y, join x y = join y x. Proof. law. Qed.

  Lemma join_assoc : ∀ x y z, join x (join y z) = join (join x y) z. Proof. law. Qed.

  Lemma meet_comm : ∀ x y, meet x y = meet y x. Proof. law. Qed.

  Lemma meet_assoc : ∀ x y z, meet x (meet y z) = meet (meet x y) z. Proof. law. Qed.

  Lemma absorption_join_meet : ∀ x y, join x (meet x y) = x. Proof. law. Qed.

  Lemma absorption_meet_join : ∀ x y, meet x (join x y) = x. Proof. law. Qed.

  Lemma join_id : ∀ x, join x bot = x. Proof. law. Qed.

  Lemma meet_id : ∀ x, meet x top = x. Proof. law. Qed.

  (** *** Comparison

  Whether every possible value of one alternative, or of all of them, is also
  possible for [s], as a formula. *)
  Definition big_or (es : list exp) : exp := fold_right Or (Bool_lit false) es.

  Definition big_and (es : list exp) : exp := fold_right And (Bool_lit true) es.

  Lemma big_or_sort ρ es : Forall (λ e, has_sort ρ e SBool) es → has_sort ρ (big_or es) SBool.
  Proof. induction 1; simpl; [apply sort_lit | by apply sort_or]. Qed.

  Lemma big_and_sort ρ es : Forall (λ e, has_sort ρ e SBool) es → has_sort ρ (big_and es) SBool.
  Proof. induction 1; simpl; [apply sort_lit | by apply sort_and]. Qed.

  Lemma big_or_holds ρ es : Forall (λ e, has_sort ρ e SBool) es → holds ρ (big_or es) ↔ ∃ e, In e es ∧ holds ρ e.
  Proof.
    induction 1 as [| e es He Hes IH]; simpl; [split; [by intros ?%holds_false | by intros (? & [] & _)] |].
    rewrite holds_or by (apply sort_bool; [done || by apply big_or_sort]). rewrite IH. naive_solver.
  Qed.

  Lemma big_and_holds ρ es : holds ρ (big_and es) ↔ ∀ e, In e es → holds ρ e.
  Proof.
    induction es as [| e es IH]; simpl; [split; done |]. rewrite holds_and, IH. naive_solver.
  Qed.

  Definition gterm_has (a b : gterm) : exp :=
    match snd a, snd b with
    | _, None => fst b
    | None, Some _ => Bool_lit false
    | Some x, Some y => And (fst b) (unify x y)
    end.

  Definition gterm_incl (s : Raw.raw) (a : gterm) : exp := Or (Not (fst a)) (big_or (map (gterm_has a) s)).

  Definition incl (r s : Raw.raw) : exp := big_and (map (gterm_incl s) r).

  Lemma gterm_has_sort ρ a b : wf_gterm ρ a → wf_gterm ρ b → has_sort ρ (gterm_has a b) SBool.
  Proof.
    destruct a as [g [x|]], b as [h [y|]]; intros [Hg Hx] [Hh Hy]; unfold gterm_has; simpl in *; try done;
      [| apply sort_lit]. apply sort_and; [done | by apply sort_unify].
  Qed.

  Lemma gterms_has_sort ρ a s : wf_gterm ρ a → Forall (wf_gterm ρ) s → Forall (λ e, has_sort ρ e SBool) (map (gterm_has a) s).
  Proof. intros Ha. induction 1; simpl; constructor; [by apply gterm_has_sort | done]. Qed.

  Lemma gterm_incl_sort ρ s a : wf_gterm ρ a → Forall (wf_gterm ρ) s → has_sort ρ (gterm_incl s a) SBool.
  Proof. intros Ha Hs. apply sort_or; [apply sort_not, Ha | by apply big_or_sort, gterms_has_sort]. Qed.

  Lemma incl_sort ρ r s : Forall (wf_gterm ρ) r → Forall (wf_gterm ρ) s → has_sort ρ (incl r s) SBool.
  Proof. intros Hr Hs. apply big_and_sort. induction Hr; simpl; constructor; [by apply gterm_incl_sort | done]. Qed.

  Lemma gterm_incl_holds ρ s a : wf_gterm ρ a → Forall (wf_gterm ρ) s →
    holds ρ (gterm_incl s a) ↔ ∀ v, gterm_den ρ a v → Raw.den ρ s v.
  Proof.
    intros Ha Hs. unfold gterm_incl.
    rewrite holds_or by (apply sort_bool; first [apply sort_not, Ha | by apply big_or_sort, gterms_has_sort]).
    rewrite big_or_holds by (by apply gterms_has_sort). setoid_rewrite in_map_iff.
    destruct (sort_bool _ _ (proj1 Ha)) as [bg Hbg]. rewrite holds_not. split.
    - intros [Hg | (e & (b & <- & Hb) & He)] v [Hv Hd]; [unfold holds in Hv; congruence |].
      exists b. split; [done |]. destruct a as [g [x|]], b as [h [y|]]; unfold gterm_has in He; simpl in *; try done.
      + apply holds_and in He as [Hh Hu]. apply unify_holds in Hu as (d & Hdx & Hdy).
        destruct Hd as (d' & -> & Hd'). split; [done |]. exists d. split; [congruence | done].
    - intros H. destruct bg; [right | by left].
      destruct (gterm_den_inhabited ρ a Ha Hbg) as (v & Hv & Hmax). destruct (H v Hv) as (b & Hb & Hbv).
      exists (gterm_has a b). split; [by exists b |].
      destruct a as [g [x|]], b as [h [y|]]; unfold gterm_has; destruct Hbv as [Hh Hbv]; simpl in *; try done.
      + destruct Hv as (_ & d & -> & Hdx). destruct Hbv as (d' & [= <-] & Hdy).
        apply holds_and. split; [done |]. apply unify_holds. by exists d.
      + rewrite (Hmax eq_refl) in Hbv. by destruct Hbv as (? & ? & _).
  Qed.

  Lemma incl_holds ρ r s : Forall (wf_gterm ρ) r → Forall (wf_gterm ρ) s →
    holds ρ (incl r s) ↔ ∀ v, Raw.den ρ r v → Raw.den ρ s v.
  Proof.
    intros Hr Hs. unfold incl. rewrite big_and_holds. setoid_rewrite in_map_iff. split.
    - intros H v (a & Ha & Hv). assert (Hwf : wf_gterm ρ a) by (rewrite Forall_forall in Hr; by apply Hr).
      apply (gterm_incl_holds ρ s a Hwf Hs); [| done]. apply H. eauto.
    - intros H e (a & <- & Ha). assert (Hwf : wf_gterm ρ a) by (rewrite Forall_forall in Hr; by apply Hr).
      apply (gterm_incl_holds ρ s a Hwf Hs). intros v Hv. apply H. by exists a.
  Qed.

  (** This is the only use of the solver. *)
  Definition rleb (r s : Raw.t) : bool := O.valid (opt (incl (`r) (`s))).

  Lemma rleb_spec r s :
    rleb r s = true ↔ ∀ ρ v, Raw.den ρ (`r) v → Raw.den ρ (`s) v.
  Proof.
    unfold rleb. assert (Hs : ∀ ρ, has_sort ρ (incl (`r) (`s)) SBool)
      by (intros ρ; apply incl_sort; [exact (proj2_sig r ρ) | exact (proj2_sig s ρ)]).
    rewrite O.valid_spec by (intros ρ; by apply has_sort_opt, Hs). split.
    - intros H ρ v. apply (incl_holds ρ _ _ (proj2_sig r ρ) (proj2_sig s ρ)).
      eapply holds_opt; [by apply Hs | by apply H].
    - intros H ρ. eapply holds_opt; [by apply Hs |].
      apply (incl_holds ρ _ _ (proj2_sig r ρ) (proj2_sig s ρ)). auto.
  Qed.

  Lemma rleb_equiv r r' s s' : Raw.equiv r r' → Raw.equiv s s' → rleb r s = rleb r' s'.
  Proof.
    intros E F. apply Bool.eq_iff_eq_true. rewrite !rleb_spec.
    split; intros H ρ v Hv; [apply (F ρ v), (H ρ v), (E ρ v) | apply (F ρ v), (H ρ v), (E ρ v)]; done.
  Qed.

  Lemma leb_ok y r r' : Raw.equiv r r' →
    lift (λ s, rleb r s) (λ s s' E, rleb_equiv r r s s' (equiv_refl r) E) y =
    lift (λ s, rleb r' s) (λ s s' E, rleb_equiv r' r' s s' (equiv_refl r') E) y.
  Proof. intros E. revert y. refine (Q.ind _ _); intros s. rewrite !lift_mk. by apply rleb_equiv, equiv_refl. Qed.

  Definition leb (x y : t) : bool :=
    lift (λ r, lift (λ s, rleb r s) (λ s s' E, rleb_equiv r r s s' (equiv_refl r) E) y) (leb_ok y) x.

  Lemma leb_den x y : leb x y = true ↔ ∀ ρ v, denP ρ v x → denP ρ v y.
  Proof.
    revert x. refine (Q.ind _ _); intros r. revert y. refine (Q.ind _ _); intros s.
    unfold leb. rewrite !lift_mk, rleb_spec. split.
    - intros H ρ v. rewrite !denP_mk. auto.
    - intros H ρ v. specialize (H ρ v). by rewrite !denP_mk in H.
  Qed.

  Definition le (x y : t) : Prop := y = join x y.

  Lemma le_den x y : le x y ↔ ∀ ρ v, denP ρ v x → denP ρ v y.
  Proof.
    unfold le. split.
    - intros H ρ v Hv. rewrite H. unfold join. rewrite denP_lift2. by left.
    - intros H. apply ext. intros ρ v. unfold join. rewrite denP_lift2. cbn [o2_den op_join]. naive_solver.
  Qed.

  Lemma leb_le : ∀ x y, leb x y = true ↔ le x y. Proof. intros. by rewrite leb_den, le_den. Qed.

  Lemma le_join_def : ∀ x y, le x y ↔ y = join x y. Proof. done. Qed.

  (** ** Functions on structures *)

  (** What a function on known structures returns. [Nothing] is for when there
  is no result, and [Unknown] for when we can't represent it. *)
  Inductive outcome := Unknown | Nothing | Is (d : dval).

  Definition out_den (o : outcome) (v : result) : Prop :=
    match o with Unknown => True | Nothing => False | Is d => v = Some d end.

  Definition guard (g : exp) (a : gterm) : gterm := (And g (fst a), snd a).

  Lemma guard_den ρ g a v : gterm_den ρ (guard g a) v ↔ holds ρ g ∧ gterm_den ρ a v.
  Proof. unfold gterm_den, guard. simpl. rewrite holds_and. tauto. Qed.

  Lemma guard_wf ρ g a : has_sort ρ g SBool → wf_gterm ρ a → wf_gterm ρ (guard g a).
  Proof. intros ? [? ?]. split; [by apply sort_and | done]. Qed.

  Definition unknown : gterm := (Bool_lit true, None).

  Lemma unknown_den ρ v : gterm_den ρ unknown v. Proof. done. Qed.

  Lemma unknown_wf ρ : wf_gterm ρ unknown. Proof. split; [apply sort_lit | done]. Qed.

  (** A symbolic function on structures, with its meaning. [f_ok] makes the
  result depend only on what the argument evaluates to, which is what lets us
  lift it to values. *)
  Record fn1 := {
    f_sym : sterm → gterm;
    f_sem : dval → outcome;
    f_wf : ∀ ρ x, wf_sterm ρ x → wf_gterm ρ (f_sym x);
    f_ok : ∀ ρ x d, wf_sterm ρ x → eval_sterm ρ x = Some d →
      ∀ v, gterm_den ρ (f_sym x) v ↔ out_den (f_sem d) v }.

  Definition sem1 (f : fn1) (a : result) : outcome := match a with Some d => f_sem f d | None => Unknown end.

  Definition gterm1 (f : fn1) (a : gterm) : gterm :=
    match snd a with Some x => guard (fst a) (f_sym f x) | None => a end.

  Lemma gterm1_den f ρ a v : wf_gterm ρ a →
    gterm_den ρ (gterm1 f a) v ↔ ∃ r, gterm_den ρ a r ∧ out_den (sem1 f r) v.
  Proof.
    intros [Hg Hx]. destruct a as [g [x|]]; unfold gterm1; simpl in *.
    - rewrite guard_den. destruct (wf_sterm_eval ρ x Hx) as [d Hd]. rewrite (f_ok f ρ x d) by done.
      unfold gterm_den. simpl. split; [intros [? ?]; exists (Some d); eauto |].
      intros (r & (? & d' & -> & Hd') & ?). rewrite Hd in Hd'. by injection Hd' as <-.
    - unfold gterm_den. simpl. split; [intros [? _]; by exists None | by intros (? & [? _] & _)].
  Qed.

  Program Definition op_fn1 (f : fn1) : op1 :=
    {| o1 := map (gterm1 f); o1_den := λ P _ v, ∃ r, P r ∧ out_den (sem1 f r) v |}.

  Next Obligation.
    intros f r. apply wf_map. intros ρ [g [x|]] [Hg Hx]; [| done]. apply guard_wf; [done |]. by apply (f_wf f).
  Qed.

  Next Obligation. naive_solver. Qed.

  Next Obligation.
    intros f ρ r v Hr. rewrite den_map. unfold Raw.den. split.
    - intros (a & Ha & Hd). apply gterm1_den in Hd as (x & ? & ?); [| by eapply wf_in]. eauto.
    - intros (x & (a & Ha & ?) & ?). exists a. split; [done |]. apply gterm1_den; [by eapply wf_in | eauto].
  Qed.

  Definition apply1 (f : fn1) : t → t := lift1 (op_fn1 f).

  (** The meaning of applying a function is to apply it to each possible value. *)
  Lemma apply1_den f ρ v x : denP ρ v (apply1 f x) ↔ ∃ r, denP ρ r x ∧ out_den (sem1 f r) v.
  Proof. unfold apply1. by rewrite denP_lift1. Qed.

  Record fn2 := {
    h_sym : sterm → sterm → gterm;
    h_sem : dval → dval → outcome;
    h_wf : ∀ ρ x y, wf_sterm ρ x → wf_sterm ρ y → wf_gterm ρ (h_sym x y);
    h_ok : ∀ ρ x y d e, wf_sterm ρ x → wf_sterm ρ y → eval_sterm ρ x = Some d → eval_sterm ρ y = Some e →
      ∀ v, gterm_den ρ (h_sym x y) v ↔ out_den (h_sem d e) v }.

  Definition sem2 (f : fn2) (a b : result) : outcome :=
    match a, b with Some d, Some e => h_sem f d e | _, _ => Unknown end.

  Definition gterm2 (f : fn2) (a b : gterm) : gterm :=
    guard (And (fst a) (fst b)) (match snd a, snd b with Some x, Some y => h_sym f x y | _, _ => unknown end).

  Lemma gterm2_den f ρ a b v : wf_gterm ρ a → wf_gterm ρ b →
    gterm_den ρ (gterm2 f a b) v ↔ ∃ r s, gterm_den ρ a r ∧ gterm_den ρ b s ∧ out_den (sem2 f r s) v.
  Proof.
    intros Ha Hb. unfold gterm2. rewrite guard_den, holds_and. split.
    - intros [[Hg Hh] Hv].
      destruct (gterm_den_inhabited ρ a Ha Hg) as (r & Hr & _), (gterm_den_inhabited ρ b Hb Hh) as (s & Hs & _).
      destruct a as [g [x|]], b as [h [y|]]; simpl in *;
        [| exists r, None; by destruct r | by exists None, s | by exists None, None].
      destruct Hr as (_ & d & -> & Hd), Hs as (_ & e & -> & He).
      exists (Some d), (Some e). destruct Ha, Hb. simpl. rewrite <- (h_ok f ρ x y d e) by done.
      split; [split; [done | by exists d] |]. split; [split; [done | by exists e] | exact Hv].
    - intros (r & s & [Hg Hr] & [Hh Hs] & Hv). split; [done |].
      destruct a as [g [x|]], b as [h [y|]]; simpl in *; try apply unknown_den.
      destruct Hr as (d & -> & Hd), Hs as (e & -> & He). destruct Ha, Hb. by rewrite (h_ok f ρ x y d e).
  Qed.

  Program Definition op_fn2 (f : fn2) : op2 :=
    {| o2 := map2 (gterm2 f); o2_den := λ P R v, ∃ r s, P r ∧ R s ∧ out_den (sem2 f r s) v |}.

  Next Obligation.
    intros f r s. apply wf_map2. intros ρ [g [x|]] [h [y|]] [Hg Hx] [Hh Hy]; apply guard_wf;
      try (by apply sort_and); try apply unknown_wf. by apply (h_wf f).
  Qed.

  Next Obligation. naive_solver. Qed.

  Next Obligation.
    intros f ρ r s v Hr Hs. rewrite den_map2. unfold Raw.den. split.
    - intros (a & b & Ha & Hb & Hd). apply gterm2_den in Hd as (x & y & ? & ? & ?); [| by apply (wf_in ρ r) | by apply (wf_in ρ s)]. eauto 10.
    - intros (x & y & (a & Ha & ?) & (b & Hb & ?) & ?). exists a, b. split; [done |]. split; [done |].
      apply gterm2_den; [by apply (wf_in ρ r) | by apply (wf_in ρ s) | eauto 10].
  Qed.

  Definition apply2 (f : fn2) : t → t → t := lift2 (op_fn2 f).

  Lemma apply2_den f ρ v x y :
    denP ρ v (apply2 f x y) ↔ ∃ r s, denP ρ r x ∧ denP ρ s y ∧ out_den (sem2 f r s) v.
  Proof. unfold apply2. by rewrite denP_lift2. Qed.

  Lemma one_den ρ x d v : eval_sterm ρ x = Some d → gterm_den ρ (Bool_lit true, Some x) v ↔ v = Some d.
  Proof. intros H. unfold gterm_den. simpl. rewrite H. split; [by intros (_ & ? & -> & [= ->]) | intros ->; split; eauto]. done. Qed.

  (** *** Building and inspecting structures *)
  Program Definition fn_cons : fn2 := {|
    h_sym := λ x y, match y with Node g cs => (Bool_lit true, Some (Node g (x :: cs))) | _ => unknown end;
    h_sem := λ d e, match e with Node g ds => Is (Node g (d :: ds)) | _ => Unknown end |}.

  Next Obligation.
    intros ρ x [[ct e] | g cs] Hx Hy; [apply unknown_wf |]. split; [apply sort_lit |].
    inversion Hy; subst. constructor. by constructor.
  Qed.

  Next Obligation.
    intros ρ x [[ct e] | g cs] d d' _ _ Hx Hy v;
      [apply eval_leaf in Hy as (s & -> & _) | apply eval_node in Hy as (ds & -> & Hds)]; [done |].
    apply one_den, eval_node. eexists. split; [done |]. by constructor.
  Qed.

  (** Tuples, lists, vectors, constructors and records. *)
  Lemma wf_node0 g : Raw.wf [(Bool_lit true, Some (Node g []))].
  Proof. intros ρ. apply wf_one. constructor. constructor. Qed.

  Definition node (g : tag) (xs : list t) : t := fold_right (apply2 fn_cons) (of_raw _ (wf_node0 g)) xs.

  Definition tuple (xs : list t) : t := node T_tuple xs.

  (** *** Rearranging structures

  Operations that build a new structure out of parts of an existing one are
  described by templates. The leaves of a template are paths into the
  argument, or boolean constants. *)
  Definition tmpl : Set := tree (list nat + bool).

  Fixpoint lookup_path {L} (p : list nat) (x : tree L) : option (tree L) :=
    match p with
    | [] => Some x
    | i :: p =>
        match x with
        | Node _ cs => match nth_error cs i with Some c => lookup_path p c | None => None end
        | Leaf _ => None
        end
    end.

  Fixpoint inst {L : Set} (lit : bool → L) (x : tree L) (m : tmpl) : option (tree L) :=
    match m with
    | Leaf (inl p) => lookup_path p x
    | Leaf (inr b) => Some (Leaf (lit b))
    | Node g ms => option_map (Node g) (option_all (map (inst lit x) ms))
    end.

  Definition sym_lit (b : bool) : ctyp * exp := (CT_bool, Bool_lit b).

  Definition sem_lit (b : bool) : ctyp * sval := (CT_bool, Bool b).

  (** What a template can depend on. The type of an integer constant includes
  its value. *)
  Fixpoint shape {L : Set} (x : tree (ctyp * L)) : tree ctyp :=
    match x with Leaf (ct, _) => Leaf ct | Node g cs => Node g (map shape cs) end.

  Lemma shape_eval ρ x d : eval_sterm ρ x = Some d → shape d = shape x.
  Proof.
    revert d. induction x as [[ct e] | g cs IH] using tree_ind'; intros d Hd.
    - by apply eval_leaf in Hd as (s & -> & _).
    - apply eval_node in Hd as (ds & -> & Hds). simpl. f_equal.
      revert ds Hds. induction IH as [| c cs Hc _ IH]; intros ds Hds; inversion Hds; subst; simpl; [done |].
      f_equal; [by apply Hc | by apply IH].
  Qed.

  Lemma lookup_path_eval ρ p : ∀ x d, eval_sterm ρ x = Some d →
    match lookup_path p x with
    | Some y => ∃ e, lookup_path p d = Some e ∧ eval_sterm ρ y = Some e
    | None => lookup_path p d = None
    end.
  Proof.
    induction p as [| i p IH]; intros x d Hd; simpl; [by exists d |].
    destruct x as [[ct e] | g cs]; [by apply eval_leaf in Hd as (s & -> & _) |].
    apply eval_node in Hd as (ds & -> & Hds). revert i.
    induction Hds as [| c d cs ds Hc _ IHds]; intros [| i]; simpl; [done.. | by apply IH | apply IHds].
  Qed.

  Lemma lookup_path_wf ρ p : ∀ x y, wf_sterm ρ x → lookup_path p x = Some y → wf_sterm ρ y.
  Proof.
    induction p as [| i p IH]; intros x y Hx; simpl; [by intros [= <-] |].
    destruct x as [| g cs]; [done |]. inversion Hx as [| ? ? Hcs]; subst.
    destruct (nth_error cs i) as [c|] eqn:E; [| done]. apply IH.
    rewrite Forall_forall in Hcs. by eapply Hcs, nth_error_In.
  Qed.

  Lemma inst_eval ρ x d m : eval_sterm ρ x = Some d →
    match inst sym_lit x m with
    | Some y => ∃ e, inst sem_lit d m = Some e ∧ eval_sterm ρ y = Some e
    | None => inst sem_lit d m = None
    end.
  Proof.
    intros Hd. induction m as [[p | b] | g ms IH] using tree_ind'; simpl.
    - by apply lookup_path_eval.
    - eexists. split; done.
    - assert (H : match option_all (map (inst sym_lit x) ms) with
                  | Some ys => ∃ es, option_all (map (inst sem_lit d) ms) = Some es ∧
                      Forall2 (λ y e, eval_sterm ρ y = Some e) ys es
                  | None => option_all (map (inst sem_lit d) ms) = None
                  end).
      { rewrite !option_all_is_alt. induction IH as [| m ms Hm _ IH]; simpl; [by exists [] |].
        destruct (inst sym_lit x m) as [y|]; [| by rewrite Hm]. destruct Hm as (e & -> & He).
        destruct (option_all_alt _) as [ys|]; simpl; [| by rewrite IH].
        destruct IH as (es & -> & Hes). exists (e :: es). split; [done | by constructor]. }
      destruct (option_all (map (inst sym_lit x) ms)) as [ys|]; simpl; [| by rewrite H].
      destruct H as (es & -> & Hes). exists (Node g es). split; [done |]. apply eval_node. eauto.
  Qed.

  Lemma inst_wf ρ x m y : wf_sterm ρ x → inst sym_lit x m = Some y → wf_sterm ρ y.
  Proof.
    intros Hx. revert y. induction m as [[p | b] | g ms IH] using tree_ind'; intros y; simpl.
    - by apply lookup_path_wf.
    - intros [= <-]. constructor. apply sort_lit.
    - destruct (option_all _) as [ys|] eqn:E; [| done]. intros [= <-]. constructor.
      apply option_all_map_Some in E. revert ys E. induction IH as [| m ms Hm _ IH]; intros ys E; inversion E; subst; constructor; auto.
  Qed.

  Program Definition fn_shape (f : tree ctyp → option tmpl) : fn1 := {|
    f_sym := λ x,
      match f (shape x) with
      | Some m => match inst sym_lit x m with Some y => (Bool_lit true, Some y) | None => unknown end
      | None => unknown
      end;
    f_sem := λ d,
      match f (shape d) with
      | Some m => match inst sem_lit d m with Some e => Is e | None => Unknown end
      | None => Unknown
      end |}.

  Next Obligation.
    intros f ρ x Hx. cbv beta. destruct (f _) as [m|]; [| apply unknown_wf].
    destruct (inst _ x m) as [y|] eqn:E; [| apply unknown_wf]. split; [apply sort_lit | by eapply inst_wf].
  Qed.

  Next Obligation.
    intros f ρ x d _ Hd v. cbv beta. rewrite (shape_eval _ _ _ Hd). destruct (f _) as [m|]; [| done].
    pose proof (inst_eval ρ x d m Hd) as H. destruct (inst sym_lit x m) as [y|]; [| by rewrite H].
    destruct H as (e & -> & He). by apply one_den.
  Qed.

  (** Choose between functions based on the shape of the argument. *)
  Program Definition fn_if (c : tree ctyp → bool) (f g : fn1) : fn1 := {|
    f_sym := λ x, if c (shape x) then f_sym f x else f_sym g x;
    f_sem := λ d, if c (shape d) then f_sem f d else f_sem g d |}.

  Next Obligation. intros c f g ρ x Hx. cbv beta. destruct (c _); by apply f_wf. Qed.

  Next Obligation.
    intros c f g ρ x d Hx Hd v. cbv beta. rewrite (shape_eval _ _ _ Hd). destruct (c _); by apply f_ok.
  Qed.

  (** ** Primitives

  A primitive takes a tuple of its arguments. The generator is run on
  variables, and the argument terms are substituted into its output. It never
  sees the terms, so by [eval_subst] the result depends only on their values,
  whatever the generator is and even when its arguments are not valid. *)
  Definition args {L} (x : tree L) : option (list L) :=
    match x with
    | Node T_tuple cs => option_all (map (λ c, match c with Leaf l => Some l | _ => None end) cs)
    | _ => None
    end.

  Lemma args_eval ρ x d : eval_sterm ρ x = Some d →
    match args x with
    | Some ls => ∃ ks, args d = Some ks ∧ map fst ks = map fst ls ∧
        Forall2 (λ e s, eval ρ e = Some s) (map snd ls) (map snd ks)
    | None => args d = None
    end.
  Proof.
    destruct x as [[ct e] | g cs]; intros Hd; [by apply eval_leaf in Hd as (s & -> & _) |].
    apply eval_node in Hd as (ds & -> & Hds). destruct g; try done. simpl. rewrite !option_all_is_alt.
    induction Hds as [| c d cs ds Hc _ IH]; [exists []; by repeat constructor |]. simpl.
    destruct c as [[ct e] | g cs']; [| by apply eval_node in Hc as (? & -> & _)].
    apply eval_leaf in Hc as (s & -> & He).
    destruct (option_all_alt _) as [ls|]; simpl.
    - destruct IH as (ks & -> & Hf & Hs). exists ((ct, s) :: ks). simpl. rewrite Hf. repeat split. by constructor.
    - by rewrite IH.
  Qed.

  Lemma args_wf ρ x ls : wf_sterm ρ x → args x = Some ls → Forall (λ l, has_sort ρ (snd l) (ctyp_sort (fst l))) ls.
  Proof.
    destruct x as [| g cs]; [done |]. inversion 1 as [| ? ? Hcs]; subst. destruct g; try done. simpl.
    rewrite option_all_map_Some. intros Hls. clear H. revert Hcs. induction Hls as [| c l cs ls Hc _ IH]; intros Hcs; [constructor |].
    destruct c; [| done]. injection Hc as ->. inversion Hcs as [| ? ? Hl ?]; subst. constructor; [| by apply IH].
    by inversion Hl.
  Qed.

  (** From the types of the arguments: a condition for there to be a result,
  the type of the result, and the result, in terms of the arguments. Argument
  [n] is the variable [Var n (ctyp_sort ct)], where [ct] is its type. *)
  Record prog := {
    p_run : list ctyp → option (exp * ctyp * exp);
    p_wf : ∀ cts k rt e, p_run cts = Some (k, rt, e) →
      ∀ ρ, has_sort ρ k SBool ∧ has_sort ρ e (ctyp_sort rt) }.

  Definition prog_sem (p : prog) (ks : list (ctyp * sval)) : outcome :=
    match p_run p (map fst ks) with
    | Some (k, rt, e) =>
        match eval (list_env (map snd ks)) k, eval (list_env (map snd ks)) e with
        | Some (Bool true), Some s => Is (Leaf (rt, s))
        | _, _ => Nothing
        end
    | None => Unknown
    end.

  (** Argument terms with their sorts, for [subst]. *)
  Definition arg_terms (ls : list (ctyp * exp)) : list (sort * exp) := map (λ l, (ctyp_sort (fst l), snd l)) ls.

  Lemma arg_terms_eval ρ ls ss :
    Forall (λ l, has_sort ρ (snd l) (ctyp_sort (fst l))) ls →
    Forall2 (λ e s, eval ρ e = Some s) (map snd ls) ss →
    Forall2 (arg_eval ρ) (arg_terms ls) ss.
  Proof.
    intros H. revert ss.
    induction H as [| [ct e] ls (s & Hs & Hsort) _ IH]; intros ss Hss; inversion Hss; subst; constructor; [| by apply IH].
    split; simpl in *; [done | congruence].
  Qed.

  Definition fn_prog_sym (p : prog) (x : sterm) : gterm :=
    match args x with
    | Some ls =>
        match p_run p (map fst ls) with
        | Some (k, rt, e) => (subst (arg_terms ls) k, Some (Leaf (rt, subst (arg_terms ls) e)))
        | None => unknown
        end
    | None => unknown
    end.

  Lemma fn_prog_wf p ρ x : wf_sterm ρ x → wf_gterm ρ (fn_prog_sym p x).
  Proof.
    intros Hx. destruct (wf_sterm_eval ρ x Hx) as [d Hd]. pose proof (args_eval ρ x d Hd) as Ha.
    unfold fn_prog_sym. destruct (args x) as [ls|] eqn:E; [| apply unknown_wf].
    destruct (p_run p _) as [[[k rt] e]|] eqn:F; [| apply unknown_wf].
    destruct Ha as (ks & _ & _ & Hs).
    apply (arg_terms_eval _ _ _ (args_wf _ _ _ Hx E)) in Hs.
    destruct (p_wf p _ _ _ _ F (list_env (map snd ks))) as [(b & Hb & ?) (s & He & ?)].
    split; simpl; [exists b | constructor; exists s]; by rewrite (eval_subst _ _ _ _ Hs).
  Qed.

  Lemma fn_prog_ok p ρ x d : wf_sterm ρ x → eval_sterm ρ x = Some d →
    ∀ v, gterm_den ρ (fn_prog_sym p x) v ↔
         out_den (match args d with Some ks => prog_sem p ks | None => Unknown end) v.
  Proof.
    intros Hx Hd v. pose proof (args_eval ρ x d Hd) as Ha.
    unfold fn_prog_sym. destruct (args x) as [ls|] eqn:E; [| by rewrite Ha].
    destruct Ha as (ks & -> & Hf & Hs). unfold prog_sem. rewrite Hf.
    destruct (p_run p _) as [[[k rt] e]|] eqn:F; [| done].
    apply (arg_terms_eval _ _ _ (args_wf _ _ _ Hx E)) in Hs.
    destruct (p_wf p _ _ _ _ F (list_env (map snd ks))) as [(b & Hb & Hbs) (s & He & _)].
    unfold gterm_den, holds. cbn [fst snd]. rewrite (eval_subst _ _ _ _ Hs), Hb. rewrite He.
    setoid_rewrite eval_leaf. rewrite (eval_subst _ _ _ _ Hs), He.
    destruct b as [[] | |]; try done; simpl; naive_solver.
  Qed.

  Definition fn_prog (p : prog) : fn1 := {|
    f_sym := fn_prog_sym p;
    f_sem := λ d, match args d with Some ks => prog_sem p ks | None => Unknown end;
    f_wf := fn_prog_wf p;
    f_ok := fn_prog_ok p |}.

  (** ** Concrete values *)
  (** Record fields are kept in order, so that records with the same fields have
  the same tag. Later duplicates win. *)
  Fixpoint insert_field {A} (k : Ast.id_aux) (x : A) (fs : list (Ast.id_aux * A)) : list (Ast.id_aux * A) :=
    match fs with
    | [] => [(k, x)]
    | (k', y) :: fs =>
        match Aux.compare k k' with
        | Datatypes.Eq => (k, x) :: fs
        | Datatypes.Lt => (k, x) :: (k', y) :: fs
        | Datatypes.Gt => (k', y) :: insert_field k x fs
        end
    end.

  Definition sort_fields {A} (fs : list (Ast.id_aux * A)) : list (Ast.id_aux * A) :=
    fold_left (λ acc '(k, x), insert_field k x acc) fs [].

  Lemma insert_field_Forall {A} (P : A → Prop) k x fs :
    P x → Forall (λ f, P (snd f)) fs → Forall (λ f, P (snd f)) (insert_field k x fs).
  Proof.
    intros Hx. induction 1 as [| [k' y] fs Hy Hfs IH]; simpl; [by repeat constructor |].
    destruct (Aux.compare k k'); by repeat constructor.
  Qed.

  Lemma sort_fields_Forall {A} (P : A → Prop) fs :
    Forall (λ f, P (snd f)) fs → Forall (λ f, P (snd f)) (sort_fields fs).
  Proof.
    unfold sort_fields. intros H. assert (Hnil : Forall (λ f : Ast.id_aux * A, P (snd f)) []) by constructor.
    revert Hnil. generalize (@nil (Ast.id_aux * A)) as acc.
    induction H as [| [k x] fs Hx _ IH]; intros acc Hacc; simpl; [done |]. by apply IH, insert_field_Forall.
  Qed.

  Fixpoint abst_sterm (v : Ast.value) : sterm :=
    match v with
    | Ast.V_bitvector b => Leaf (CT_fbits b.(bvn_n), Bitvec_lit _ b.(bvn_val))
    | Ast.V_int i => Leaf (CT_constant i, Bitvec_lit (signed_width i) (Z_to_bv _ i))
    | Ast.V_bool b => Leaf (CT_bool, Bool_lit b)
    | Ast.V_vector vs => Node T_vector (map abst_sterm vs)
    | Ast.V_list vs => Node T_list (map abst_sterm vs)
    | Ast.V_tuple vs => Node T_tuple (map abst_sterm vs)
    | Ast.V_ctor c vs => Node (T_ctor (Aux.unwrap c)) (map abst_sterm vs)
    | Ast.V_record fs =>
        let fs := sort_fields (map (λ f, (Aux.unwrap (fst f), abst_sterm (snd f))) fs) in
        Node (T_record (map fst fs)) (map snd fs)
    | Ast.V_unit => Node T_unit []
    | Ast.V_string s => Node (T_string s) []
    | Ast.V_real q => Node (T_real (Qcanon.Q2Qc q)) []
    | Ast.V_ref r => Node (T_ref (Aux.unwrap r)) []
    | Ast.V_member m => Node (T_member (Aux.unwrap m)) []
    end.

  Lemma abst_wf v : Raw.wf [(Bool_lit true, Some (abst_sterm v))].
  Proof.
    intros ρ. apply wf_one. induction v using ValueType.value_ind; simpl; constructor; try (by eexists); try (by constructor).
    5: { rewrite Forall_map. apply (sort_fields_Forall (wf_sterm ρ)). by rewrite Forall_map. }
    all: rewrite Forall_map; done.
  Qed.

  Definition abst (v : AstValue.t) : t := of_raw _ (abst_wf v).

End SymValue.
