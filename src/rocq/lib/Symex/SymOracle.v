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

(** * The solver, and the quotient of symbolic values

This file defines symbolic values and what they mean, then the only assumptions
made for symbolic execution: a solver that decides whether a formula is valid,
and a type of values up to semantic equality. Both are implemented in OCaml.

Variables carry their sorts (see [Var] in [SmtExp]), so being well-sorted does
not depend on which variables have been declared, and everything here
quantifies over all environments. *)

From Stdlib Require Import ZArith String.

From stdpp Require Import base decidable list.

From Sail Require Import Ast.
From Sail Require Import Smt.SmtExp Smt.SmtCtyp Smt.SmtGen.
From Sail Require Import OptionUtil IdUtil.

Inductive tag : Set :=
  | T_unit | T_vector | T_list | T_tuple
  | T_ctor (c : Ast.id_aux) | T_record (fields : list Ast.id_aux)
  | T_ref (r : Ast.id_aux) | T_member (m : Ast.id_aux)
  | T_string (s : string) | T_real (q : Qcanon.Qc).

Global Instance tag_eq_dec : EqDecision tag.
Proof. solve_decision. Defined.

Unset Elimination Schemes.
Inductive tree (L : Set) : Set :=
  | Leaf (l : L)
  | Node (g : tag) (cs : list (tree L)).
Set Elimination Schemes.

Arguments Leaf {_}.
Arguments Node {_}.

Section tree_ind.
  Context {L : Set} (P : tree L → Prop) (HL : ∀ l, P (Leaf l)) (HN : ∀ g cs, Forall P cs → P (Node g cs)).
  Fixpoint tree_ind' (x : tree L) : P x :=
    match x with
    | Leaf l => HL l
    | Node g cs => HN g cs ((fix go cs : Forall P cs :=
        match cs with
        | [] => Forall_nil_2 _
        | c :: cs => Forall_cons_2 _ _ _ (tree_ind' c) (go cs)
        end) cs)
    end.
End tree_ind.

(** Terms are symbolic expression trees. *)
Definition sterm : Set := tree (ctyp * exp).

Unset Elimination Schemes.
Inductive wf_sterm (ρ : env) : sterm → Prop :=
  | wf_leaf ct e : has_sort ρ e (ctyp_sort ct) → wf_sterm ρ (Leaf (ct, e))
  | wf_node g cs : Forall (wf_sterm ρ) cs → wf_sterm ρ (Node g cs).
Set Elimination Schemes.

(** Guarded terms *)
Definition gterm : Set := exp * option sterm.

Definition wf_gterm (ρ : env) (a : gterm) : Prop :=
  has_sort ρ (fst a) SBool ∧ match snd a with None => True | Some x => wf_sterm ρ x end.

(** ** Evaluation *)

Definition dval : Set := tree (ctyp * sval).

Fixpoint eval_sterm (ρ : env) (x : sterm) : option dval :=
  match x with
  | Leaf (ct, e) => option_map (λ s, Leaf (ct, s)) (eval ρ e)
  | Node g cs => option_map (Node g) (option_all (map (eval_sterm ρ) cs))
  end.

Lemma eval_node ρ g cs v :
  eval_sterm ρ (Node g cs) = Some v ↔ ∃ ds, v = Node g ds ∧ Forall2 (λ c d, eval_sterm ρ c = Some d) cs ds.
Proof.
  simpl. setoid_rewrite <- option_all_map_Some. destruct (option_all _); simpl.
  - split; [intros [= <-]; eauto | by intros (? & -> & [= ->])].
  - split; [done | by intros (? & _ & ?)].
Qed.

Lemma eval_leaf ρ ct e v :
  eval_sterm ρ (Leaf (ct, e)) = Some v ↔ ∃ s, v = Leaf (ct, s) ∧ eval ρ e = Some s.
Proof.
  simpl. destruct (eval ρ e); simpl.
  - split; [intros [= <-]; eauto | by intros (? & -> & [= ->])].
  - split; [done | by intros (? & _ & ?)].
Qed.

Lemma wf_sterm_eval ρ x : wf_sterm ρ x → ∃ v, eval_sterm ρ x = Some v.
Proof.
  induction x as [[ct e] | g cs IH] using tree_ind'; inversion 1 as [? ? (s & Hs & _) | ? ? Hcs]; subst.
  - exists (Leaf (ct, s)). apply eval_leaf; eauto.
  - enough (∃ ds, Forall2 (λ c d, eval_sterm ρ c = Some d) cs ds) as [ds Hds]
      by (exists (Node g ds); apply eval_node; eauto).
    clear H. induction IH as [| c cs Hc _ IH]; [by exists [] |].
    inversion Hcs; subst. destruct Hc as [v ?]; [done |]. destruct IH as [vs ?]; [done |].
    exists (v :: vs). by constructor.
Qed.

(** The meaning of a value is a set of [result]s. [None] is in the set only when
nothing is known about the value, so operations can tell that apart from a
value with many possibilities. *)
Definition result : Set := option dval.

Definition gterm_den (ρ : env) (a : gterm) (v : result) : Prop :=
  holds ρ (fst a) ∧
  match snd a with
  | None => True
  | Some x => ∃ d, v = Some d ∧ eval_sterm ρ x = Some d
  end.

(** ** Raw values

Raw values are well-formed lists of guarded alternatives.

Without the well-formedness requirement simplifying a term might change its
meaning, as [opt] may turn an ill-sorted term into a well-sorted one. *)
Module Raw.
  Definition raw : Set := list gterm.

  Definition den (ρ : env) (r : raw) (v : result) : Prop := ∃ a, In a r ∧ gterm_den ρ a v.

  Definition wf (r : raw) : Prop := ∀ ρ, Forall (wf_gterm ρ) r.

  Definition t : Set := { r : raw | wf r }.

  Definition equiv (r s : t) : Prop := ∀ ρ v, den ρ (`r) v ↔ den ρ (`s) v.

  Lemma equiv_equivalence : Equivalence equiv.
  Proof.
    split; [by intros ??? | intros ?? H ρ v; symmetry; apply H | intros ??? H1 H2 ρ v; by rewrite (H1 ρ v)].
  Qed.
End Raw.

(** ** Conditions

A condition is a formula which is true for the executions that we are
considering. *)
Module Cond.
  Definition t : Set := { e : exp | ∀ ρ, has_sort ρ e SBool }.

  Definition equiv (p q : t) : Prop := ∀ ρ, holds ρ (`p) ↔ holds ρ (`q).

  Lemma equiv_equivalence : Equivalence equiv.
  Proof.
    split; [by intros ?? | intros ?? H ρ; symmetry; apply H | intros ??? H1 H2 ρ; by rewrite (H1 ρ)].
  Qed.
End Cond.

(** ** Quotients *)
Module Type SETOID.
  Parameter t : Set.

  Parameter equiv : t → t → Prop.

  Parameter equiv_equivalence : Equivalence equiv.
End SETOID.

(** Raw values or conditions, up to equivalence. [lift] only accepts functions
that respect equivalence, so nothing can depend on which element represents a
class. This makes it safe to implement in OCaml by [mk r = r] and
[lift f = f]. *)
Module Type QUOTIENT (S : SETOID).
  Parameter t : Set.

  Parameter mk : S.t → t.

  Parameter mk_eq : ∀ r s, S.equiv r s → mk r = mk s.

  Parameter ind : ∀ P : t → Prop, (∀ r, P (mk r)) → ∀ x, P x.

  Parameter lift : ∀ {A : Type} (f : S.t → A), (∀ r s, S.equiv r s → f r = f s) → t → A.

  Parameter lift_mk : ∀ A (f : S.t → A) H r, lift f H (mk r) = f r.
End QUOTIENT.

(** ** SMT Solver Oracle *)

Module Type ORACLE.
  (** Whether a formula holds for every value of the variables.  *)
  Parameter valid : exp → bool.

  (** Only the direction where [valid] returns [true] matters for soundness, so
  if the solver gives up it can return [false]. *)
  Parameter valid_spec : ∀ e, (∀ ρ, has_sort ρ e SBool) → valid e = true ↔ ∀ ρ, holds ρ e.
End ORACLE.
