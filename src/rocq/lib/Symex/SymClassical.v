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

(** * Consistency of the assumptions in [SymOracle]

The interfaces can be satisfied using classical logic. This is a separate file
so that these axioms are not included in the extracted code. *)

From Stdlib Require Import ClassicalEpsilon PropExtensionality FunctionalExtensionality.

From stdpp Require Import base tactics.

From Sail Require Import Smt.SmtExp Smt.SmtGen.
From Sail Require Import Symex.SymOracle.

Module ClassicalOracle <: ORACLE.
  Definition valid (e : exp) : bool :=
    if excluded_middle_informative (∀ ρ, holds ρ e) then true else false.
  Lemma valid_spec e : (∀ ρ, has_sort ρ e SBool) → valid e = true ↔ ∀ ρ, holds ρ e.
  Proof. intros _. unfold valid. destruct (excluded_middle_informative _); split; done. Qed.
End ClassicalOracle.

Module ClassicalQuotient (S : SETOID) <: QUOTIENT S.
  Local Existing Instance S.equiv_equivalence.

  Definition canon (r : S.t) : S.t := epsilon (inhabits r) (λ s, S.equiv s r).
  Lemma canon_equiv r : S.equiv (canon r) r.
  Proof. unfold canon. apply epsilon_spec. by exists r. Qed.
  Lemma canon_ext r s : S.equiv r s → canon r = canon s.
  Proof.
    intros H. unfold canon.
    replace (λ s0, S.equiv s0 r) with (λ s0, S.equiv s0 s); [f_equal; apply Classical_Prop.proof_irrelevance |].
    apply functional_extensionality. intros q.
    apply propositional_extensionality. by rewrite H.
  Qed.
  Definition t : Set := { r : S.t | canon r = r }.
  Definition mk (r : S.t) : t := exist _ (canon r) (canon_ext _ _ (canon_equiv r)).
  Lemma t_eq (x y : t) : proj1_sig x = proj1_sig y → x = y.
  Proof. destruct x as [r p], y as [s q]. simpl. intros ->. f_equal. apply Classical_Prop.proof_irrelevance. Qed.
  Lemma mk_eq r s : S.equiv r s → mk r = mk s.
  Proof. intros H. apply t_eq. by apply canon_ext. Qed.
  Lemma ind (P : t → Prop) : (∀ r, P (mk r)) → ∀ x, P x.
  Proof. intros H [r Hr]. rewrite <- (t_eq (mk r) (exist _ r Hr) Hr). apply H. Qed.
  Definition lift {A : Type} (f : S.t → A) (_ : ∀ r s, S.equiv r s → f r = f s) (x : t) : A := f (proj1_sig x).
  Lemma lift_mk A (f : S.t → A) H r : lift f H (mk r) = f r.
  Proof. apply H, canon_equiv. Qed.
End ClassicalQuotient.
