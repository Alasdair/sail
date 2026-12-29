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

(** * Primitives for symbolic execution

The verified SMT generators, together with rules that choose the type of the
result from the types of the arguments. We want the tightest type that is
certain to be big enough. The Sail type checker isn't trusted for this: each
rule is proved to give a [valid] type. *)

From Stdlib Require Import String ZArith.
From stdpp Require Import base list.
From stdpp Require Import bitvector.definitions.

From Sail Require Import Ast.
From Sail Require PrimInt PrimBits.
From Sail Require Import Smt.SmtExp Smt.SmtCtyp Smt.SmtGen Smt.SmtSpec Smt.SmtResize.
From Sail Require Import Smt.SmtInt Smt.SmtBits Smt.SmtExtend Smt.SmtShift Smt.SmtIndex Smt.SmtConv Smt.SmtRegistry.
From Sail Require Import OptionUtil.

Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.

Definition has_styp (t : styp) (v : value) : Prop :=
  match t, v with
  | ST_int, V_int _ | ST_bool, V_bool _ | ST_bits, V_bitvector _ => True
  | _, _ => False
  end.

Definition subtyp_b (ct : ctyp) (t : styp) : bool :=
  match t, ct with
  | ST_int, (CT_fint _ | CT_constant _) => true
  | ST_bits, (CT_sbits _ | CT_fbits _) => true
  | ST_bool, CT_bool => true
  | _, _ => false
  end.

Lemma subtyp_b_ok ct t : subtyp_b ct t = true → subtyp ct t.
Proof. by destruct t, ct. Qed.

Lemma valid_typed chk ct v : valid ct v → typed chk ct v.
Proof. by destruct chk, ct, v. Qed.

(** The type of a constant includes its value, so if all the arguments are
constants we can use the semantics of the primitive to get the result. *)
Definition constants (cts : list ctyp) : option (list value) :=
  option_all (map (λ ct, match ct with CT_constant c => Some (V_int c) | _ => None end) cts).

Definition constant_type (p : prim) (cts : list ctyp) : option ctyp :=
  match constants cts with
  | Some vs => match prim_sem p vs with Some (V_int z) => Some (CT_constant z) | _ => None end
  | None => None
  end.

Section prims.
  (** The type to use when there is no better rule, if we are given a maximum
  width for the result. It might not fit, so this needs an overflow check. *)
  Definition default_type (max : option N) (t : styp) : option ctyp :=
    match t, max with
    | ST_bool, _ => Some CT_bool
    | ST_int, Some w => Some (CT_fint w)
    | ST_bits, Some w => Some (CT_sbits w)
    | _, None => None
    end.

  Lemma default_type_typed max t v rt : default_type max t = Some rt → has_styp t v → typed true rt v.
  Proof. destruct t, max; intros [= <-]; by destruct v. Qed.

  (** Whether an integer type is wider than the maximum. *)
  Definition too_wide (max : option N) (ct : ctyp) : bool :=
    match max, ct with Some w, CT_fint n => N.ltb w n | _, _ => false end.

  Record sprim := {
    sp_prim : prim;
    sp_gen : generator;
    sp_ok : implements sp_prim sp_gen;
    (** The rule for the type of the result, if there is one for these
    arguments. *)
    sp_type : list ctyp → option ctyp;
    sp_valid : ∀ cts vs v rt, sp_type cts = Some rt →
      Forall2 valid cts vs → prim_sem sp_prim vs = Some v → valid rt v;
    sp_ret : ∀ vs v, prim_sem sp_prim vs = Some v → has_styp (prim_ret sp_prim) v }.

  (** The type for the result, and whether the result must be checked for
  overflow. The size of some results depends on the value of an integer, so
  can't be bounded using the types of the arguments. For those we use the
  maximum width [max], and there is no type if it isn't given. *)
  Definition choose_type (max : option N) (p : sprim) (cts : list ctyp) : option (ctyp * bool) :=
    let default := option_map (λ rt, (rt, true)) (default_type max (prim_ret (sp_prim p))) in
    let choice :=
      match constant_type (sp_prim p) cts with
      | Some rt => Some (rt, false)
      | None =>
          match sp_type p cts with
          | Some rt => if too_wide max rt then default else Some (rt, false)
          | None => default
          end
      end in
    match choice with
    | Some (rt, chk) =>
        if Nat.eqb (length cts) (length (prim_args (sp_prim p))) &&
           forallb (λ '(ct, t), subtyp_b ct t) (combine cts (prim_args (sp_prim p))) &&
           subtyp_b rt (prim_ret (sp_prim p))
        then Some (rt, chk) else None
    | None => None
    end.

  Lemma choose_type_subtyp max p cts rt chk : choose_type max p cts = Some (rt, chk) →
    Forall2 subtyp cts (prim_args (sp_prim p)) ∧ subtyp rt (prim_ret (sp_prim p)).
  Proof.
    unfold choose_type. destruct (match constant_type _ _ with Some _ => _ | None => _ end) as [[rt' chk']|]; [| done].
    destruct (_ && _) eqn:E; [| done]. intros [= <- <-].
    apply andb_true_iff in E as [[Hl%Nat.eqb_eq Hf]%andb_true_iff Hr]. split; [| by apply subtyp_b_ok].
    clear Hr. revert Hl Hf. generalize (prim_args (sp_prim p)) as ts.
    induction cts as [| ct cts IH]; intros [| t ts]; try done. simpl. intros [= Hl] [Ht Hf]%andb_true_iff.
    constructor; [by apply subtyp_b_ok | by apply IH].
  Qed.

  Theorem choose_type_typed max p cts vs v rt chk : choose_type max p cts = Some (rt, chk) →
    Forall2 valid cts vs → prim_sem (sp_prim p) vs = Some v → typed chk rt v.
  Proof.
    unfold choose_type. destruct (match constant_type _ _ with Some _ => _ | None => _ end) as [[rt' chk']|] eqn:Hrt; [| done].
    destruct (_ && _); [| done]. intros [= <- <-] Hvs Hv.
    destruct (constant_type _ cts) as [rt1|] eqn:Hc; [injection Hrt as <- <-; apply valid_typed |].
    - unfold constant_type in Hc. destruct (constants cts) as [us|] eqn:Hu; [| done].
      assert (us = vs) as ->.
      { unfold constants in Hu. rewrite option_all_map_Some in Hu. clear Hc Hv. revert vs Hvs.
        induction Hu as [| ct u cts us Hct _ IH]; intros vs Hvs; inversion Hvs as [| ? w ? ws Hw Hws]; subst; [done |].
        destruct ct; try done. injection Hct as <-. destruct w; try done. simpl in Hw. subst.
        f_equal. by apply IH. }
      rewrite Hv in Hc. destruct v; try done. by injection Hc as <-.
    - assert (Hd : option_map (λ rt, (rt, true)) (default_type max (prim_ret (sp_prim p))) = Some (rt', chk') →
                   typed chk' rt' v).
      { destruct (default_type _ _) as [rt1|] eqn:Hd; [| done]. intros [= <- <-].
        by eapply default_type_typed, (sp_ret p vs). }
      destruct (sp_type p cts) as [rt1|] eqn:Ht; [| by apply Hd].
      destruct (too_wide _ _); [by apply Hd |]. injection Hrt as <- <-. by eapply valid_typed, sp_valid.
  Qed.

  (** ** Rules *)

  Definition int1_type (f : N → N) (cts : list ctyp) : option ctyp :=
    match cts with
    | [ct] => match int_width ct with Some n => Some (CT_fint (f n)) | None => None end
    | _ => None
    end.

  Definition int2_type (f : N → N → N) (cts : list ctyp) : option ctyp :=
    match cts with
    | [ct1; ct2] =>
        match int_width ct1, int_width ct2 with Some n, Some m => Some (CT_fint (f n m)) | _, _ => None end
    | _ => None
    end.

  Lemma fits_width ct n z : int_width ct = Some n → valid ct (V_int z) → in_signed_range n z.
  Proof.
    intros Hn Hv. destruct ct; simpl in *; try done; injection Hn as <-; try done.
    rewrite Hv. apply signed_width_in_range.
  Qed.

  Lemma int1_valid f g : (∀ n x, in_signed_range n x → in_signed_range (f n) (g x)) →
    ∀ cts vs v rt pre name, int1_type f cts = Some rt → Forall2 valid cts vs →
    prim_sem (int1 name pre g) vs = Some v → valid rt v.
  Proof.
    intros H cts vs v rt pre name Ht Hvs Hv. destruct cts as [| ct [|]]; try done. unfold int1_type in Ht.
    destruct (int_width ct) as [n|] eqn:Hn; [| done]. injection Ht as <-.
    inversion Hvs as [| ? x ? xs Hx Hxs]; subst. inversion Hxs; subst. simpl in Hv.
    destruct x; try done. unfold when in Hv. destruct (pre _); [| done]. injection Hv as <-.
    simpl. eapply H, fits_width; eauto.
  Qed.

  Lemma int2_valid f g : (∀ n m x y, in_signed_range n x → in_signed_range m y → in_signed_range (f n m) (g x y)) →
    ∀ cts vs v rt pre name, int2_type f cts = Some rt → Forall2 valid cts vs →
    prim_sem (int2 name pre g) vs = Some v → valid rt v.
  Proof.
    intros H cts vs v rt pre name Ht Hvs Hv. destruct cts as [| ct1 [| ct2 [|]]]; try done. unfold int2_type in Ht.
    destruct (int_width ct1) as [n|] eqn:Hn; [| done]. destruct (int_width ct2) as [m|] eqn:Hm; [| done].
    injection Ht as <-.
    inversion Hvs as [| ? x ? xs Hx Hxs]; subst. inversion Hxs as [| ? y ? ys Hy Hys]; subst. inversion Hys; subst. simpl in Hv.
    destruct x; try done. destruct y; try done. unfold when in Hv. destruct (pre _ _); [| done]. injection Hv as <-.
    simpl. eapply H; eapply fits_width; eauto.
  Qed.

  Lemma range_bound n z : in_signed_range n z ↔ (n ≠ 0%N ∧ - 2 ^ (Z.of_N n - 1) ≤ z < 2 ^ (Z.of_N n - 1)).
  Proof.
    unfold in_signed_range, bv_half_modulus, bv_modulus. destruct (N.eq_dec n 0%N) as [-> | Hn].
    - simpl. lia.
    - replace (Z.of_N n) with (Z.of_N n - 1 + 1) at 1 2 by lia. rewrite Z.pow_add_r, Z.pow_1_r, Z.div_mul by lia. lia.
  Qed.

  Lemma add_range n m x y : in_signed_range n x → in_signed_range m y → in_signed_range (N.max n m + 1) (x + y).
  Proof.
    intros Hx%(in_signed_range_mono n (N.max n m)) Hy%(in_signed_range_mono m (N.max n m)); try lia.
    apply range_bound in Hx as [Hn Hx], Hy as [_ Hy]. apply range_bound. split; [lia |].
    replace (Z.of_N (N.max n m + 1) - 1) with (Z.of_N (N.max n m) - 1 + 1) by lia.
    rewrite Z.pow_add_r, Z.pow_1_r by lia. lia.
  Qed.

  Lemma sub_range n m x y : in_signed_range n x → in_signed_range m y → in_signed_range (N.max n m + 1) (x - y).
  Proof.
    intros Hx%(in_signed_range_mono n (N.max n m)) Hy%(in_signed_range_mono m (N.max n m)); try lia.
    apply range_bound in Hx as [Hn Hx], Hy as [_ Hy]. apply range_bound. split; [lia |].
    replace (Z.of_N (N.max n m + 1) - 1) with (Z.of_N (N.max n m) - 1 + 1) by lia.
    rewrite Z.pow_add_r, Z.pow_1_r by lia. lia.
  Qed.

  Lemma neg_range n x : in_signed_range n x → in_signed_range (n + 1) (- x).
  Proof.
    intros [Hn Hx]%range_bound. apply range_bound. split; [lia |].
    replace (Z.of_N (n + 1) - 1) with (Z.of_N n - 1 + 1) by lia. rewrite Z.pow_add_r, Z.pow_1_r by lia. lia.
  Qed.

  Lemma abs_range n x : in_signed_range n x → in_signed_range (n + 1) (PrimInt.abs_int x).
  Proof.
    unfold PrimInt.abs_int. intros H. destruct (Z.abs_spec x) as [[_ ->] | [_ ->]]; [| by apply neg_range].
    apply (in_signed_range_mono n); [lia | done].
  Qed.

  Lemma mul_range n m x y : in_signed_range n x → in_signed_range m y → in_signed_range (n + m) (x * y).
  Proof.
    intros [Hn Hx]%range_bound [Hm Hy]%range_bound. apply range_bound. split; [lia |].
    replace (Z.of_N (n + m) - 1) with (Z.of_N n - 1 + (Z.of_N m - 1) + 1) by lia.
    rewrite !Z.pow_add_r, Z.pow_1_r by lia. nia.
  Qed.

  Lemma max_range n m x y : in_signed_range n x → in_signed_range m y → in_signed_range (N.max n m) (Z.max x y).
  Proof.
    intros Hx%(in_signed_range_mono n (N.max n m)) Hy%(in_signed_range_mono m (N.max n m)); try lia.
    unfold in_signed_range in *. lia.
  Qed.

  Lemma min_range n m x y : in_signed_range n x → in_signed_range m y → in_signed_range (N.max n m) (Z.min x y).
  Proof.
    intros Hx%(in_signed_range_mono n (N.max n m)) Hy%(in_signed_range_mono m (N.max n m)); try lia.
    unfold in_signed_range in *. lia.
  Qed.

  Definition no_rule (_ : list ctyp) : option ctyp := None.

  (** A single bit. *)
  Definition bit_type (_ : list ctyp) : option ctyp := Some (CT_fbits 1).

  (** A bitvector with the width of the first argument. *)
  Definition same_width (cts : list ctyp) : option ctyp :=
    match cts with (CT_fbits _ | CT_sbits _) as ct :: _ => Some ct | _ => None end.

  Definition bits_len (z : Z) : option ctyp := Some (CT_fbits (Z.to_N z)).

  (** A bitvector with a length given by the second or third argument. *)
  Definition len2 (cts : list ctyp) : option ctyp := match cts with [_; CT_constant m] => bits_len m | _ => None end.

  Definition len1 (cts : list ctyp) : option ctyp := match cts with [CT_constant m] => bits_len m | _ => None end.

  (** Inverts the semantics of a primitive. *)
  Ltac sem_cases :=
    repeat match goal with
    | H : Forall2 _ (_ :: _) _ |- _ => inversion H; subst; clear H
    | H : Forall2 _ [] _ |- _ => inversion H; subst; clear H
    | H : Some _ = Some _ |- _ => injection H as H; subst
    | H : when ?b _ = Some _ |- _ => unfold when in H; destruct b eqn:?; [| discriminate H]
    | H : None = Some _ |- _ => discriminate H
    | H : context [match ?x with _ => _ end] |- _ => destruct x eqn:?; simpl in *; try discriminate
    | H : _ <$> ?x = Some _ |- _ => destruct x eqn:?; simpl in H; [| discriminate H]
    end.

  Ltac ret := intros vs v Hv; cbn in Hv; sem_cases; done.

  Ltac case_match_in H :=
    match type of H with
    | context [match ?x with _ => _ end] => is_var x; destruct x; try discriminate H
    end.

  (** Proves that a rule for a bitvector gives the width that the primitive
  computes. The arguments are taken from the semantics, and then their types
  from the rule. *)
  Ltac widths :=
    intros cts vs v rt Ht Hvs Hv; simpl in Hv; repeat case_match_in Hv;
    unfold when in Hv; try (match type of Hv with (if ?b then _ else _) = _ => destruct b eqn:Hpre; [| discriminate Hv] end);
    try (injection Hv as <-);
    repeat match goal with H : Forall2 _ ?l _ |- _ => is_var l; inversion H; subst; clear H end;
    simpl in Ht; unfold bits_len in Ht; repeat case_match_in Ht; try (injection Ht as <-);
    bool_to_prop; simpl in *; subst; unfold PrimBits.width in *; try done; try (f_equal; lia); try lia.

  Lemma lift2_width f x y z : PrimBits.lift2 f x y = Some z → z.(bvn_n) = x.(bvn_n).
  Proof. unfold PrimBits.lift2. destruct (bvn_to_bv _ _); [| done]. by intros [= <-]. Qed.

  Lemma same_valid name f : (∀ x y z, f x y = Some z → z.(bvn_n) = x.(bvn_n)) →
    ∀ cts vs v rt, same_width cts = Some rt → Forall2 valid cts vs →
    prim_sem (bits2_same name f) vs = Some v → valid rt v.
  Proof.
    intros Hf cts vs v rt Ht Hvs Hv. cbn in Hv.
    destruct vs as [| [] [| [] [|]]]; try done. destruct (f _ _) as [z|] eqn:Hz; [| done]. injection Hv as <-.
    apply Hf in Hz. destruct cts as [| [] cts]; try done; injection Ht as <-;
      inversion Hvs as [| ? ? ? ? Hw]; subst; simpl in *; congruence.
  Qed.

  Lemma same_ret name f vs v : prim_sem (bits2_same name f) vs = Some v → has_styp ST_bits v.
  Proof. cbn. destruct vs as [| [] [| [] [|]]]; try done. destruct (f _ _); [| done]. by intros [= <-]. Qed.

  Local Abbreviation int_prim p g ok rule v r :=
    {| sp_prim := p; sp_gen := g; sp_ok := ok; sp_type := rule;
       sp_valid := λ cts vs v0 rt, v cts vs v0 rt _ _; sp_ret := r |} (only parsing).
  Local Abbreviation same_prim p g ok :=
    {| sp_prim := p; sp_gen := g; sp_ok := ok; sp_type := same_width;
       sp_valid := same_valid _ _ (lift2_width _); sp_ret := same_ret _ _ |} (only parsing).
  Local Abbreviation mk_sprim p g ok rule v r :=
    {| sp_prim := p; sp_gen := g; sp_ok := ok; sp_type := rule;
       sp_valid := v; sp_ret := r |} (only parsing).

  Definition append_type (cts : list ctyp) : option ctyp :=
    match cts with [CT_fbits n; CT_fbits m] => Some (CT_fbits (n + m)) | _ => None end.

  Definition range_type (cts : list ctyp) : option ctyp :=
    match cts with [_; CT_constant n; CT_constant m] => bits_len (n - m + 1) | _ => None end.

  Definition range_inc_type (cts : list ctyp) : option ctyp :=
    match cts with [_; CT_constant n; CT_constant m] => bits_len (m - n + 1) | _ => None end.

  Definition len3 (cts : list ctyp) : option ctyp :=
    match cts with [_; _; CT_constant m] => bits_len m | _ => None end.

  Definition len1of3 (cts : list ctyp) : option ctyp :=
    match cts with [CT_constant m; _; _] => bits_len m | _ => None end.

  Definition same_third (cts : list ctyp) : option ctyp :=
    match cts with [_; _; CT_fbits n; _; _] => Some (CT_fbits n) | _ => None end.

  Definition length_type (cts : list ctyp) : option ctyp :=
    match cts with
    | [CT_fbits n] => Some (CT_constant (Z.of_N n))
    | [CT_sbits n] => Some (CT_fint (signed_width (Z.of_N n)))
    | _ => None
    end.

  Definition unsigned_type (cts : list ctyp) : option ctyp :=
    match cts with [CT_fbits n] => Some (CT_fint (n + 1)) | _ => None end.

  Definition signed_type (cts : list ctyp) : option ctyp :=
    match cts with [CT_fbits n] => Some (CT_fint n) | _ => None end.

  Lemma unsigned_valid cts vs v rt : unsigned_type cts = Some rt → Forall2 valid cts vs →
    prim_sem unsigned_prim vs = Some v → valid rt v.
  Proof.
    intros Ht Hvs Hv. unfold unsigned_type in Ht. cbn in Hv. sem_cases. simpl in *. subst.
    unfold PrimBits.uint, in_signed_range, bv_half_modulus, bv_modulus.
    match goal with |- context [bv_unsigned ?b] => pose proof (bv_unsigned_in_range _ b) as Hb end.
    unfold bv_modulus in Hb. rewrite N2Z.inj_add, Z.pow_add_r, Z.pow_1_r, Z.div_mul by lia. lia.
  Qed.

  Lemma signed_valid cts vs v rt : signed_type cts = Some rt → Forall2 valid cts vs →
    prim_sem signed_prim vs = Some v → valid rt v.
  Proof.
    intros Ht Hvs Hv. unfold signed_type in Ht. cbn in Hv. sem_cases. simpl in *. subst.
    unfold PrimBits.sint, in_signed_range.
    match goal with |- context [bv_signed ?b] => pose proof (bv_signed_in_range _ b) as Hb end.
    apply Hb. unfold PrimBits.width in *. lia.
  Qed.

  Lemma sub_nat_valid : ∀ cts vs v rt, no_rule cts = Some rt →
    Forall2 valid cts vs → prim_sem sub_nat_prim vs = Some v → valid rt v.
  Proof. widths. Qed.

  Lemma sub_nat_ret : ∀ vs v, prim_sem sub_nat_prim vs = Some v → has_styp (prim_ret sub_nat_prim) v.
  Proof. ret. Qed.

  Lemma tdiv_int_valid : ∀ cts vs v rt, no_rule cts = Some rt →
    Forall2 valid cts vs → prim_sem tdiv_int_prim vs = Some v → valid rt v.
  Proof. widths. Qed.

  Lemma tdiv_int_ret : ∀ vs v, prim_sem tdiv_int_prim vs = Some v → has_styp (prim_ret tdiv_int_prim) v.
  Proof. ret. Qed.

  Lemma tmod_int_valid : ∀ cts vs v rt, no_rule cts = Some rt →
    Forall2 valid cts vs → prim_sem tmod_int_prim vs = Some v → valid rt v.
  Proof. widths. Qed.

  Lemma tmod_int_ret : ∀ vs v, prim_sem tmod_int_prim vs = Some v → has_styp (prim_ret tmod_int_prim) v.
  Proof. ret. Qed.

  Lemma ediv_int_valid : ∀ cts vs v rt, no_rule cts = Some rt →
    Forall2 valid cts vs → prim_sem ediv_int_prim vs = Some v → valid rt v.
  Proof. widths. Qed.

  Lemma ediv_int_ret : ∀ vs v, prim_sem ediv_int_prim vs = Some v → has_styp (prim_ret ediv_int_prim) v.
  Proof. ret. Qed.

  Lemma emod_int_valid : ∀ cts vs v rt, no_rule cts = Some rt →
    Forall2 valid cts vs → prim_sem emod_int_prim vs = Some v → valid rt v.
  Proof. widths. Qed.

  Lemma emod_int_ret : ∀ vs v, prim_sem emod_int_prim vs = Some v → has_styp (prim_ret emod_int_prim) v.
  Proof. ret. Qed.

  Lemma pow2_valid : ∀ cts vs v rt, no_rule cts = Some rt →
    Forall2 valid cts vs → prim_sem pow2_prim vs = Some v → valid rt v.
  Proof. widths. Qed.

  Lemma pow2_ret : ∀ vs v, prim_sem pow2_prim vs = Some v → has_styp (prim_ret pow2_prim) v.
  Proof. ret. Qed.

  Lemma shl_int_valid : ∀ cts vs v rt, no_rule cts = Some rt →
    Forall2 valid cts vs → prim_sem shl_int_prim vs = Some v → valid rt v.
  Proof. widths. Qed.

  Lemma shl_int_ret : ∀ vs v, prim_sem shl_int_prim vs = Some v → has_styp (prim_ret shl_int_prim) v.
  Proof. ret. Qed.

  Lemma shr_int_valid : ∀ cts vs v rt, no_rule cts = Some rt →
    Forall2 valid cts vs → prim_sem shr_int_prim vs = Some v → valid rt v.
  Proof. widths. Qed.

  Lemma shr_int_ret : ∀ vs v, prim_sem shr_int_prim vs = Some v → has_styp (prim_ret shr_int_prim) v.
  Proof. ret. Qed.

  Lemma eq_int_valid : ∀ cts vs v rt, no_rule cts = Some rt →
    Forall2 valid cts vs → prim_sem eq_int_prim vs = Some v → valid rt v.
  Proof. widths. Qed.

  Lemma eq_int_ret : ∀ vs v, prim_sem eq_int_prim vs = Some v → has_styp (prim_ret eq_int_prim) v.
  Proof. ret. Qed.

  Lemma lt_valid : ∀ cts vs v rt, no_rule cts = Some rt →
    Forall2 valid cts vs → prim_sem lt_prim vs = Some v → valid rt v.
  Proof. widths. Qed.

  Lemma lt_ret : ∀ vs v, prim_sem lt_prim vs = Some v → has_styp (prim_ret lt_prim) v.
  Proof. ret. Qed.

  Lemma lteq_valid : ∀ cts vs v rt, no_rule cts = Some rt →
    Forall2 valid cts vs → prim_sem lteq_prim vs = Some v → valid rt v.
  Proof. widths. Qed.

  Lemma lteq_ret : ∀ vs v, prim_sem lteq_prim vs = Some v → has_styp (prim_ret lteq_prim) v.
  Proof. ret. Qed.

  Lemma gt_valid : ∀ cts vs v rt, no_rule cts = Some rt →
    Forall2 valid cts vs → prim_sem gt_prim vs = Some v → valid rt v.
  Proof. widths. Qed.

  Lemma gt_ret : ∀ vs v, prim_sem gt_prim vs = Some v → has_styp (prim_ret gt_prim) v.
  Proof. ret. Qed.

  Lemma gteq_valid : ∀ cts vs v rt, no_rule cts = Some rt →
    Forall2 valid cts vs → prim_sem gteq_prim vs = Some v → valid rt v.
  Proof. widths. Qed.

  Lemma gteq_ret : ∀ vs v, prim_sem gteq_prim vs = Some v → has_styp (prim_ret gteq_prim) v.
  Proof. ret. Qed.

  Lemma eq_bool_valid : ∀ cts vs v rt, no_rule cts = Some rt →
    Forall2 valid cts vs → prim_sem eq_bool_prim vs = Some v → valid rt v.
  Proof. widths. Qed.

  Lemma eq_bool_ret : ∀ vs v, prim_sem eq_bool_prim vs = Some v → has_styp (prim_ret eq_bool_prim) v.
  Proof. ret. Qed.

  Lemma eq_bits_valid : ∀ cts vs v rt, no_rule cts = Some rt →
    Forall2 valid cts vs → prim_sem eq_bits_prim vs = Some v → valid rt v.
  Proof. widths. Qed.

  Lemma eq_bits_ret : ∀ vs v, prim_sem eq_bits_prim vs = Some v → has_styp (prim_ret eq_bits_prim) v.
  Proof. ret. Qed.

  Lemma neq_bits_valid : ∀ cts vs v rt, no_rule cts = Some rt →
    Forall2 valid cts vs → prim_sem neq_bits_prim vs = Some v → valid rt v.
  Proof. widths. Qed.

  Lemma neq_bits_ret : ∀ vs v, prim_sem neq_bits_prim vs = Some v → has_styp (prim_ret neq_bits_prim) v.
  Proof. ret. Qed.

  Lemma length_valid : ∀ cts vs v rt, length_type cts = Some rt →
    Forall2 valid cts vs → prim_sem length_prim vs = Some v → valid rt v.
  Proof.
    widths. match goal with |- in_signed_range (signed_width (Z.of_N ?n)) _ => pose proof (signed_width_in_range (Z.of_N n)) as H end.
    unfold in_signed_range in *. lia.
  Qed.

  Lemma length_ret : ∀ vs v, prim_sem length_prim vs = Some v → has_styp (prim_ret length_prim) v.
  Proof. ret. Qed.

  Lemma not_bits_valid : ∀ cts vs v rt, same_width cts = Some rt →
    Forall2 valid cts vs → prim_sem not_bits_prim vs = Some v → valid rt v.
  Proof. widths. Qed.

  Lemma not_bits_ret : ∀ vs v, prim_sem not_bits_prim vs = Some v → has_styp (prim_ret not_bits_prim) v.
  Proof. ret. Qed.

  Lemma add_bits_int_valid : ∀ cts vs v rt, same_width cts = Some rt →
    Forall2 valid cts vs → prim_sem add_bits_int_prim vs = Some v → valid rt v.
  Proof. widths. Qed.

  Lemma add_bits_int_ret : ∀ vs v, prim_sem add_bits_int_prim vs = Some v → has_styp (prim_ret add_bits_int_prim) v.
  Proof. ret. Qed.

  Lemma sub_bits_int_valid : ∀ cts vs v rt, same_width cts = Some rt →
    Forall2 valid cts vs → prim_sem sub_bits_int_prim vs = Some v → valid rt v.
  Proof. widths. Qed.

  Lemma sub_bits_int_ret : ∀ vs v, prim_sem sub_bits_int_prim vs = Some v → has_styp (prim_ret sub_bits_int_prim) v.
  Proof. ret. Qed.

  Lemma zero_extend_valid : ∀ cts vs v rt, len2 cts = Some rt →
    Forall2 valid cts vs → prim_sem zero_extend_prim vs = Some v → valid rt v.
  Proof. widths. Qed.

  Lemma zero_extend_ret : ∀ vs v, prim_sem zero_extend_prim vs = Some v → has_styp (prim_ret zero_extend_prim) v.
  Proof. ret. Qed.

  Lemma sign_extend_valid : ∀ cts vs v rt, len2 cts = Some rt →
    Forall2 valid cts vs → prim_sem sign_extend_prim vs = Some v → valid rt v.
  Proof. widths. Qed.

  Lemma sign_extend_ret : ∀ vs v, prim_sem sign_extend_prim vs = Some v → has_styp (prim_ret sign_extend_prim) v.
  Proof. ret. Qed.

  Lemma sail_truncate_valid : ∀ cts vs v rt, len2 cts = Some rt →
    Forall2 valid cts vs → prim_sem truncate_prim vs = Some v → valid rt v.
  Proof. widths. Qed.

  Lemma sail_truncate_ret : ∀ vs v, prim_sem truncate_prim vs = Some v → has_styp (prim_ret truncate_prim) v.
  Proof. ret. Qed.

  Lemma sail_truncateLSB_valid : ∀ cts vs v rt, len2 cts = Some rt →
    Forall2 valid cts vs → prim_sem truncateLSB_prim vs = Some v → valid rt v.
  Proof. widths. Qed.

  Lemma sail_truncateLSB_ret : ∀ vs v, prim_sem truncateLSB_prim vs = Some v → has_styp (prim_ret truncateLSB_prim) v.
  Proof. ret. Qed.

  Lemma shiftl_valid : ∀ cts vs v rt, same_width cts = Some rt →
    Forall2 valid cts vs → prim_sem shiftl_prim vs = Some v → valid rt v.
  Proof. widths. Qed.

  Lemma shiftl_ret : ∀ vs v, prim_sem shiftl_prim vs = Some v → has_styp (prim_ret shiftl_prim) v.
  Proof. ret. Qed.

  Lemma shiftr_valid : ∀ cts vs v rt, same_width cts = Some rt →
    Forall2 valid cts vs → prim_sem shiftr_prim vs = Some v → valid rt v.
  Proof. widths. Qed.

  Lemma shiftr_ret : ∀ vs v, prim_sem shiftr_prim vs = Some v → has_styp (prim_ret shiftr_prim) v.
  Proof. ret. Qed.

  Lemma arith_shiftr_valid : ∀ cts vs v rt, same_width cts = Some rt →
    Forall2 valid cts vs → prim_sem arith_shiftr_prim vs = Some v → valid rt v.
  Proof. widths. Qed.

  Lemma arith_shiftr_ret : ∀ vs v, prim_sem arith_shiftr_prim vs = Some v → has_styp (prim_ret arith_shiftr_prim) v.
  Proof. ret. Qed.

  Lemma shift_bits_left_valid : ∀ cts vs v rt, same_width cts = Some rt →
    Forall2 valid cts vs → prim_sem shift_bits_left_prim vs = Some v → valid rt v.
  Proof. widths. Qed.

  Lemma shift_bits_left_ret : ∀ vs v, prim_sem shift_bits_left_prim vs = Some v → has_styp (prim_ret shift_bits_left_prim) v.
  Proof. ret. Qed.

  Lemma shift_bits_right_valid : ∀ cts vs v rt, same_width cts = Some rt →
    Forall2 valid cts vs → prim_sem shift_bits_right_prim vs = Some v → valid rt v.
  Proof. widths. Qed.

  Lemma shift_bits_right_ret : ∀ vs v, prim_sem shift_bits_right_prim vs = Some v → has_styp (prim_ret shift_bits_right_prim) v.
  Proof. ret. Qed.

  Lemma append_valid : ∀ cts vs v rt, append_type cts = Some rt →
    Forall2 valid cts vs → prim_sem append_prim vs = Some v → valid rt v.
  Proof. widths. Qed.

  Lemma append_ret : ∀ vs v, prim_sem append_prim vs = Some v → has_styp (prim_ret append_prim) v.
  Proof. ret. Qed.

  Lemma zeros_valid : ∀ cts vs v rt, len1 cts = Some rt →
    Forall2 valid cts vs → prim_sem zeros_prim vs = Some v → valid rt v.
  Proof. widths. Qed.

  Lemma zeros_ret : ∀ vs v, prim_sem zeros_prim vs = Some v → has_styp (prim_ret zeros_prim) v.
  Proof. ret. Qed.

  Lemma ones_valid : ∀ cts vs v rt, len1 cts = Some rt →
    Forall2 valid cts vs → prim_sem ones_prim vs = Some v → valid rt v.
  Proof. widths. Qed.

  Lemma ones_ret : ∀ vs v, prim_sem ones_prim vs = Some v → has_styp (prim_ret ones_prim) v.
  Proof. ret. Qed.

  Lemma vector_access_valid : ∀ cts vs v rt, bit_type cts = Some rt →
    Forall2 valid cts vs → prim_sem vector_access_prim vs = Some v → valid rt v.
  Proof. widths. Qed.

  Lemma vector_access_ret : ∀ vs v, prim_sem vector_access_prim vs = Some v → has_styp (prim_ret vector_access_prim) v.
  Proof. ret. Qed.

  Lemma vector_access_inc_valid : ∀ cts vs v rt, bit_type cts = Some rt →
    Forall2 valid cts vs → prim_sem vector_access_inc_prim vs = Some v → valid rt v.
  Proof. widths. Qed.

  Lemma vector_access_inc_ret : ∀ vs v, prim_sem vector_access_inc_prim vs = Some v → has_styp (prim_ret vector_access_inc_prim) v.
  Proof. ret. Qed.

  Lemma vector_subrange_valid : ∀ cts vs v rt, range_type cts = Some rt →
    Forall2 valid cts vs → prim_sem vector_subrange_prim vs = Some v → valid rt v.
  Proof. widths. Qed.

  Lemma vector_subrange_ret : ∀ vs v, prim_sem vector_subrange_prim vs = Some v → has_styp (prim_ret vector_subrange_prim) v.
  Proof. ret. Qed.

  Lemma vector_subrange_inc_valid : ∀ cts vs v rt, range_inc_type cts = Some rt →
    Forall2 valid cts vs → prim_sem vector_subrange_inc_prim vs = Some v → valid rt v.
  Proof. widths. Qed.

  Lemma vector_subrange_inc_ret : ∀ vs v, prim_sem vector_subrange_inc_prim vs = Some v → has_styp (prim_ret vector_subrange_inc_prim) v.
  Proof. ret. Qed.

  Lemma slice_valid : ∀ cts vs v rt, len3 cts = Some rt →
    Forall2 valid cts vs → prim_sem slice_prim vs = Some v → valid rt v.
  Proof. widths. Qed.

  Lemma slice_ret : ∀ vs v, prim_sem slice_prim vs = Some v → has_styp (prim_ret slice_prim) v.
  Proof. ret. Qed.

  Lemma slice_inc_valid : ∀ cts vs v rt, len3 cts = Some rt →
    Forall2 valid cts vs → prim_sem slice_inc_prim vs = Some v → valid rt v.
  Proof. widths. Qed.

  Lemma slice_inc_ret : ∀ vs v, prim_sem slice_inc_prim vs = Some v → has_styp (prim_ret slice_inc_prim) v.
  Proof. ret. Qed.

  Lemma vector_update_valid : ∀ cts vs v rt, same_width cts = Some rt →
    Forall2 valid cts vs → prim_sem vector_update_prim vs = Some v → valid rt v.
  Proof. widths. Qed.

  Lemma vector_update_ret : ∀ vs v, prim_sem vector_update_prim vs = Some v → has_styp (prim_ret vector_update_prim) v.
  Proof. ret. Qed.

  Lemma vector_update_inc_valid : ∀ cts vs v rt, same_width cts = Some rt →
    Forall2 valid cts vs → prim_sem vector_update_inc_prim vs = Some v → valid rt v.
  Proof. widths. Qed.

  Lemma vector_update_inc_ret : ∀ vs v, prim_sem vector_update_inc_prim vs = Some v → has_styp (prim_ret vector_update_inc_prim) v.
  Proof. ret. Qed.

  Lemma vector_update_subrange_valid : ∀ cts vs v rt, same_width cts = Some rt →
    Forall2 valid cts vs → prim_sem vector_update_subrange_prim vs = Some v → valid rt v.
  Proof. widths. Qed.

  Lemma vector_update_subrange_ret : ∀ vs v, prim_sem vector_update_subrange_prim vs = Some v → has_styp (prim_ret vector_update_subrange_prim) v.
  Proof. ret. Qed.

  Lemma vector_update_subrange_inc_valid : ∀ cts vs v rt, same_width cts = Some rt →
    Forall2 valid cts vs → prim_sem vector_update_subrange_inc_prim vs = Some v → valid rt v.
  Proof. widths. Qed.

  Lemma vector_update_subrange_inc_ret : ∀ vs v, prim_sem vector_update_subrange_inc_prim vs = Some v → has_styp (prim_ret vector_update_subrange_inc_prim) v.
  Proof. ret. Qed.

  Lemma count_leading_zeros_valid : ∀ cts vs v rt, no_rule cts = Some rt →
    Forall2 valid cts vs → prim_sem count_leading_zeros_prim vs = Some v → valid rt v.
  Proof. widths. Qed.

  Lemma count_leading_zeros_ret : ∀ vs v, prim_sem count_leading_zeros_prim vs = Some v → has_styp (prim_ret count_leading_zeros_prim) v.
  Proof. ret. Qed.

  Lemma count_trailing_zeros_valid : ∀ cts vs v rt, no_rule cts = Some rt →
    Forall2 valid cts vs → prim_sem count_trailing_zeros_prim vs = Some v → valid rt v.
  Proof. widths. Qed.

  Lemma count_trailing_zeros_ret : ∀ vs v, prim_sem count_trailing_zeros_prim vs = Some v → has_styp (prim_ret count_trailing_zeros_prim) v.
  Proof. ret. Qed.

  Lemma get_slice_int_valid : ∀ cts vs v rt, len1of3 cts = Some rt →
    Forall2 valid cts vs → prim_sem get_slice_int_prim vs = Some v → valid rt v.
  Proof. widths. Qed.

  Lemma get_slice_int_ret : ∀ vs v, prim_sem get_slice_int_prim vs = Some v → has_styp (prim_ret get_slice_int_prim) v.
  Proof. ret. Qed.

  Lemma set_slice_int_valid : ∀ cts vs v rt, no_rule cts = Some rt →
    Forall2 valid cts vs → prim_sem set_slice_int_prim vs = Some v → valid rt v.
  Proof. widths. Qed.

  Lemma set_slice_int_ret : ∀ vs v, prim_sem set_slice_int_prim vs = Some v → has_styp (prim_ret set_slice_int_prim) v.
  Proof. ret. Qed.

  Lemma set_slice_valid : ∀ cts vs v rt, same_third cts = Some rt →
    Forall2 valid cts vs → prim_sem set_slice_prim vs = Some v → valid rt v.
  Proof. widths. Qed.

  Lemma set_slice_ret : ∀ vs v, prim_sem set_slice_prim vs = Some v → has_styp (prim_ret set_slice_prim) v.
  Proof. ret. Qed.

  Lemma add_int_ret : ∀ vs v, prim_sem add_int_prim vs = Some v → has_styp (prim_ret add_int_prim) v.
  Proof. ret. Qed.

  Lemma sub_int_ret : ∀ vs v, prim_sem sub_int_prim vs = Some v → has_styp (prim_ret sub_int_prim) v.
  Proof. ret. Qed.

  Lemma neg_int_ret : ∀ vs v, prim_sem neg_int_prim vs = Some v → has_styp (prim_ret neg_int_prim) v.
  Proof. ret. Qed.

  Lemma mult_int_ret : ∀ vs v, prim_sem mult_int_prim vs = Some v → has_styp (prim_ret mult_int_prim) v.
  Proof. ret. Qed.

  Lemma abs_int_ret : ∀ vs v, prim_sem abs_int_prim vs = Some v → has_styp (prim_ret abs_int_prim) v.
  Proof. ret. Qed.

  Lemma max_int_ret : ∀ vs v, prim_sem max_int_prim vs = Some v → has_styp (prim_ret max_int_prim) v.
  Proof. ret. Qed.

  Lemma min_int_ret : ∀ vs v, prim_sem min_int_prim vs = Some v → has_styp (prim_ret min_int_prim) v.
  Proof. ret. Qed.

  Lemma sail_unsigned_ret : ∀ vs v, prim_sem unsigned_prim vs = Some v → has_styp (prim_ret unsigned_prim) v.
  Proof. ret. Qed.

  Lemma sail_signed_ret : ∀ vs v, prim_sem signed_prim vs = Some v → has_styp (prim_ret signed_prim) v.
  Proof. ret. Qed.

  Definition sprims : list (string * sprim) := [
    ("add_int", int_prim add_int_prim gen_add_int gen_add_int_correct (int2_type (λ n m, N.max n m + 1)%N) (int2_valid _ _ add_range) add_int_ret);
    ("sub_int", int_prim sub_int_prim gen_sub_int gen_sub_int_correct (int2_type (λ n m, N.max n m + 1)%N) (int2_valid _ _ sub_range) sub_int_ret);
    ("sub_nat", mk_sprim sub_nat_prim gen_sub_nat gen_sub_nat_correct no_rule sub_nat_valid sub_nat_ret);
    ("neg_int", int_prim neg_int_prim gen_neg_int gen_neg_int_correct (int1_type (λ n, n + 1)%N) (int1_valid _ _ neg_range) neg_int_ret);
    ("mult_int", int_prim mult_int_prim gen_mult_int gen_mult_int_correct (int2_type (λ n m, n + m)%N) (int2_valid _ _ mul_range) mult_int_ret);
    ("abs_int", int_prim abs_int_prim gen_abs_int gen_abs_int_correct (int1_type (λ n, n + 1)%N) (int1_valid _ _ abs_range) abs_int_ret);
    ("max_int", int_prim max_int_prim gen_max_int gen_max_int_correct (int2_type N.max) (int2_valid _ _ max_range) max_int_ret);
    ("min_int", int_prim min_int_prim gen_min_int gen_min_int_correct (int2_type N.max) (int2_valid _ _ min_range) min_int_ret);
    ("tdiv_int", mk_sprim tdiv_int_prim gen_tdiv_int gen_tdiv_int_correct no_rule tdiv_int_valid tdiv_int_ret);
    ("tmod_int", mk_sprim tmod_int_prim gen_tmod_int gen_tmod_int_correct no_rule tmod_int_valid tmod_int_ret);
    ("ediv_int", mk_sprim ediv_int_prim gen_ediv_int gen_ediv_int_correct no_rule ediv_int_valid ediv_int_ret);
    ("emod_int", mk_sprim emod_int_prim gen_emod_int gen_emod_int_correct no_rule emod_int_valid emod_int_ret);
    ("pow2", mk_sprim pow2_prim gen_pow2 gen_pow2_correct no_rule pow2_valid pow2_ret);
    ("shl_int", mk_sprim shl_int_prim gen_shl_int gen_shl_int_correct no_rule shl_int_valid shl_int_ret);
    ("shr_int", mk_sprim shr_int_prim gen_shr_int gen_shr_int_correct no_rule shr_int_valid shr_int_ret);
    ("eq_int", mk_sprim eq_int_prim gen_eq_int gen_eq_int_correct no_rule eq_int_valid eq_int_ret);
    ("lt", mk_sprim lt_prim gen_lt gen_lt_correct no_rule lt_valid lt_ret);
    ("lteq", mk_sprim lteq_prim gen_lteq gen_lteq_correct no_rule lteq_valid lteq_ret);
    ("gt", mk_sprim gt_prim gen_gt gen_gt_correct no_rule gt_valid gt_ret);
    ("gteq", mk_sprim gteq_prim gen_gteq gen_gteq_correct no_rule gteq_valid gteq_ret);
    ("eq_bool", mk_sprim eq_bool_prim gen_eq_bool gen_eq_bool_correct no_rule eq_bool_valid eq_bool_ret);
    ("eq_bits", mk_sprim eq_bits_prim gen_eq_bits gen_eq_bits_correct no_rule eq_bits_valid eq_bits_ret);
    ("neq_bits", mk_sprim neq_bits_prim gen_neq_bits gen_neq_bits_correct no_rule neq_bits_valid neq_bits_ret);
    ("length", mk_sprim length_prim gen_length gen_length_correct length_type length_valid length_ret);
    ("not_bits", mk_sprim not_bits_prim gen_not_bits gen_not_bits_correct same_width not_bits_valid not_bits_ret);
    ("and_bits", same_prim and_bits_prim gen_and_bits gen_and_bits_correct);
    ("or_bits", same_prim or_bits_prim gen_or_bits gen_or_bits_correct);
    ("xor_bits", same_prim xor_bits_prim gen_xor_bits gen_xor_bits_correct);
    ("add_bits", same_prim add_bits_prim gen_add_bits gen_add_bits_correct);
    ("sub_bits", same_prim sub_bits_prim gen_sub_bits gen_sub_bits_correct);
    ("add_bits_int", mk_sprim add_bits_int_prim gen_add_bits_int gen_add_bits_int_correct same_width add_bits_int_valid add_bits_int_ret);
    ("sub_bits_int", mk_sprim sub_bits_int_prim gen_sub_bits_int gen_sub_bits_int_correct same_width sub_bits_int_valid sub_bits_int_ret);
    ("zero_extend", mk_sprim zero_extend_prim gen_zero_extend gen_zero_extend_correct len2 zero_extend_valid zero_extend_ret);
    ("sign_extend", mk_sprim sign_extend_prim gen_sign_extend gen_sign_extend_correct len2 sign_extend_valid sign_extend_ret);
    ("sail_truncate", mk_sprim truncate_prim gen_truncate gen_truncate_correct len2 sail_truncate_valid sail_truncate_ret);
    ("sail_truncateLSB", mk_sprim truncateLSB_prim gen_truncateLSB gen_truncateLSB_correct len2 sail_truncateLSB_valid sail_truncateLSB_ret);
    ("shiftl", mk_sprim shiftl_prim gen_shiftl gen_shiftl_correct same_width shiftl_valid shiftl_ret);
    ("shiftr", mk_sprim shiftr_prim gen_shiftr gen_shiftr_correct same_width shiftr_valid shiftr_ret);
    ("arith_shiftr", mk_sprim arith_shiftr_prim gen_arith_shiftr gen_arith_shiftr_correct same_width arith_shiftr_valid arith_shiftr_ret);
    ("shift_bits_left", mk_sprim shift_bits_left_prim gen_shift_bits_left gen_shift_bits_left_correct same_width shift_bits_left_valid shift_bits_left_ret);
    ("shift_bits_right", mk_sprim shift_bits_right_prim gen_shift_bits_right gen_shift_bits_right_correct same_width shift_bits_right_valid shift_bits_right_ret);
    ("append", mk_sprim append_prim gen_append gen_append_correct append_type append_valid append_ret);
    ("zeros", mk_sprim zeros_prim gen_zeros gen_zeros_correct len1 zeros_valid zeros_ret);
    ("ones", mk_sprim ones_prim gen_ones gen_ones_correct len1 ones_valid ones_ret);
    ("vector_access", mk_sprim vector_access_prim gen_vector_access gen_vector_access_correct bit_type vector_access_valid vector_access_ret);
    ("vector_access_inc", mk_sprim vector_access_inc_prim gen_vector_access_inc gen_vector_access_inc_correct bit_type vector_access_inc_valid vector_access_inc_ret);
    ("vector_subrange", mk_sprim vector_subrange_prim gen_vector_subrange gen_vector_subrange_correct range_type vector_subrange_valid vector_subrange_ret);
    ("vector_subrange_inc", mk_sprim vector_subrange_inc_prim gen_vector_subrange_inc gen_vector_subrange_inc_correct range_inc_type vector_subrange_inc_valid vector_subrange_inc_ret);
    ("slice", mk_sprim slice_prim gen_slice gen_slice_correct len3 slice_valid slice_ret);
    ("slice_inc", mk_sprim slice_inc_prim gen_slice_inc gen_slice_inc_correct len3 slice_inc_valid slice_inc_ret);
    ("vector_update", mk_sprim vector_update_prim gen_vector_update gen_vector_update_correct same_width vector_update_valid vector_update_ret);
    ("vector_update_inc", mk_sprim vector_update_inc_prim gen_vector_update_inc gen_vector_update_inc_correct same_width vector_update_inc_valid vector_update_inc_ret);
    ("vector_update_subrange", mk_sprim vector_update_subrange_prim gen_vector_update_subrange gen_vector_update_subrange_correct same_width vector_update_subrange_valid vector_update_subrange_ret);
    ("vector_update_subrange_inc", mk_sprim vector_update_subrange_inc_prim gen_vector_update_subrange_inc gen_vector_update_subrange_inc_correct same_width vector_update_subrange_inc_valid vector_update_subrange_inc_ret);
    ("sail_unsigned", {| sp_prim := unsigned_prim; sp_gen := gen_unsigned; sp_ok := gen_unsigned_correct; sp_type := unsigned_type; sp_valid := unsigned_valid; sp_ret := sail_unsigned_ret |});
    ("sail_signed", {| sp_prim := signed_prim; sp_gen := gen_signed; sp_ok := gen_signed_correct; sp_type := signed_type; sp_valid := signed_valid; sp_ret := sail_signed_ret |});
    ("count_leading_zeros", mk_sprim count_leading_zeros_prim gen_count_leading_zeros gen_count_leading_zeros_correct no_rule count_leading_zeros_valid count_leading_zeros_ret);
    ("count_trailing_zeros", mk_sprim count_trailing_zeros_prim gen_count_trailing_zeros gen_count_trailing_zeros_correct no_rule count_trailing_zeros_valid count_trailing_zeros_ret);
    ("get_slice_int", mk_sprim get_slice_int_prim gen_get_slice_int gen_get_slice_int_correct len1of3 get_slice_int_valid get_slice_int_ret);
    ("set_slice_int", mk_sprim set_slice_int_prim gen_set_slice_int gen_set_slice_int_correct no_rule set_slice_int_valid set_slice_int_ret);
    ("set_slice", mk_sprim set_slice_prim gen_set_slice gen_set_slice_correct same_third set_slice_valid set_slice_ret)
  ].

  Definition find_sprim (name : string) : option sprim :=
    match List.find (λ p, String.eqb (fst p) name) sprims with Some p => Some (snd p) | None => None end.
End prims.
