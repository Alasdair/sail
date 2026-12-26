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

(** This module provides an interface to the Rocq [Extraction.ZAst] module for partial evaluation of Sail expressions.
*)

open Ast

(** The result of evaluating a primitive. If the domain can't represent every possible result, [missing] is a boolean
    for when the result is one that it can't. The [assumptions] are booleans that can be assumed to be true. *)
type 'a primop_result = { value : 'a; missing : 'a option; assumptions : 'a list }

module type SAIL_VALUE = sig
  include Extraction.Lattice.SAIL_VALUE

  val string_of_value : t -> string

  val bitvector_of_bits : Bit.bit list -> t

  val concrete_ref : t -> id_aux option

  (** The target to use the extern bindings of. *)
  val extern_target : string

  (** Evaluate a primitive, or return [None] if there is no such primitive. *)
  val primop : Type_check.Env.t -> string -> t list -> t primop_result option

  (** The value of [undefined], and some booleans that can be assumed to be true. *)
  val undefined : Type_check.Env.t -> typ -> t * t list

  (** The value of a register that isn't initialized, and some booleans that can be assumed to be true. *)
  val initial_register : Type_check.Env.t -> typ -> t * t list

  (** Which ways to go at a branch on [cond], when [path] is the condition for reaching it, and optionally a note to add
      to the path. *)
  val choose_branch : path:cond -> cond:t -> Extraction.Monad.branch list * string option
end

module AbsValue : SAIL_VALUE

module Make (L : SAIL_VALUE) : sig
  type gstate

  val initial_gstate : typecheck_env:Type_check.Env.t -> config:Yojson.Safe.t -> ast:Type_check.typed_ast -> gstate

  module Zinterp : sig
    type t

    module R : sig
      type value = { this : L.t option; eff : bool }
    end
  end

  module Pretty : sig
    val docs : Zinterp.t -> PPrint.document list
  end

  type partial_state

  val from_exp : Type_check.tannot exp -> partial_state

  (** Wrap the user expression in the program's top-level [let] bindings before starting partial evaluation, so global
      identifiers are in scope. *)
  val from_exp_with_globals : gstate -> Type_check.tannot exp -> partial_state

  val partial_state_ctx : partial_state -> Zinterp.t

  val string_of_focus : partial_state -> string

  val is_finished : partial_state -> Zinterp.R.value option

  (** The condition for reaching a state. *)
  val path_condition : partial_state -> L.cond

  (** Anything to report about how a state was reached, such as assertions that failed. *)
  val notes : partial_state -> string list

  (** Evaluate a single step. This can only be used if the domain never chooses to split a path into several. *)
  val mk_interpreter : inlining:bool -> gstate -> partial_state -> partial_state

  (** Evaluate a single step, returning every state which can follow. *)
  val step_paths : inlining:bool -> gstate -> partial_state -> partial_state list
end
