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

(** Symbolic execution of Sail expressions, using the evaluator in [Partial_eval] with the symbolic values defined in
    [src/rocq/lib/Symex]. *)

module Solver : sig
  (** Timeout for each query, in milliseconds *)
  val opt_timeout : int ref

  (** Print everything sent to the solver *)
  val opt_trace : bool ref

  (** The number of queries made, and how many the solver gave up on *)
  val queries : int ref

  val unknowns : int ref
end

module Value : Partial_eval.SAIL_VALUE

module Run : module type of Partial_eval.Make (Value)

type outcome = {
  result : Value.t option;  (** [None] if the path ends with an exception, an exit, or a failed assertion *)
  path : Extraction.SmtExp.exp;  (** The condition for taking the path *)
  notes : string list;
  finished : bool;
}

val explore : ?max_steps:int -> Run.gstate -> Type_check.tannot Ast.exp -> outcome list

(** The primitives that have been used, but which aren't supported. Their results are treated as unknown. *)
val unsupported_primitives : unit -> string list

val print_outcome : int -> outcome -> unit
