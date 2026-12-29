[@@@warning "-a"]
open QArith_base
open Qreduction

type coq_Qc = { this : coq_Q }

val coq_Q2Qc : coq_Q -> coq_Qc

val coq_Qc_eq_dec : coq_Qc -> coq_Qc -> bool
