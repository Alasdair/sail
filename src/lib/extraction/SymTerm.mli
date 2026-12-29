[@@@warning "-a"]
open Datatypes
open List0
open ListDef
open SmtCtyp
open SmtExp
open SymOracle
open Base

val list_env : sval list -> env

val subst : (sort * exp) list -> exp -> exp

val unify : sterm -> sterm -> exp

val map2 : (gterm -> gterm -> gterm) -> Raw.raw -> Raw.raw -> Raw.raw

val gterm_meet : gterm -> gterm -> gterm
