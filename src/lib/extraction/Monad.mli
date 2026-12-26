[@@@warning "-a"]
open Ast
open Datatypes

type branch =
| Take_true
| Take_false
| Explore_both

type ('q, 'v, 'c, 'p, 'a) t =
| Pure of 'a
| Early_return of 'v
| Exit of 'v
| Exception of 'v
| Runtime_type_error of Parse_ast.l
| Match_failure of Parse_ast.l
| Assertion_failed of string
| Call of id * 'v list * ('c -> ('q, 'v, 'c, 'p, 'a) t)
| Read_var of 'p * ('v -> ('q, 'v, 'c, 'p, 'a) t)
| Write_var of 'p * 'v * (unit -> ('q, 'v, 'c, 'p, 'a) t)
| Get_config of Parse_ast.l * string list * typ
   * ('v -> ('q, 'v, 'c, 'p, 'a) t)
| Get_undefined of Parse_ast.l * typ * ('v -> ('q, 'v, 'c, 'p, 'a) t)
| Branch of 'q * (branch -> ('q, 'v, 'c, 'p, 'a) t)

val bind :
  ('a1, 'a2, 'a3, 'a4, 'a5) t -> ('a5 -> ('a1, 'a2, 'a3, 'a4, 'a6) t) ->
  ('a1, 'a2, 'a3, 'a4, 'a6) t

val fmap :
  ('a5 -> 'a6) -> ('a1, 'a2, 'a3, 'a4, 'a5) t -> ('a1, 'a2, 'a3, 'a4, 'a6) t

val pure : 'a5 -> ('a1, 'a2, 'a3, 'a4, 'a5) t

val lift_option : Parse_ast.l -> 'a5 option -> ('a1, 'a2, 'a3, 'a4, 'a5) t

val lift_sum : (Parse_ast.l, 'a5) sum -> ('a1, 'a2, 'a3, 'a4, 'a5) t

val sequence :
  ('a1, 'a2, 'a3, 'a4, 'a5) t list -> ('a1, 'a2, 'a3, 'a4, 'a5 list) t

val get_config :
  Parse_ast.l -> string list -> typ -> ('a1, 'a2, 'a3, 'a4, 'a2) t

val get_undefined : Parse_ast.l -> typ -> ('a1, 'a2, 'a3, 'a4, 'a2) t

val throw : 'a2 -> ('a1, 'a2, 'a3, 'a4, 'a5) t

type ('v, 'a) caught =
| Continue of 'a
| Caught of 'v

val catch :
  ('a1, 'a2, 'a3, 'a4, 'a5) t -> ('a1, 'a2, 'a3, 'a4, ('a2, 'a5) caught) t
