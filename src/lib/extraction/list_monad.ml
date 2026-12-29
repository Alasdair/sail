[@@@warning "-a"]

type __ = Obj.t

module Coq_list =
 struct
  (** val list_fmap : (__ -> __) -> __ list -> __ list **)

  let rec list_fmap f = function
  | [] -> []
  | x :: l0 -> (f x) :: (list_fmap f l0)

  (** val list_omap : (__ -> __ option) -> __ list -> __ list **)

  let rec list_omap f = function
  | [] -> []
  | x :: l0 ->
    (match f x with
     | Some y -> y :: (list_omap f l0)
     | None -> list_omap f l0)
 end
