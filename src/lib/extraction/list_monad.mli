[@@@warning "-a"]

type __ = Obj.t

module Coq_list :
 sig
  val list_fmap : (__ -> __) -> __ list -> __ list

  val list_omap : (__ -> __ option) -> __ list -> __ list
 end
