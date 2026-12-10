(* The common ancestor of a diamond: it declares both variants of pd, pd_2 last. *)

theory Extended_Cong_Test_Merge_T
  imports Extended_Cong_Test_Variants
begin

declare pd_1 [cong "eqs kK"] pd_2 [cong "eqs kK"]

end
