(* Declares pd_1 again, which makes it the last declared. *)

theory Extended_Cong_Test_Merge_TA
  imports Extended_Cong_Test_Merge_T
begin

declare pd_1 [cong "eqs kK"]

end
