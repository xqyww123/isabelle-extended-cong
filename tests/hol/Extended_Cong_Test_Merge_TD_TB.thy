(* Theory merge, imports TD TB: pd_1, deleted in TD and present in TB, comes back after the
   rules of TD, as the last declared.  Any failing check fails the build. *)

theory Extended_Cong_Test_Merge_TD_TB
  imports Extended_Cong_Test_Merge_TD Extended_Cong_Test_Merge_TB
begin

ML \<open>check_variant "imports TD TB: pd_1, deleted in TD, comes back as the last" \<^context> \<^Const>\<open>pd\<close> 1 []\<close>

end
