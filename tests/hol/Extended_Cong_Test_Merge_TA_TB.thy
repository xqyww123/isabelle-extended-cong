(* Theory merge of a diamond, imports TA TB: the order of TA, where pd_1 was declared again.
   Any failing check fails the build. *)

theory Extended_Cong_Test_Merge_TA_TB
  imports Extended_Cong_Test_Merge_TA Extended_Cong_Test_Merge_TB
begin

ML \<open>check_variant "a diamond, imports TA TB: pd_1, declared again in TA" \<^context> \<^Const>\<open>pd\<close> 1 []\<close>

end
