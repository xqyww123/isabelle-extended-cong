(* Theory merge of a diamond, imports TB TA: the order of TB, which is that of the common
   ancestor.  Any failing check fails the build. *)

theory Extended_Cong_Test_Merge_TB_TA
  imports Extended_Cong_Test_Merge_TB Extended_Cong_Test_Merge_TA
begin

ML \<open>check_variant "a diamond, imports TB TA: pd_2, the last of the ancestor" \<^context> \<^Const>\<open>pd\<close> 2 []\<close>

end
