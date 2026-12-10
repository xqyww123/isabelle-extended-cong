(* Deletes pd_1, the older variant; pd_2 stays.  Any failing check fails the build. *)

theory Extended_Cong_Test_Merge_TD
  imports Extended_Cong_Test_Merge_T
begin

declare pd_1 [cong del "eqs kK"]

ML \<open>
  check_variant "pd_1 deleted: pd_2" \<^context> \<^Const>\<open>pd\<close> 2
    [Extended_Cong_Test.eq_to "candidates" 2]
\<close>

end
