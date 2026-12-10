(* Theory merge, imports B A: the registration of B, without the symmetry rule.  Any failing
   check fails the build. *)

theory Extended_Cong_Test_Symmetry_Merge_BA
  imports Extended_Cong_Test_Symmetry_Merge_B Extended_Cong_Test_Symmetry_Merge_A
begin

ML \<open>
  Extended_Cong_Test.check_rule "imports B A: the registration of B, without the symmetry rule"
    \<^context> (Extended_Cong_Test.symmetry_of \<^context> "sh kK a b") NONE
\<close>

end
