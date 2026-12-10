(* Theory merge, imports A B: the registration of A, with the symmetry rule.  Any failing check
   fails the build. *)

theory Extended_Cong_Test_Symmetry_Merge_AB
  imports Extended_Cong_Test_Symmetry_Merge_A Extended_Cong_Test_Symmetry_Merge_B
begin

ML \<open>
  Extended_Cong_Test.check_rule "imports A B: the registration of A, with the symmetry rule"
    \<^context> (Extended_Cong_Test.symmetry_of \<^context> "sh kK a b") (SOME "sh kK l r \<Longrightarrow> sh kK r l")
\<close>

end
