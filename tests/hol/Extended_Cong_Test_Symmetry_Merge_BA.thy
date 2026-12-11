(* Theory merge, imports B A: the symmetry rule that A declares is found in this order too.  Any
   failing check fails the build. *)

theory Extended_Cong_Test_Symmetry_Merge_BA
  imports Extended_Cong_Test_Symmetry_Merge_B Extended_Cong_Test_Symmetry_Merge_A
begin

ML \<open>
  Extended_Cong_Test.check_rule "imports B A: the symmetry rule of A"
    \<^context> (Extended_Cong_Test.symmetry_of \<^context> "sh kK a b") (SOME "sh kK l r \<Longrightarrow> sh kK r l")
\<close>

end
