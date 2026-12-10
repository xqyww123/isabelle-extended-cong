(* Interpretations with HOL's = inside a proof and inside an unnamed context block, where the
   locale's declarations are replayed in a proof context and in a local theory context: the
   copies register nothing.  The proof comes first, so that nothing of the context block is
   active there.  Any failing check fails the build. *)

theory Extended_Cong_Test_Replay_Local
  imports Extended_Cong_Test_Replay_Locale
begin

ML \<open>
fun local_tables ctxt label =
  List.app (fn c =>
    Extended_Cong_Test.check_table ctxt label c "ordinary: none / extended: none / weak: false")
    ["HOL.eq", "Extended_Cong_Test_Replay_Locale.gm"];
\<close>

notepad
begin
  interpret K: gl "\<lambda>_::unit. (=) :: nat \<Rightarrow> nat \<Rightarrow> bool" gm gp gq gh
    by unfold_locales (auto simp: gm_def gp_def gq_def)
  ML_val \<open>local_tables \<^context> "inside the proof"\<close>
end

context
begin

interpretation K: gl "\<lambda>_::unit. (=) :: nat \<Rightarrow> nat \<Rightarrow> bool" gm gp gq gh
  by unfold_locales (auto simp: gm_def gp_def gq_def)

ML \<open>local_tables \<^context> "inside the context block"\<close>

end

ML \<open>local_tables \<^context> "after the context block"\<close>

end
