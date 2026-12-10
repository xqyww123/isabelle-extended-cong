(* The deletion side in the minimal object logic: the locale gl2 declares its rule E2 with
   [cong del "eqs G"] only; the theory has its own ordinary congruence rule for eq,
   eq_left_cong.  An interpretation with \<doteq> replays [cong del "eqs G"] on the ordinary copy of E2
   and keeps the theory's rule.  Any failing check fails the build. *)

theory Extended_Cong_Test_Pure_Logic_Deletion
  imports Extended_Cong_Test_Pure_Logic
begin

locale gl2 =
  fixes eqs :: "'g \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> o"
  assumes eqs2_refl: "eqs G x x"
    and eqs2_trans: "eqs G x y \<Longrightarrow> eqs G y z \<Longrightarrow> eqs G x z"
    and E2: "G \<doteq> G' \<Longrightarrow> eqs G x x' \<Longrightarrow> eqs G y y' \<Longrightarrow> eqs G x y \<doteq> eqs G' x' y'"
begin

declare eqs2_trans [trans]
declare eqs2_refl [cong "eqs G"]
declare E2 [cong del "eqs G"]

end

lemma eq_left_cong: "x \<doteq> x' \<Longrightarrow> (x \<doteq> y) \<doteq> (x' \<doteq> y)"
  by eqt

declare eq_left_cong [cong]

ML \<open>
val deletion_eq_left =
  "ordinary: ?x \<equiv> ?x' \<Longrightarrow> ?x \<doteq> ?y \<equiv> ?x' \<doteq> ?y / extended: none / weak: true";
val _ =
  Extended_Cong_Test.check_table \<^context> "theory with eq_left_cong [cong], before"
    "Extended_Cong_Test_Pure_Logic.eq" deletion_eq_left;
\<close>

interpretation I2: gl2 "\<lambda>_::g. (\<doteq>) :: i \<Rightarrow> i \<Rightarrow> o"
  by unfold_locales eqt

ML \<open>
  Extended_Cong_Test.check_table \<^context>
    "after interpretation I2 of gl2 (E2 [cong del \"eqs G\"])" "Extended_Cong_Test_Pure_Logic.eq"
    deletion_eq_left
\<close>

end
