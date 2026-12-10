(* The deletion side: the locale gl2 declares its rule E2 with [cong del "eqs G"] only; the theory
   has its own ordinary congruence rule for HOL.eq, eq_left_cong.  An interpretation with HOL's =
   replays [cong del "eqs G"] on the ordinary copy of E2 and keeps the theory's rule.  Any failing
   check fails the build. *)

theory Extended_Cong_Test_Replay_Deletion
  imports Extended_Cong_Test_Base
begin

locale gl2 =
  fixes eqs :: "'g \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes eqs2_refl: "eqs G x x"
    and eqs2_sym: "eqs G x y \<Longrightarrow> eqs G y x"
    and eqs2_trans: "eqs G x y \<Longrightarrow> eqs G y z \<Longrightarrow> eqs G x z"
begin

lemma E2: "G = G' \<Longrightarrow> eqs G x x' \<Longrightarrow> eqs G y y' \<Longrightarrow> (eqs G x y) = (eqs G' x' y')"
  by (metis eqs2_sym eqs2_trans)

declare eqs2_trans [trans]
declare eqs2_refl [cong "eqs G"]
declare E2 [cong del "eqs G"]

end

lemma eq_left_cong: "x = x' \<Longrightarrow> (x = y) = (x' = y)"
  by simp

declare eq_left_cong [cong]

ML \<open>
val deletion_eq_left =
  "ordinary: ?x \<equiv> ?x' \<Longrightarrow> ?x = ?y \<equiv> ?x' = ?y / extended: none / weak: true";
val _ =
  Extended_Cong_Test.check_table \<^context> "theory with eq_left_cong [cong], before" "HOL.eq"
    deletion_eq_left;
\<close>

interpretation I2: gl2 "\<lambda>_::unit. (=) :: nat \<Rightarrow> nat \<Rightarrow> bool"
  by unfold_locales auto

ML \<open>
  Extended_Cong_Test.check_table \<^context>
    "after interpretation I2 of gl2 (E2 [cong del \"eqs G\"])" "HOL.eq" deletion_eq_left
\<close>

end
