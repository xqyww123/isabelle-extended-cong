(* A copy whose relation is neither registered nor an equality: the locale gu2 registers eqs and
   declares U2 with [cong "eqs G"]; interpretation K instantiates eqs by \<lambda>G x y. fk2 G (sx2 x) y,
   a relation whose registration the replay refuses.  Nothing is registered for fk2, and a simp
   rule still rewrites inside its argument.  Any failing check fails the build. *)

theory Extended_Cong_Test_Replay_Unregistered
  imports Extended_Cong_Test_Base
begin

definition sx2 :: "nat \<Rightarrow> nat" where "sx2 x = x"
definition fk2 :: "unit \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where "fk2 G a y \<longleftrightarrow> a mod 7 = y mod 7"

definition c1 :: nat where "c1 = 1"
definition c2 :: nat where "c2 = 1"
consts d0 :: nat

lemma c12: "c1 = c2"
  by (simp add: c1_def c2_def)

locale gu2 =
  fixes eqs :: "'g \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes eqsv_refl: "eqs G x x"
    and eqsv_sym: "eqs G x y \<Longrightarrow> eqs G y x"
    and eqsv_trans: "eqs G x y \<Longrightarrow> eqs G y z \<Longrightarrow> eqs G x z"
begin

lemma U2: "G = G' \<Longrightarrow> eqs G x x' \<Longrightarrow> eqs G y y' \<Longrightarrow> (eqs G x y) = (eqs G' x' y')"
  by (metis eqsv_sym eqsv_trans)

declare eqsv_trans [trans]
declare eqsv_refl [cong "eqs G"]
declare U2 [cong "eqs G"]

end

ML \<open>
(*simp with c12 on fk2 () (sx2 c1) d0 in the context ctxt0*)
fun unregistered_rewrite ctxt0 name =
  let val ctxt = Simplifier.add_simp @{thm c12} ctxt0 in
    Extended_Cong_Test.check_text (name ^ ", simp with c12 on fk2 () (sx2 c1) d0")
      "fk2 () (sx2 c1) d0 \<equiv> fk2 () (sx2 c2) d0"
      (Extended_Cong_Test.thm_text ctxt
        (Simplifier.rewrite ctxt (Thm.cterm_of ctxt \<^term>\<open>fk2 () (sx2 c1) d0\<close>)))
  end;
val _ = unregistered_rewrite \<^context> "before the interpretation";
\<close>

interpretation K: gu2 "\<lambda>G x y. fk2 G (sx2 x) y"
  by unfold_locales (auto simp: fk2_def sx2_def)

ML \<open>
val _ =
  Extended_Cong_Test.check "after interpretation K, fk2 is no registered relation"
    (is_none (Cong_Entailment.read_statement \<^context> \<^prop>\<open>fk2 () (sx2 c1) d0\<close>))
    (K "a statement of a registered relation");
val _ =
  Extended_Cong_Test.check_table \<^context> "after interpretation K"
    "Extended_Cong_Test_Replay_Unregistered.fk2" "ordinary: none / extended: none / weak: false";
val _ = unregistered_rewrite \<^context> "after interpretation K";
\<close>

end
