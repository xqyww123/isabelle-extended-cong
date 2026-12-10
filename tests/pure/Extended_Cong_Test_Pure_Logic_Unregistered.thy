(* A copy whose relation is neither registered nor an equality, in the minimal object logic: the
   locale gu2 registers eqs and declares U2 with [cong "eqs G"]; interpretation K instantiates eqs
   by \<lambda>G x y. fk2 G (sx2 x) y, a relation whose registration the replay refuses.  Nothing is
   registered for fk2, and a simp rule still rewrites inside its argument.  Any failing check
   fails the build. *)

theory Extended_Cong_Test_Pure_Logic_Unregistered
  imports Extended_Cong_Test_Pure_Logic
begin

definition sx2 :: "i \<Rightarrow> i" where "sx2 x \<equiv> x"
definition fk2 :: "g \<Rightarrow> i \<Rightarrow> i \<Rightarrow> o" where "fk2 G a y \<equiv> a \<doteq> y"

declare sx2_def [eqt_unfold] fk2_def [eqt_unfold]

consts c1 :: i c2 :: i d0 :: i gk2 :: g

axiomatization where c12: "c1 \<equiv> c2"

locale gu2 =
  fixes eqs :: "'g \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> o"
  assumes eqsv_refl: "eqs G x x"
    and eqsv_trans: "eqs G x y \<Longrightarrow> eqs G y z \<Longrightarrow> eqs G x z"
    and U2: "G \<doteq> G' \<Longrightarrow> eqs G x x' \<Longrightarrow> eqs G y y' \<Longrightarrow> eqs G x y \<doteq> eqs G' x' y'"
begin

declare eqsv_trans [trans]
declare eqsv_refl [cong "eqs G"]
declare U2 [cong "eqs G"]

end

ML \<open>
(*simp with c12 on fk2 gk2 (sx2 c1) d0 in the context ctxt0*)
fun unregistered_rewrite ctxt0 name =
  let val ctxt = Simplifier.add_simp @{thm c12} ctxt0 in
    Extended_Cong_Test.check_text (name ^ ", simp with c12 on fk2 gk2 (sx2 c1) d0")
      "fk2 gk2 (sx2 c1) d0 \<equiv> fk2 gk2 (sx2 c2) d0"
      (Extended_Cong_Test.thm_text ctxt
        (Simplifier.rewrite ctxt (Thm.cterm_of ctxt \<^term>\<open>fk2 gk2 (sx2 c1) d0\<close>)))
  end;
val _ = unregistered_rewrite \<^context> "before the interpretation";
\<close>

interpretation K: gu2 "\<lambda>G x y. fk2 G (sx2 x) y"
  by unfold_locales eqt

ML \<open>
val _ =
  Extended_Cong_Test.check "after interpretation K, fk2 is no registered relation"
    (is_none (Cong_Entailment.read_statement \<^context> \<^prop>\<open>fk2 gk2 (sx2 c1) d0\<close>))
    (K "a statement of a registered relation");
val _ =
  Extended_Cong_Test.check_table \<^context> "after interpretation K"
    "Extended_Cong_Test_Pure_Logic_Unregistered.fk2"
    "ordinary: none / extended: none / weak: false";
val _ = unregistered_rewrite \<^context> "after interpretation K";
\<close>

end
