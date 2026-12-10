(* The choice in stages: the position's relation is ru kK; w concludes ru kK; d, declared last,
   concludes ru1 kK; e, declared first, concludes ru2 kK; the left sides are variants.  ru1 and
   ru2 entail ru without condition; ru entails ru2 under the condition cfz kK, which fails;
   nothing leads from ru or ru2 into ru1.  w is chosen, and the condition of the entailment of
   ru2 by ru is never proved: the first stage of that question leaves its answer open, and the
   first stages of the others settle the choice.  Any failing check fails the build. *)

theory Extended_Cong_Test_Strength_Stages
  imports Extended_Cong_Test_Relations
begin

definition cfz :: "mstr \<Rightarrow> bool" where "cfz G \<longleftrightarrow> False"

lemma ru_ru2c: "cfz G \<Longrightarrow> ru G x y \<Longrightarrow> ru2 G x y"
  by (simp add: cfz_def)

declare ru_ru2c [cong entailment]

definition px :: "int \<Rightarrow> int \<Rightarrow> int" where "px x y = 0"

lemma px_w: "ru kK x x' \<Longrightarrow> ru kK (px x y) (px x' y)"
  and px_d: "ru1 kK y y' \<Longrightarrow> ru1 kK (px x y) (px x y')"
  and px_e: "ru2 kK y y' \<Longrightarrow> ru2 kK (px x y) (px x y')"
  and px_a: "ru kK (atm 840) (atm 841)"
  by (simp_all add: px_def atm_def ru_def)

bundle px_e_w_d = px_e [cong "ru2 kK"] px_w [cong "ru kK"] px_d [cong "ru1 kK"] px_a [simp]

ML \<open>
  Extended_Cong_Test.probe "w, and the condition of the entailment of ru2 by ru not proved"
    (Extended_Cong_Test.include_bundles ["px_e_w_d"] \<^context>)
    \<^term>\<open>ru kK (px (atm 840) (atm 842)) z\<close> (SOME \<^term>\<open>ru kK (px (atm 841) (atm 842)) z\<close>)
    [Extended_Cong_Test.eq_to "condition_proofs" 0]
\<close>

end
