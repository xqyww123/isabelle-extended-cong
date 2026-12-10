(* A chain of three relations: the position's relation is ru kK; x, declared last, concludes
   ru1 kK; y, more specific, concludes r12 kK and has the condition cp u (provable, counted);
   r12 entails ru1 and ru1 entails ru, nothing back.  x is chosen, and the condition of y is not
   proved: the first stages of the questions show y strictly covered before x is examined.  Any
   failing check fails the build. *)

theory Extended_Cong_Test_Strength_Chain
  imports Extended_Cong_Test_Relations
begin

definition r12 :: "mstr \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where "r12 G x y \<longleftrightarrow> x mod 12 = y mod 12"

lemma r12_refl: "r12 G x x"
  and r12_trans [trans]: "r12 G x y \<Longrightarrow> r12 G y z \<Longrightarrow> r12 G x z"
  by (simp_all add: r12_def)

lemma r12_ru1: "r12 G x y \<Longrightarrow> ru1 G x y"
  unfolding r12_def ru1_def by (erule mod_dvd_cancel) simp

declare r12_refl [cong "r12 G"] r12_ru1 [cong entailment]

definition py :: "int \<Rightarrow> int \<Rightarrow> int" where "py u v = 0"

lemma py_x: "ru1 kK v v' \<Longrightarrow> ru1 kK (py u v) (py u v')"
  and py_y: "cp u \<Longrightarrow> r12 kK u u' \<Longrightarrow> r12 kK (py u (atm 850)) (py u' (atm 850))"
  and py_a: "ru1 kK (atm 850) (atm 852)"
  by (simp_all add: py_def atm_def ru1_def r12_def)

bundle py_y_x = py_y [cong "r12 kK"] py_x [cong "ru1 kK"] py_a [simp]

ML \<open>
  Extended_Cong_Test.probe "x, the condition of y not proved"
    (Extended_Cong_Test.include_bundles ["py_y_x"] \<^context>)
    \<^term>\<open>ru kK (py (atm 853) (atm 850)) z\<close> (SOME \<^term>\<open>ru kK (py (atm 853) (atm 852)) z\<close>)
    [Extended_Cong_Test.eq_to "condition_proofs" 0]
\<close>

end
