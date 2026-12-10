(* A relation with a variable that the left side of a rule can lack: congruence modulo n, written
   \<lambda>x y. modeq x y m, where the position's relation fixes n.  Its symmetry rule is declared after
   the registration, and the relation is registered again.  Any failing check fails the build. *)

theory Extended_Cong_Test_Symmetry_Modulus
  imports Extended_Cong_Test_Symmetry_Base
begin

definition modeq :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where "modeq x y m \<longleftrightarrow> x mod m = y mod m"

lemma modeq_refl: "modeq x x m"
  and modeq_trans [trans]: "modeq x y m \<Longrightarrow> modeq y z m \<Longrightarrow> modeq x z m"
  and modeq_sym: "modeq x y m \<Longrightarrow> modeq y x m"
  by (simp_all add: modeq_def)

lemma modeq_E: "m = m' \<Longrightarrow> modeq x x' m \<Longrightarrow> modeq y y' m \<Longrightarrow> modeq x y m = modeq x' y' m'"
  by (simp add: modeq_def)

declare modeq_refl [cong "\<lambda>x y. modeq x y m"]
declare modeq_E [cong "\<lambda>x y. modeq x y m"]

text \<open>A rewrite rule whose modulus only the position fixes, under the condition \<open>7 < n\<close>.\<close>

definition fw :: "int \<Rightarrow> int" where "fw a = 0"
definition gw :: "int \<Rightarrow> int" where "gw a = 0"

lemma fw_gw: "7 < n \<Longrightarrow> modeq (fw a) (gw a) n"
  by (simp add: fw_def gw_def modeq_def)

declare modeq_sym [sym]
declare modeq_refl [cong "\<lambda>x y. modeq x y m"]

ML \<open>
local
  open Extended_Cong_Test;
  val ctxt0 = \<^context>;
  val cs = [\<^const_name>\<open>fw\<close>, \<^const_name>\<open>gw\<close>];
  val c = flip @{thm fw_gw} (add_simps [@{thm fw_gw}] ctxt0);
  fun rewrites name ctxt input expected =
    check_rewrite name Simplifier.rewrite 2000 ctxt input expected;
in

val _ = check_rule "the relation registered again has the symmetry rule" ctxt0
  (symmetry_of ctxt0 "modeq a b (5::int)")
  (SOME "modeq l r (5::int) \<Longrightarrow> modeq r l (5::int)");
val _ = rewrites "before the flip the rule rewrites at the modulus of the position"
  (add_simps [@{thm fw_gw}] ctxt0) "modeq (fw 3) z 10" (SOME "modeq (gw 3) z 10");
val _ = check_rules "flipped: the modulus is again a variable that the left side lacks" c cs
  (Extended_Cong_Test_HOL.both (schematic ctxt0 "7 < n \<Longrightarrow> modeq (gw a) (fw a) n"));
val _ = rewrites "and the flipped rule rewrites at the modulus of the position" c
  "modeq (gw 3) z 10" (SOME "modeq (fw 3) z 10");
val _ = rewrites "its condition on the modulus still decides" c "modeq (gw 3) z 5"
  (SOME "modeq (gw 3) z 5");

end
\<close>

end
