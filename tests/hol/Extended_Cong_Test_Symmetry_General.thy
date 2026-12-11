(* A general [sym] rule: its instance is the symmetry rule of every relation, and as the latest
   fitting rule it also wins over a relation's own earlier rule.  This theory is a leaf: the
   general rule would fit every relation of the theories importing it.  Any failing check fails
   the build. *)

theory Extended_Cong_Test_Symmetry_General
  imports Extended_Cong_Test_Symmetry_Base
begin

definition msym :: "(int \<Rightarrow> int \<Rightarrow> bool) \<Rightarrow> bool" where "msym r \<longleftrightarrow> (\<forall>x y. r x y \<longrightarrow> r y x)"

lemma gen_sym [sym]: "msym r \<Longrightarrow> r x y \<Longrightarrow> r y x"
  by (auto simp add: msym_def)

definition sf :: "mstr \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where "sf G x y \<longleftrightarrow> x mod 4 = y mod 4"

lemma sf_refl: "sf G x x"
  by (simp add: sf_def)

lemma sf_trans [trans]: "sf G x y \<Longrightarrow> sf G y z \<Longrightarrow> sf G x z"
  by (simp add: sf_def)

declare sf_refl [cong "sf G"]

ML \<open>
local
  open Extended_Cong_Test;
  val ctxt0 = \<^context>;
  fun symmetry_is name ctxt s expected = check_rule name ctxt (symmetry_of ctxt s) expected;
in

val _ = symmetry_is "the instance of a general rule" ctxt0 "sf kK a b"
  (SOME "sf kK l r \<Longrightarrow> msym (sf kK) \<Longrightarrow> sf kK r l");
val _ = symmetry_is "sa has a rule of its own, declared earlier: the general rule, the latest"
  ctxt0 "sa kK a b" (SOME "sa kK l r \<Longrightarrow> msym (sa kK) \<Longrightarrow> sa kK r l");
val _ = symmetry_is "sh has no rule of its own: the general rule" ctxt0 "sh kK a b"
  (SOME "sh kK l r \<Longrightarrow> msym (sh kK) \<Longrightarrow> sh kK r l");

end
\<close>

end
