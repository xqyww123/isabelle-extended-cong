(* An interpretation of the locale gl whose rewrites clause turns its relation rx into another,
   ry: the registration is turned the same way, so ry is registered and rx is not, the copies of
   the rules are extended rules of ry, and they rewrite.  Any failing check fails the build. *)

theory Extended_Cong_Test_Replay_Rewrites
  imports Extended_Cong_Test_Replay_Locale
begin

definition rx :: "unit \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where "rx G x y \<longleftrightarrow> x mod 2 = y mod 2"
definition ry :: "unit \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where "ry G x y \<longleftrightarrow> x mod 2 = y mod 2"
definition sm :: "unit \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where "sm G x y = 0"
definition sp :: "unit \<Rightarrow> nat \<Rightarrow> bool" where "sp G x \<longleftrightarrow> True"
definition sq :: "unit \<Rightarrow> nat \<Rightarrow> bool" where "sq G x \<longleftrightarrow> True"
definition sh :: "nat \<Rightarrow> nat \<Rightarrow> nat" where "sh x y = x + y"
definition ra :: nat where "ra = 3"
definition rb :: nat where "rb = 5"

lemma ry_ab: "ry () ra rb"
  by (simp add: ry_def ra_def rb_def)

interpretation R: gl rx sm sp sq sh
  rewrites "rx = ry"
  by unfold_locales (auto simp: rx_def ry_def sm_def sp_def sq_def fun_eq_iff)

ML \<open>
local
  open Extended_Cong_Test;
  val ctxt = \<^context>;
in
  val _ =
    check "the relation the interpretation turns into ry is registered"
      (is_some (Cong_Entailment.read_statement ctxt \<^prop>\<open>ry () a b\<close>)) (K "not registered");
  val _ =
    check "rx, which the interpretation turns into ry, is not registered"
      (is_none (Cong_Entailment.read_statement ctxt \<^prop>\<open>rx () a b\<close>)) (K "registered");
  val _ = probe "the copies rewrite at ry" (Simplifier.add_simps @{thms ry_ab} ctxt)
    \<^term>\<open>ry () (sm () ra c) z\<close> (SOME \<^term>\<open>ry () (sm () rb c) z\<close>) [];
  val _ = check_table ctxt "the copy of E" "Extended_Cong_Test_Replay_Rewrites.ry"
    "ordinary: none / extended: \<lbrakk>?G \<equiv> ?G'; ry ?G ?x ?x'; ry ?G ?y ?y'\<rbrakk> \<Longrightarrow> \
    \ry ?G ?x ?y \<equiv> ry ?G' ?x' ?y' / weak: false";
  val _ = check_table ctxt "the copy of M" "Extended_Cong_Test_Replay_Rewrites.sm"
    "ordinary: none / extended: \<lbrakk>?G \<equiv> ?G'; ry ?G ?x ?x'; ry ?G ?y ?y'\<rbrakk> \<Longrightarrow> \
    \ry ?G (sm ?G ?x ?y) (sm ?G' ?x' ?y') / weak: false";
  val _ = check_table ctxt "the copy of P" "Extended_Cong_Test_Replay_Rewrites.sp"
    "ordinary: none / extended: \<lbrakk>?G \<equiv> ?G'; ry ?G ?x ?x'\<rbrakk> \<Longrightarrow> sp ?G ?x \<equiv> sp ?G' ?x' / \
    \weak: false";
end
\<close>

end
