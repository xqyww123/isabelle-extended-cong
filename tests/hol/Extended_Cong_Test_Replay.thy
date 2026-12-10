(* Interpretations of the locale gl: J instantiates eqs by the relation req, so that the rules
   stay extended; I instantiates eqs by HOL's =, so that the copies of the extended rules are
   ordinary and register nothing, while the ordinary rule H registers.  Any failing check fails
   the build. *)

theory Extended_Cong_Test_Replay
  imports Extended_Cong_Test_Replay_Locale
begin

ML \<open>
val replay_none = "ordinary: none / extended: none / weak: false";
val replay_heads_I =
  ["HOL.eq", "Extended_Cong_Test_Replay_Locale.gp", "Extended_Cong_Test_Replay_Locale.gq",
   "Extended_Cong_Test_Replay_Locale.gm", "Extended_Cong_Test_Replay_Locale.gh"];
val replay_heads_J =
  ["Extended_Cong_Test_Replay_Locale.req", "Extended_Cong_Test_Replay_Locale.rp",
   "Extended_Cong_Test_Replay_Locale.rq", "Extended_Cong_Test_Replay_Locale.rm",
   "Extended_Cong_Test_Replay_Locale.rh"];
\<close>

ML \<open>
List.app (fn c =>
  Extended_Cong_Test.check_table \<^context> "before the interpretations" c replay_none)
  (replay_heads_I @ replay_heads_J)
\<close>

interpretation J: gl req rm rp rq rh
  by unfold_locales (auto simp: req_def rm_def rp_def rq_def)

ML \<open>
local
  val chk = Extended_Cong_Test.check_table \<^context> "after interpretation J (eqs := req)";
in
  val _ = chk "Extended_Cong_Test_Replay_Locale.req"
    "ordinary: none / extended: \<lbrakk>?G \<equiv> ?G'; req ?G ?x ?x'; req ?G ?y ?y'\<rbrakk> \<Longrightarrow> \
    \req ?G ?x ?y \<equiv> req ?G' ?x' ?y' / weak: false";
  val _ = chk "Extended_Cong_Test_Replay_Locale.rp"
    "ordinary: none / extended: \<lbrakk>?G \<equiv> ?G'; req ?G ?x ?x'\<rbrakk> \<Longrightarrow> rp ?G ?x \<equiv> rp ?G' ?x' / \
    \weak: false";
  val _ = chk "Extended_Cong_Test_Replay_Locale.rq"
    "ordinary: none / extended: \<lbrakk>?G \<equiv> ?G'; req ?G ?x ?x'\<rbrakk> \<Longrightarrow> rq ?G ?x \<equiv> rq ?G' ?x' / \
    \weak: false";
  val _ = chk "Extended_Cong_Test_Replay_Locale.rm"
    "ordinary: none / extended: \<lbrakk>?G \<equiv> ?G'; req ?G ?x ?x'; req ?G ?y ?y'\<rbrakk> \<Longrightarrow> \
    \req ?G (rm ?G ?x ?y) (rm ?G' ?x' ?y') / weak: false";
  val _ = chk "Extended_Cong_Test_Replay_Locale.rh"
    "ordinary: ?x \<equiv> ?x' \<Longrightarrow> rh ?x ?y \<equiv> rh ?x' ?y / extended: none / weak: true";
end
\<close>

interpretation I: gl "\<lambda>_::unit. (=) :: nat \<Rightarrow> nat \<Rightarrow> bool" gm gp gq gh
  by unfold_locales (auto simp: gm_def gp_def gq_def)

ML \<open>
local
  val chk = Extended_Cong_Test.check_table \<^context> "after interpretation I (eqs := \<lambda>_. (=))";
in
  val _ = List.app (fn c => chk c replay_none) (take 4 replay_heads_I);
  val _ = chk "Extended_Cong_Test_Replay_Locale.gh"
    "ordinary: ?x \<equiv> ?x' \<Longrightarrow> gh ?x ?y \<equiv> gh ?x' ?y / extended: none / weak: true";
end
\<close>

end
