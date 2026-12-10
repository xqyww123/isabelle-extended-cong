(* The engine hands back the cheapest path and the paths of the same cost only: r1 (gA entails
   gB) and r2 (gB entails gC), each under the provable condition okc; r3, gA entails gC under
   badc, which is true but which the simplifier cannot prove.  Without r3 the engine composes r1
   and r2; with r3 the cheapest path from gA to gC is r3 alone, and the composed path is not
   handed back.  Any failing check fails the build. *)

theory Extended_Cong_Test_Strength_Cheapest_Path
  imports Extended_Cong_Test_Strength_Base
begin

definition gA :: mstr where "gA = MStr 21"
definition gB :: mstr where "gB = MStr 22"
definition gC :: mstr where "gC = MStr 23"
definition okc :: bool where "okc \<longleftrightarrow> True"
definition badc :: bool where "badc \<longleftrightarrow> True"

lemma okc_I [simp]: "okc"
  by (simp add: okc_def)

lemma r1: "okc \<Longrightarrow> eqs gA x y \<Longrightarrow> eqs gB x y"
  and r2: "okc \<Longrightarrow> eqs gB x y \<Longrightarrow> eqs gC x y"
  and r3: "badc \<Longrightarrow> eqs gA x y \<Longrightarrow> eqs gC x y"
  by (simp_all add: eqs_def)

declare r1 [cong entailment] r2 [cong entailment]

bundle with_r3 = r3 [cong entailment]

lemma tA: "eqs gA (atm 911) (atm 912)" and tB: "eqs gB (atm 921) (atm 922)"
  and tC: "eqs gC (atm 931) (atm 932)"
  by (simp_all add: eqs_def atm_def)

bundle leaves = tA [simp] tB [simp] tC [simp]

ML \<open>
local
  open Strength_Test;
  val log = new ();
  val ctxt0 = \<^context>;
  val A = \<^term>\<open>eqs gA\<close> and B = \<^term>\<open>eqs gB\<close> and C = \<^term>\<open>eqs gC\<close>;
  fun at S n = S $ (\<^Const>\<open>atm\<close> $ HOLogic.mk_number \<^Type>\<open>nat\<close> n) $ Free ("w", \<^Type>\<open>int\<close>);
  (*the engine's answers, then the rewrite rule of T at the position of S*)
  fun run bs =
   (List.app (fn (T, S) => engine log ctxt0 bs T S) [(A, B), (B, C), (A, C), (C, A)];
    probe log "reach     gA at gB" ctxt0 ("leaves" :: bs) (at B 911);
    probe log "reach     gB at gC" ctxt0 ("leaves" :: bs) (at C 921);
    probe log "reach     gA at gC" ctxt0 ("leaves" :: bs) (at C 911));
  (*the lines recorded*)
  val expected =
   ["engine    eqs gA  entails  eqs gB: Entails; conditions of the first path [okc]; its theorem: \
     \\<lbrakk>okc; eqs gA x y\<rbrakk> \<Longrightarrow> eqs gB x y; paths of the same cost: 0",
    "engine    eqs gB  entails  eqs gC: Entails; conditions of the first path [okc]; its theorem: \
     \\<lbrakk>okc; eqs gB x y\<rbrakk> \<Longrightarrow> eqs gC x y; paths of the same cost: 0",
    "engine    eqs gA  entails  eqs gC: Entails; conditions of the first path [okc, okc]; its \
     \theorem: \<lbrakk>okc; okc; eqs gA x y\<rbrakk> \<Longrightarrow> eqs gC x y; paths of the same cost: 0",
    "engine    eqs gC  entails  eqs gA: No_Rule",
    "reach     gA at gB: eqs gB (atm 911) w   ==>   eqs gB (atm 912) w\n      candidates=1, \
     \attempts=1, taken=1, engine_questions=1, normal_forms=2, condition_proofs=1, \
     \condition_failures=0, refl_trans_failures=0, relation_steps=1",
    "reach     gB at gC: eqs gC (atm 921) w   ==>   eqs gC (atm 922) w\n      candidates=1, \
     \attempts=1, taken=1, engine_questions=1, normal_forms=2, condition_proofs=1, \
     \condition_failures=0, refl_trans_failures=0, relation_steps=1",
    "reach     gA at gC: eqs gC (atm 911) w   ==>   eqs gC (atm 912) w\n      candidates=1, \
     \attempts=1, taken=1, engine_questions=1, normal_forms=2, condition_proofs=1, \
     \condition_failures=0, refl_trans_failures=0, relation_steps=1",
    "engine    eqs gA  entails  eqs gB: Entails; conditions of the first path [okc]; its theorem: \
     \\<lbrakk>okc; eqs gA x y\<rbrakk> \<Longrightarrow> eqs gB x y; paths of the same cost: 0",
    "engine    eqs gB  entails  eqs gC: Entails; conditions of the first path [okc]; its theorem: \
     \\<lbrakk>okc; eqs gB x y\<rbrakk> \<Longrightarrow> eqs gC x y; paths of the same cost: 0",
    "engine    eqs gA  entails  eqs gC: Entails; conditions of the first path [badc]; its theorem: \
     \\<lbrakk>badc; eqs gA x y\<rbrakk> \<Longrightarrow> eqs gC x y; paths of the same cost: 0",
    "engine    eqs gC  entails  eqs gA: No_Rule",
    "reach     gA at gB: eqs gB (atm 911) w   ==>   eqs gB (atm 912) w\n      candidates=1, \
     \attempts=1, taken=1, engine_questions=1, normal_forms=2, condition_proofs=1, \
     \condition_failures=0, refl_trans_failures=0, relation_steps=1",
    "reach     gB at gC: eqs gC (atm 921) w   ==>   eqs gC (atm 922) w\n      candidates=1, \
     \attempts=1, taken=1, engine_questions=1, normal_forms=2, condition_proofs=1, \
     \condition_failures=0, refl_trans_failures=0, relation_steps=1",
    "reach     gA at gC: eqs gC (atm 911) w   ==>   eqs gC (atm 911) w   (UNCHANGED)\n      \
     \candidates=1, attempts=1, taken=1, engine_questions=1, normal_forms=2, condition_proofs=1, \
     \condition_failures=1, refl_trans_failures=0, relation_steps=0"];
in
  val _ = run [];
  val _ = run ["with_r3"];
  val _ = check_lines log expected;
end
\<close>

end
