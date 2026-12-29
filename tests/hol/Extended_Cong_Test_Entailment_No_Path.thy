(* A condition shaped as an entailment for which the engine has no path, from rk1 G0 to rk G0:
   the only entailment rule from an rk1 to an rk is for the parameter G1, so the engine is asked
   and finds none; the condition goes on to the slot and the prover.  Any failing check fails the
   build. *)

theory Extended_Cong_Test_Entailment_No_Path
  imports Extended_Cong_Test_Entailment_Base
begin

declare rk1_rk [where G = G1, cong entailment]

ML \<open>
local
  open Entailment_Test;
  val ctxt = \<^context>;
  fun rw name bundles t expect checks =
    rewrite name (cfg bundles NONE) ctxt t expect (counts checks);
  fun tac name bundles prop expect checks =
    tactic name (cfg bundles NONE) ctxt prop expect (counts checks);
  val premise = \<^prop>\<open>\<And>x y. rk1 G0 x y \<Longrightarrow> rk G0 x y\<close>;
  val goal = Logic.mk_implies (premise, \<^prop>\<open>wr G0 (hk2 G0 a1)\<close>);
  val goal' = Logic.mk_implies (premise, \<^prop>\<open>wr G0 (hk2 G0 a2)\<close>);
  val other = Logic.mk_implies (\<^prop>\<open>\<And>x y. rk G0 x y \<Longrightarrow> rk1 G0 x y\<close>, \<^prop>\<open>wr G0 (hk2 G0 a1)\<close>);
in

(*no path and no premise*)
val _ = rw "no path: hk2, without the relation's own cong rule" ["b_wr", "b_hk2", "b_step", "b_pk"]
  \<^term>\<open>wr G0 (hk2 G0 a1)\<close> Same (4, 1, 1, 0, 1, 2, 1, 0);
val _ = rw "no path: hk2, with the relation's own cong rule"
  ["b_wr", "b_rk", "b_hk2", "b_step", "b_pk"]
  \<^term>\<open>wr G0 (hk2 G0 a1)\<close> Same (4, 1, 1, 0, 2, 4, 1, 0);

(*no path, and the entailment is a premise of the goal*)
val _ = tac "the entailment a premise of the goal, without the relation's own cong rule"
  ["b_wr", "b_hk2", "b_step", "b_pk"] goal (Goal goal') (3, 1, 0, 0, 1, 2, 1, 0);
val _ = tac "the entailment a premise of the goal, with the relation's own cong rule"
  ["b_wr", "b_rk", "b_hk2", "b_step", "b_pk"] goal (Goal goal') (3, 1, 0, 0, 2, 4, 1, 0);
val _ = tac "the premise is another entailment (rk to rk1)" ["b_wr", "b_hk2", "b_step", "b_pk"]
  other (Goal other) (4, 1, 1, 0, 1, 2, 1, 0);

end
\<close>

end
