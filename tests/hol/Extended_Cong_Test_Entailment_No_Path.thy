(* A condition shaped as an entailment for which the engine has no path, from rk1 G0 to rk G0:
   the only entailment rule from an rk1 to an rk is for the parameter G1, so the engine is asked
   and finds none; the condition goes on to the slot and the prover.  Last, a rule declared within
   the call, by a mksimps handler for a premise: from there on the engine has a path.  Any failing
   check fails the build. *)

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

(*the premise p = ... asks for the path before the handler declares the rule, for the premise ent G0*)
val _ = [false, true] |> List.app (fn once =>
  let
    val rule = @{thm rk1_rk [where G = G0]};
    val handler =
      Simplifier.make_mksimps_handler
       {patterns = [\<^prop>\<open>ent G0\<close>], priority = 1, kept_by_clear_simpset = true,
        handler = fn ctxt' => fn th =>
          SOME ([th RS @{thm Eq_TrueI}],
            Extended_Cong_Test.declare_in ctxt' "cong entailment" rule)};
    val ctxt' = ctxt
      |> Extended_Cong_Test.include_bundles ["b_wr", "b_step1", "b_pk"]
      |> Config.put Raw_Simplifier.simp_conditions_once once
      |> Simplifier.add_mksimps_handler ("declare", handler);
    val th =
      Simplifier.asm_full_rewrite ctxt'
        (Thm.cterm_of ctxt' \<^prop>\<open>p = wr G0 a1 \<Longrightarrow> (ent G0 \<Longrightarrow> q = wr G0 a1) \<Longrightarrow> r\<close>);
  in
    Extended_Cong_Test.check
      ("a rule declared within the call, after the question, simp_conditions_once = " ^
        Bool.toString once)
      (Thm.term_of (Thm.rhs_of th) aconv
        \<^prop>\<open>p = wr G0 a1 \<Longrightarrow> (ent G0 \<Longrightarrow> q = wr G0 a2) \<Longrightarrow> r\<close>)
      (fn () => Extended_Cong_Test.thm_text ctxt' th)
  end);

end
\<close>

end
