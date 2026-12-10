(* One entailment rule, whose condition asks the same question:
   (\<And>x y. rk1 G x y \<Longrightarrow> rk G x y) \<Longrightarrow> rk1 G x y \<Longrightarrow> rk G x y.  The engine has a path from rk1 G0 to
   rk G0 whose condition is never proved.  At simp_depth_limit L the condition is tried once at each
   depth from 1 to L, in one call of the simplifier, and never reaches the slot or the prover.  The
   limits stay small, so that a condition tried more often shows in the counters, not in the time
   of the build.  Any failing check fails the build. *)

theory Extended_Cong_Test_Entailment_Self
  imports Extended_Cong_Test_Entailment_Base
begin

declare self_ent [cong entailment]

ML \<open>
local
  open Entailment_Test;
  val ctxt = \<^context>;
  val t = \<^term>\<open>wr G0 (hk2 G0 a1)\<close>;
  fun case_of what bundles observe extra n =
    rewrite (what ^ ", simp_depth_limit=" ^ string_of_int n)
      (cfg' bundles (SOME n) observe extra) ctxt t Same (counts (1, n, n, 0, n, 2 * n, 0, 0));
  val with_rk = ["b_wr", "b_rk", "b_hk2", "b_step", "b_pk"];
  val without_rk = ["b_wr", "b_hk2", "b_step", "b_pk"];
  val refusing = Raw_Simplifier.add_condition_solver ("refuse", refuse_two_binders);
in

val _ = List.app (case_of "without the relation's own cong rule" without_rk true I)
  [1, 2, 3, 4, 6, 8];
val _ = List.app (case_of "with the relation's own cong rule" with_rk true I)
  [1, 2, 3, 4, 5, 6, 7, 8];
val _ = List.app (case_of "with the relation's own cong rule, without the observer" with_rk false I)
  [4, 8];
val _ = List.app
  (case_of "with the relation's own cong rule and an item that accepts such conditions and \
    \proves none" with_rk true refusing)
  [1, 2, 3, 4, 8];

end
\<close>

end
