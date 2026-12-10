(* The two entailment rules of Extended_Cong_Test_Entailment_Tie_A in the other order: the rule
   whose condition asks the same question declared first, the rule with the ordinary condition
   pk G declared last, so that the engine hands back the rule with the ordinary condition first.
   The limits stay small.  Any failing check fails the build. *)

theory Extended_Cong_Test_Entailment_Tie_B
  imports Extended_Cong_Test_Entailment_Base
begin

declare self_ent [cong entailment]
declare rk1_rk [cong entailment]

ML \<open>
local
  open Entailment_Test;
  val ctxt = \<^context>;
  val t = \<^term>\<open>wr G0 (hk2 G0 a1)\<close>;
  val u = \<^term>\<open>wr G0 (hk2 G0 a2)\<close>;
  fun case_of what bundles expect checks n =
    rewrite (what ^ ", simp_depth_limit=" ^ string_of_int n) (cfg bundles (SOME n)) ctxt t
      (expect n) (counts (checks n));
  fun proved_result n = if n = 1 then Same else To u;
  (*the first path proves the entailment at depth 2, for L >= 2*)
  fun proved n = if n = 1 then (1, 1, 1, 0, 1, 2, 0, 0) else (1, 2, 0, 0, 1, 2, 0, 1);
  (*pk G0 fails at each of the depths 2 to L, by one call of the simplifier each*)
  fun unproved n = (n, 2 * n - 1, 2 * n - 1, 0, n, 2 * n, 0, n - 1);
in

val _ = List.app
  (case_of "pk G0 provable, with the relation's own cong rule"
    ["b_wr", "b_rk", "b_hk2", "b_step", "b_pk"] proved_result proved)
  [1, 2, 3, 4, 8];
val _ = List.app
  (case_of "pk G0 provable, without the relation's own cong rule"
    ["b_wr", "b_hk2", "b_step", "b_pk"] proved_result proved)
  [2, 4, 8];
val _ = List.app
  (case_of "pk G0 not provable, with the relation's own cong rule"
    ["b_wr", "b_rk", "b_hk2", "b_step"] (K Same) unproved)
  [1, 2, 3, 4, 5, 6, 7, 8];

end
\<close>

end
