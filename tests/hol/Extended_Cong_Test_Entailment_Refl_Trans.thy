(* The relation rg G: its reflexivity theorem and transitivity rule have the condition
   \<And>x y. rk1 G x y \<Longrightarrow> rk G x y, which the engine can answer (rk1_rk, with pk G0 provable).
   Conditions of reflexivity and transitivity pass the test of the slot first.  hkg_cong has the
   condition \<And>x y. x \<equiv> y \<Longrightarrow> rg G x y: the Pure equality entails rg G0 where the reflexivity and
   transitivity of rg G0 are proved.  Any failing check fails the build. *)

theory Extended_Cong_Test_Entailment_Refl_Trans
  imports Extended_Cong_Test_Entailment_Base
begin

declare rg_refl [cong "rg G"]
declare rk1_rk [cong entailment]

bundle b_wg = wg_cong [cong "rg G"]
bundle b_gstep = g_step [simp]
bundle b_hkg = hkg_cong [cong "rk G"]

ML \<open>
local
  open Entailment_Test;
  val ctxt = \<^context>;
  fun rw name bundles extra t expect checks =
    rewrite name (cfg' bundles NONE true extra) ctxt t expect (counts checks);
  val with_item = Raw_Simplifier.add_condition_solver ("two binders", accept_two_binders);
in

val _ = rw "the condition of reflexivity and transitivity, no item of the slot accepts it"
  ["b_wg", "b_gstep", "b_pk"] I
  \<^term>\<open>wg G0 a1\<close> Same (1, 0, 0, 0, 0, 0, 1, 0);
val _ = rw "the same, an item without a solve function accepts it" ["b_wg", "b_gstep", "b_pk"]
  with_item
  \<^term>\<open>wg G0 a1\<close> (To \<^term>\<open>wg G0 a2\<close>) (1, 2, 0, 1, 1, 2, 2, 1);
val _ = rw "from the Pure equality into rg G0, its reflexivity and transitivity proved"
  ["b_wr", "b_hkg", "b_step", "b_pk"] with_item
  \<^term>\<open>wr G0 (hkg G0 a1)\<close> (To \<^term>\<open>wr G0 (hkg G0 a2)\<close>) (1, 3, 0, 1, 1, 2, 2, 1);

end
\<close>

end
