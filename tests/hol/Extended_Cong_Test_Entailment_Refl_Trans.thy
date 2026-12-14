(* The relation rg G: its reflexivity theorem and transitivity rule have the condition
   \<And>x y. rk1 G x y \<Longrightarrow> rk G x y, which the engine can answer (rk1_rk, with pk G0 provable).
   Conditions of reflexivity and transitivity are proved as every condition: the entailment
   answers this one, whether an item of the slot accepts it or not.  hkg_cong has the condition
   \<And>x y. x \<equiv> y \<Longrightarrow> rg G x y: the Pure equality entails rg G0 where the reflexivity and
   transitivity of rg G0 are proved.  The relation rp G has the ordinary condition pk G, which no
   item of the slot accepts: it is used where the prover proves pk G0.  rk1_rk is declared by
   [cong "rk G"], as an entailment rule.  Any failing check fails the build. *)

theory Extended_Cong_Test_Entailment_Refl_Trans
  imports Extended_Cong_Test_Entailment_Base
begin

definition rp :: "estr \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where "rp G x y \<longleftrightarrow> True"
definition wp :: "estr \<Rightarrow> int \<Rightarrow> bool" where "wp G x \<longleftrightarrow> True"

lemma rp_refl: "pk G \<Longrightarrow> rp G x x" by (simp (no_asm) add: rp_def)
lemma rp_trans [trans]: "pk G \<Longrightarrow> rp G x y \<Longrightarrow> rp G y z \<Longrightarrow> rp G x z"
  by (simp (no_asm) add: rp_def)
lemma wp_cong: "rp G x x' \<Longrightarrow> wp G x = wp G x'" by (simp (no_asm) add: wp_def)
lemma p_step: "rp G a1 a2" by (simp (no_asm) add: rp_def)

declare rg_refl [cong "rg G"] rp_refl [cong "rp G"]

text \<open>The entailment rule declared by \<open>[cong "rk G"]\<close>, its conclusion's relation: as
  \<open>[cong entailment]\<close> declares it.\<close>

declare rk1_rk [cong "rk G"]

bundle b_wg = wg_cong [cong "rg G"]
bundle b_gstep = g_step [simp]
bundle b_hkg = hkg_cong [cong "rk G"]
bundle b_wp = wp_cong [cong "rp G"]
bundle b_pstep = p_step [simp]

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
  \<^term>\<open>wg G0 a1\<close> (To \<^term>\<open>wg G0 a2\<close>) (1, 2, 0, 1, 1, 2, 0, 1);
val _ = rw "the same, an item without a solve function accepts it: the entailment answers first"
  ["b_wg", "b_gstep", "b_pk"] with_item
  \<^term>\<open>wg G0 a1\<close> (To \<^term>\<open>wg G0 a2\<close>) (1, 2, 0, 1, 1, 2, 0, 1);
val _ = rw "from the Pure equality into rg G0, its reflexivity and transitivity proved"
  ["b_wr", "b_hkg", "b_step", "b_pk"] with_item
  \<^term>\<open>wr G0 (hkg G0 a1)\<close> (To \<^term>\<open>wr G0 (hkg G0 a2)\<close>) (1, 3, 0, 1, 1, 2, 0, 1);
val _ = rw "an ordinary condition of reflexivity and transitivity, proved by the prover"
  ["b_wp", "b_pstep", "b_pk"] I
  \<^term>\<open>wp G0 a1\<close> (To \<^term>\<open>wp G0 a2\<close>) (1, 1, 0, 1, 0, 0, 0, 1);
val _ = rw "the same, not proved: the relation is not used"
  ["b_wp", "b_pstep"] I
  \<^term>\<open>wp G0 a1\<close> Same (2, 1, 1, 0, 0, 0, 0, 1);

(*[cong "rk G"] stored rk1_rk as an entailment rule; [cong del "rk G"] deletes it*)
fun stored ctxt' =
  exists (fn th => Thm.eq_thm_prop (th, @{thm rk1_rk}))
    (Cong_Entailment.dest_rules (Context.Proof ctxt'));
val _ = Extended_Cong_Test.check "[cong \"rk G\"] on an entailment rule: stored by the engine"
  (stored ctxt) (K "rk1_rk is not among the entailment rules");
val _ = Extended_Cong_Test.check "[cong del \"rk G\"] on it: deleted"
  (not (stored (Extended_Cong_Test.declare_in ctxt "cong del \"rk G\"" @{thm rk1_rk})))
  (K "rk1_rk is still among the entailment rules");

end
\<close>

end
