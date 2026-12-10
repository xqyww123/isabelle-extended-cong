(* An entailment rule between two instances of a lifted relation, whose condition has the
   entailment shape: hl_cong concludes rl (rk1 G) and is used at a position of rl (rk G); the
   engine's path is rl_mono, its condition \<And>x y. rk1 G0 x y \<Longrightarrow> rk G0 x y goes to the entailment
   step, whose path is rk1_rk with the condition pk G0.  Any failing check fails the build. *)

theory Extended_Cong_Test_Entailment_Lifted
  imports Extended_Cong_Test_Entailment_Base
begin

declare rl_rk_refl [cong "rl (rk G)"] rl_rk1_refl [cong "rl (rk1 G)"]
declare rk1_rk [cong entailment]
declare rl_mono [cong entailment "rl R'"]

bundle b_wl = wl_cong [cong "rl (rk G)"]
bundle b_hl = hl_cong [cong "rl (rk1 G)"]
bundle b_lstep = l_step [simp]
bundle b_lstep0 = l_step0 [simp]

ML \<open>
local
  open Entailment_Test;
  val ctxt = \<^context>;
  fun rw name bundles t expect checks =
    rewrite name (cfg bundles NONE) ctxt t expect (counts checks);
in

val _ = rw "a path whose condition has the entailment shape, pk G0 provable"
  ["b_wl", "b_hl", "b_lstep", "b_pk"]
  \<^term>\<open>wl G0 (hl G0 [a1])\<close> (To \<^term>\<open>wl G0 (hl G0 [a2])\<close>) (1, 2, 0, 0, 2, 4, 0, 1);
val _ = rw "the same, pk G0 not provable" ["b_wl", "b_hl", "b_lstep"]
  \<^term>\<open>wl G0 (hl G0 [a1])\<close> Same (2, 2, 2, 0, 2, 4, 0, 1);
val _ = rw "a rewrite rule of rl (rk1 G0) at a position of rl (rk G0), pk G0 provable"
  ["b_wl", "b_lstep0", "b_pk"]
  \<^term>\<open>wl G0 [a1]\<close> (To \<^term>\<open>wl G0 [a2]\<close>) (1, 2, 0, 0, 2, 4, 0, 1);
val _ = rw "the same, pk G0 not provable" ["b_wl", "b_lstep0"]
  \<^term>\<open>wl G0 [a1]\<close> Same (2, 2, 2, 0, 2, 4, 0, 1);

end
\<close>

end
