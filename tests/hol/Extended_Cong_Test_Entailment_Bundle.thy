(* An entailment rule included from a bundle is used as one declared in the theory; without the
   bundle the condition is not proved.  Any failing check fails the build. *)

theory Extended_Cong_Test_Entailment_Bundle
  imports Extended_Cong_Test_Entailment_Base
begin

bundle e_one = rk1_rk [cong entailment]

ML \<open>
local
  open Entailment_Test;
in
val _ =
  rewrite "hk2, the entailment rule from a bundle"
    (cfg ["e_one", "b_wr", "b_hk2", "b_step", "b_pk"] NONE) \<^context>
    \<^term>\<open>wr G0 (hk2 G0 a1)\<close> (To \<^term>\<open>wr G0 (hk2 G0 a2)\<close>) (counts (1, 2, 0, 0, 1, 2, 0, 1));
val _ =
  rewrite "hk2 without the bundle of the entailment rule"
    (cfg ["b_wr", "b_hk2", "b_step", "b_pk"] NONE) \<^context>
    \<^term>\<open>wr G0 (hk2 G0 a1)\<close> Same (counts (4, 1, 1, 0, 1, 2, 1, 0));
end
\<close>

end
