(* The congruence rule hq_cong was declared in Extended_Cong_Test_Entailment_Base, where rq G was
   no registered relation: there its condition \<And>x y. rq G x y \<Longrightarrow> rk G x y stated no entailment
   between two registered relations.  Here rq G is registered and the entailment rule
   rq G x y \<Longrightarrow> rk G x y declared; the rule stored in the simpset is not declared again.  Any
   failing check fails the build. *)

theory Extended_Cong_Test_Entailment_Late
  imports Extended_Cong_Test_Entailment_Base
begin

ML \<open>
  Entailment_Test.rewrite "before rq G is registered: hq"
    (Entailment_Test.cfg ["b_wr", "b_step"] NONE) \<^context> \<^term>\<open>wr G0 (hq G0 a1)\<close> Entailment_Test.Same
    (Entailment_Test.counts (4, 1, 1, 0, 0, 0, 1, 0))
\<close>

declare rq_refl [cong "rq G"]
declare rq_rk [cong entailment]

ML \<open>
  Entailment_Test.rewrite "after rq G is registered and the entailment rule declared: hq"
    (Entailment_Test.cfg ["b_wr", "b_step"] NONE) \<^context>
    \<^term>\<open>wr G0 (hq G0 a1)\<close> (Entailment_Test.To \<^term>\<open>wr G0 (hq G0 a2)\<close>)
    (Entailment_Test.counts (1, 1, 0, 0, 1, 2, 0, 0))
\<close>

end
