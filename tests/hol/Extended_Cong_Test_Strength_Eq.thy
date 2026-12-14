(* Entailment from \<equiv>: the relation rw G is registered with a reflexivity theorem whose condition
   okr G is not proved here (no item of the slot accepts it, and the prover cannot: okr_def is no
   simp rule), so its reflexivity is not proved here and \<equiv> does not entail it directly.  rw G entails eqs G without condition; with the bundle n_to_rw also eqs G entails
   rw G.  The three answers as conditions of rules; a node with a rule concluding \<equiv> beside a rule
   concluding rw kK, at eqs kK.  Any failing check fails the build. *)

theory Extended_Cong_Test_Strength_Eq
  imports Extended_Cong_Test_Strength_Base
begin

definition rw :: "mstr \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where "rw G x y \<longleftrightarrow> x mod 4 = y mod 4"
definition okr :: "mstr \<Rightarrow> bool" where "okr G \<longleftrightarrow> True"

lemma rw_refl: "okr G \<Longrightarrow> rw G x x"
  and rw_trans [trans]: "rw G x y \<Longrightarrow> rw G y z \<Longrightarrow> rw G x z"
  and rw_eqs: "rw G x y \<Longrightarrow> eqs G x y"
  and eqs_rw: "eqs G x y \<Longrightarrow> rw G x y"
  by (simp_all add: rw_def eqs_def)

declare rw_refl [cong "rw G"] rw_eqs [cong entailment]

bundle n_to_rw = eqs_rw [cong entailment]


section \<open>The three answers, each as the condition of a rule\<close>

text \<open>A condition of the shape \<open>\<And>x y. A x y \<Longrightarrow> B x y\<close> is proved by the same recipe as an
  entailment of the choice: from \<open>\<equiv>\<close> by the target's reflexivity and transitivity here, else by
  an engine path.  Each rule below is usable exactly when its condition is proved.\<close>

definition q1 :: "int \<Rightarrow> int" where "q1 u = 0"
definition q2 :: "int \<Rightarrow> int" where "q2 u = 0"
definition q3 :: "int \<Rightarrow> int" where "q3 u = 0"

lemma q1_cong: "(\<And>x y::int. x \<equiv> y \<Longrightarrow> eqs kK x y) \<Longrightarrow> eqs kK u u' \<Longrightarrow> eqs kK (q1 u) (q1 u')"
  unfolding q1_def eqs_def by (rule refl)

lemma q2_cong: "(\<And>x y. eqs kK x y \<Longrightarrow> rw kK x y) \<Longrightarrow> eqs kK u u' \<Longrightarrow> eqs kK (q2 u) (q2 u')"
  unfolding q2_def eqs_def by (rule refl)

lemma q3_cong: "(\<And>x y::int. x \<equiv> y \<Longrightarrow> rw kK x y) \<Longrightarrow> eqs kK u u' \<Longrightarrow> eqs kK (q3 u) (q3 u')"
  unfolding q3_def eqs_def by (rule refl)

lemma lk: "eqs kK (atm 961) (atm 962)"
  by (simp add: eqs_def atm_def)

bundle q_rules = q1_cong [cong "eqs kK"] q2_cong [cong "eqs kK"] q3_cong [cong "eqs kK"] lk [simp]


section \<open>The node: a rule concluding \<open>\<equiv>\<close> beside a rule concluding \<open>rw kK\<close>, at \<open>eqs kK\<close>\<close>

text \<open>pf_d concludes \<open>rw kK\<close> and rewrites x; pf_e concludes an equation and rewrites y; the
  left sides are the same.\<close>

definition pf :: "int \<Rightarrow> int \<Rightarrow> int" where "pf x y = 0"

lemma pf_d: "eqs kK x x' \<Longrightarrow> rw kK (pf x y) (pf x' y)"
  and pf_e: "eqs kK y y' \<Longrightarrow> pf x y = pf x y'"
  by (simp_all add: pf_def rw_def)

bundle c_de = pf_d [cong "rw kK"] pf_e [cong "eqs kK"] lk [simp]
bundle c_ed = pf_e [cong "eqs kK"] pf_d [cong "rw kK"] lk [simp]

ML \<open>
local
  open Strength_Test;
  val log = new ();
  val ctxt0 = \<^context>;
  val node = \<^term>\<open>eqs kK (pf (atm 961) (atm 961)) w\<close>;
  fun run bs =
   (engine log ctxt0 bs \<^term>\<open>rw kK\<close> \<^term>\<open>eqs kK\<close>;
    engine log ctxt0 bs \<^term>\<open>eqs kK\<close> \<^term>\<open>rw kK\<close>;
    probe log "condition  ==  entails eqs kK   (q1)" ctxt0 (bs @ ["q_rules"])
      \<^term>\<open>eqs kK (q1 (atm 961)) w\<close>;
    probe log "condition  eqs kK entails rw kK (q2)" ctxt0 (bs @ ["q_rules"])
      \<^term>\<open>eqs kK (q2 (atm 961)) w\<close>;
    probe log "condition  ==  entails rw kK    (q3)" ctxt0 (bs @ ["q_rules"])
      \<^term>\<open>eqs kK (q3 (atm 961)) w\<close>;
    probe log "node      c_de (pf_e declared last)" ctxt0 (bs @ ["c_de"]) node;
    probe log "node      c_ed (pf_d declared last)" ctxt0 (bs @ ["c_ed"]) node);
  (*the lines recorded*)
  val expected =
   ["engine    rw kK  entails  eqs kK: Entails; conditions of the first path []; its theorem: rw \
     \kK x y \<Longrightarrow> eqs kK x y; paths of the same cost: 0",
    "engine    eqs kK  entails  rw kK: No_Rule",
    "condition  ==  entails eqs kK   (q1): eqs kK (q1 (atm 961)) w   ==>   eqs kK (q1 (atm 962)) \
     \w\n      candidates=2, attempts=2, taken=2, engine_questions=0, normal_forms=0, \
     \condition_proofs=1, condition_failures=0, refl_trans_failures=0, relation_steps=1",
    "condition  eqs kK entails rw kK (q2): eqs kK (q2 (atm 961)) w   ==>   eqs kK (q2 (atm 961)) w \
     \  (UNCHANGED)\n      candidates=2, attempts=2, taken=1, engine_questions=1, normal_forms=2, \
     \condition_proofs=2, condition_failures=2, refl_trans_failures=0, relation_steps=0",
    "condition  ==  entails rw kK    (q3): eqs kK (q3 (atm 961)) w   ==>   eqs kK (q3 (atm 961)) w \
     \  (UNCHANGED)\n      candidates=2, attempts=2, taken=1, engine_questions=0, normal_forms=0, \
     \condition_proofs=3, condition_failures=3, refl_trans_failures=1, relation_steps=0",
    "node      c_de (pf_e declared last): eqs kK (pf (atm 961) (atm 961)) w   ==>   eqs kK (pf \
     \(atm 961) (atm 962)) w\n      candidates=3, attempts=2, taken=2, engine_questions=2, \
     \normal_forms=2, condition_proofs=1, condition_failures=1, refl_trans_failures=1, \
     \relation_steps=1",
    "node      c_ed (pf_d declared last): eqs kK (pf (atm 961) (atm 961)) w   ==>   eqs kK (pf \
     \(atm 962) (atm 961)) w\n      candidates=3, attempts=2, taken=2, engine_questions=2, \
     \normal_forms=2, condition_proofs=0, condition_failures=0, refl_trans_failures=0, \
     \relation_steps=1",
    "engine    rw kK  entails  eqs kK: Entails; conditions of the first path []; its theorem: rw \
     \kK x y \<Longrightarrow> eqs kK x y; paths of the same cost: 0",
    "engine    eqs kK  entails  rw kK: Entails; conditions of the first path []; its theorem: eqs \
     \kK x y \<Longrightarrow> rw kK x y; paths of the same cost: 0",
    "condition  ==  entails eqs kK   (q1): eqs kK (q1 (atm 961)) w   ==>   eqs kK (q1 (atm 962)) \
     \w\n      candidates=2, attempts=2, taken=2, engine_questions=0, normal_forms=0, \
     \condition_proofs=1, condition_failures=0, refl_trans_failures=0, relation_steps=1",
    "condition  eqs kK entails rw kK (q2): eqs kK (q2 (atm 961)) w   ==>   eqs kK (q2 (atm 962)) \
     \w\n      candidates=2, attempts=2, taken=2, engine_questions=1, normal_forms=2, \
     \condition_proofs=1, condition_failures=0, refl_trans_failures=0, relation_steps=1",
    "condition  ==  entails rw kK    (q3): eqs kK (q3 (atm 961)) w   ==>   eqs kK (q3 (atm 961)) w \
     \  (UNCHANGED)\n      candidates=2, attempts=2, taken=1, engine_questions=0, normal_forms=0, \
     \condition_proofs=3, condition_failures=3, refl_trans_failures=1, relation_steps=0",
    "node      c_de (pf_e declared last): eqs kK (pf (atm 961) (atm 961)) w   ==>   eqs kK (pf \
     \(atm 962) (atm 961)) w\n      candidates=3, attempts=2, taken=2, engine_questions=2, \
     \normal_forms=2, condition_proofs=0, condition_failures=0, refl_trans_failures=0, \
     \relation_steps=1",
    "node      c_ed (pf_d declared last): eqs kK (pf (atm 961) (atm 961)) w   ==>   eqs kK (pf \
     \(atm 962) (atm 961)) w\n      candidates=3, attempts=2, taken=2, engine_questions=2, \
     \normal_forms=2, condition_proofs=0, condition_failures=0, refl_trans_failures=0, \
     \relation_steps=1"];
in
  val _ = run [];
  val _ = run ["n_to_rw"];
  val _ = check_lines log expected;
end
\<close>

end
