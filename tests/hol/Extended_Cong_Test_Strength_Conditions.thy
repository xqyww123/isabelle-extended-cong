(* One general conditional entailment rule, sg H G \<Longrightarrow> eqs H x y \<Longrightarrow> eqs G x y: whether one
   instance entails another here is whether the simplifier proves the condition sg H G here; the
   facts sg ... are simp rules of bundles, the definition of sg is not.  Provability is not
   transitive; the engine answers yes for every pair; a strict cycle from conditions alone at a
   node; a composition through the position's relation.  Any failing check fails the build. *)

theory Extended_Cong_Test_Strength_Conditions
  imports Extended_Cong_Test_Strength_Base
begin

definition sg :: "mstr \<Rightarrow> mstr \<Rightarrow> bool" where "sg H G \<longleftrightarrow> True"

lemma g: "sg H G \<Longrightarrow> eqs H x y \<Longrightarrow> eqs G x y"
  by (simp add: eqs_def)

declare g [cong entailment]


section \<open>A chain: sg hA hB and sg hB hC known, sg hA hC not\<close>

definition hA :: mstr where "hA = MStr 31"
definition hB :: mstr where "hB = MStr 32"
definition hC :: mstr where "hC = MStr 33"
definition hD :: mstr where "hD = MStr 34"

lemma s_ab: "sg hA hB" and s_bc: "sg hB hC" and s_ca: "sg hC hA"
  and s_ad: "sg hA hD" and s_bd: "sg hB hD" and s_cd: "sg hC hD"
  by (simp_all add: sg_def)

bundle chain = s_ab [simp] s_bc [simp]

lemma tA: "eqs hA (atm 911) (atm 912)" and tB: "eqs hB (atm 921) (atm 922)"
  and tC: "eqs hC (atm 931) (atm 932)" and tD: "eqs hD (atm 941) (atm 942)"
  by (simp_all add: eqs_def atm_def)

bundle leaves = tA [simp] tB [simp] tC [simp] tD [simp]


section \<open>A strict cycle from conditions alone, at a node\<close>

text \<open>sg hA hB, sg hB hC, sg hC hA known, the three reverse ones not; each of the three entails
  hD (sg hA hD, sg hB hD, sg hC hD known), and hD entails none of them.\<close>

bundle cyc = s_ab [simp] s_bc [simp] s_ca [simp] s_ad [simp] s_bd [simp] s_cd [simp]

definition node3 :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int" where "node3 x y z = 0"

lemma node3_A: "eqs hA x x' \<Longrightarrow> eqs hA (node3 x y z) (node3 x' y z)"
  and node3_B: "eqs hB y y' \<Longrightarrow> eqs hB (node3 x y z) (node3 x y' z)"
  and node3_C: "eqs hC z z' \<Longrightarrow> eqs hC (node3 x y z) (node3 x y z')"
  and lf: "eqs G (atm 951) (atm 952)"
  by (simp_all add: node3_def eqs_def atm_def)

bundle n_A = node3_A [cong "eqs hA"] lf [simp]
bundle n_B = node3_B [cong "eqs hB"] lf [simp]
bundle n_C = node3_C [cong "eqs hC"] lf [simp]
bundle n_AB = node3_A [cong "eqs hA"] node3_B [cong "eqs hB"] lf [simp]
bundle n_BA = node3_B [cong "eqs hB"] node3_A [cong "eqs hA"] lf [simp]
bundle n_BC = node3_B [cong "eqs hB"] node3_C [cong "eqs hC"] lf [simp]
bundle n_CB = node3_C [cong "eqs hC"] node3_B [cong "eqs hB"] lf [simp]
bundle n_CA = node3_C [cong "eqs hC"] node3_A [cong "eqs hA"] lf [simp]
bundle n_AC = node3_A [cong "eqs hA"] node3_C [cong "eqs hC"] lf [simp]
bundle n_ABC = node3_A [cong "eqs hA"] node3_B [cong "eqs hB"] node3_C [cong "eqs hC"] lf [simp]
bundle n_ACB = node3_A [cong "eqs hA"] node3_C [cong "eqs hC"] node3_B [cong "eqs hB"] lf [simp]
bundle n_CBA = node3_C [cong "eqs hC"] node3_B [cong "eqs hB"] node3_A [cong "eqs hA"] lf [simp]


section \<open>A composition through the position's relation\<close>

text \<open>The position is hN.  hJ entails hN; hL entails hN; with the bundle \<open>thr_nl\<close> also hN
  entails hL.  Nothing proves sg hJ hL, so the direct answer "hJ entails hL" is no in every
  context.  Two rules of one head with the same left side: node2_J concludes hJ (rewrites x),
  node2_L concludes hL (rewrites y).\<close>

definition hJ :: mstr where "hJ = MStr 41"
definition hN :: mstr where "hN = MStr 42"
definition hL :: mstr where "hL = MStr 43"

lemma s_jn: "sg hJ hN" and s_ln: "sg hL hN" and s_nl: "sg hN hL"
  by (simp_all add: sg_def)

bundle thr = s_jn [simp] s_ln [simp]
bundle thr_nl = s_nl [simp]

lemma tJ: "eqs hJ (atm 961) (atm 962)" and tL: "eqs hL (atm 971) (atm 972)"
  and tN: "eqs hN (atm 981) (atm 982)"
  by (simp_all add: eqs_def atm_def)

bundle thr_leaves = tJ [simp] tL [simp] tN [simp]

definition node2 :: "int \<Rightarrow> int \<Rightarrow> int" where "node2 x y = 0"

lemma node2_J: "eqs hJ x x' \<Longrightarrow> eqs hJ (node2 x y) (node2 x' y)"
  and node2_L: "eqs hL y y' \<Longrightarrow> eqs hL (node2 x y) (node2 x y')"
  by (simp_all add: node2_def eqs_def)

bundle n_JL = node2_J [cong "eqs hJ"] node2_L [cong "eqs hL"] lf [simp]
bundle n_LJ = node2_L [cong "eqs hL"] node2_J [cong "eqs hJ"] lf [simp]

ML \<open>
local
  open Strength_Test;
  val log = new ();
  val ctxt0 = \<^context>;
  fun at S n = S $ (\<^Const>\<open>atm\<close> $ HOLogic.mk_number \<^Type>\<open>nat\<close> n) $ Free ("w", \<^Type>\<open>int\<close>);
  val rels =
    [("hA", \<^term>\<open>eqs hA\<close>, 911), ("hB", \<^term>\<open>eqs hB\<close>, 921), ("hC", \<^term>\<open>eqs hC\<close>, 931),
     ("hD", \<^term>\<open>eqs hD\<close>, 941)];
  fun pairs f =
    rels |> List.app (fn x as (_, T, _) => rels |> List.app (fn y as (_, S, _) =>
      if T aconv S then () else f x y));
  val node = \<^term>\<open>eqs hD (node3 (atm 951) (atm 951) (atm 951)) w\<close>;
  val J = \<^term>\<open>eqs hJ\<close> and N = \<^term>\<open>eqs hN\<close> and L = \<^term>\<open>eqs hL\<close>;
  val node_N = \<^term>\<open>eqs hN (node2 (atm 951) (atm 951)) w\<close>;
  fun through bs =
   (probe log "reach     hJ at hN" ctxt0 (bs @ ["thr_leaves"]) (at N 961);
    probe log "reach     hL at hN" ctxt0 (bs @ ["thr_leaves"]) (at N 971);
    probe log "reach     hN at hL" ctxt0 (bs @ ["thr_leaves"]) (at L 981);
    probe log "reach     hJ at hL" ctxt0 (bs @ ["thr_leaves"]) (at L 961);
    probe log "reach     hL at hJ" ctxt0 (bs @ ["thr_leaves"]) (at J 971);
    probe log "reach     hN at hJ" ctxt0 (bs @ ["thr_leaves"]) (at J 981);
    probe log "node      n_JL (node2_L declared last)" ctxt0 (bs @ ["n_JL"]) node_N;
    probe log "node      n_LJ (node2_J declared last)" ctxt0 (bs @ ["n_LJ"]) node_N);
  (*the lines recorded*)
  val expected =
   ["engine    eqs hA  entails  eqs hB: Entails; conditions of the first path [sg hA hB]; its \
     \theorem: \<lbrakk>sg hA hB; eqs hA x y\<rbrakk> \<Longrightarrow> eqs hB x y; paths of the same cost: 0",
    "engine    eqs hB  entails  eqs hA: Entails; conditions of the first path [sg hB hA]; its \
     \theorem: \<lbrakk>sg hB hA; eqs hB x y\<rbrakk> \<Longrightarrow> eqs hA x y; paths of the same cost: 0",
    "engine    eqs hB  entails  eqs hC: Entails; conditions of the first path [sg hB hC]; its \
     \theorem: \<lbrakk>sg hB hC; eqs hB x y\<rbrakk> \<Longrightarrow> eqs hC x y; paths of the same cost: 0",
    "engine    eqs hC  entails  eqs hB: Entails; conditions of the first path [sg hC hB]; its \
     \theorem: \<lbrakk>sg hC hB; eqs hC x y\<rbrakk> \<Longrightarrow> eqs hB x y; paths of the same cost: 0",
    "engine    eqs hA  entails  eqs hC: Entails; conditions of the first path [sg hA hC]; its \
     \theorem: \<lbrakk>sg hA hC; eqs hA x y\<rbrakk> \<Longrightarrow> eqs hC x y; paths of the same cost: 0",
    "engine    eqs hC  entails  eqs hA: Entails; conditions of the first path [sg hC hA]; its \
     \theorem: \<lbrakk>sg hC hA; eqs hC x y\<rbrakk> \<Longrightarrow> eqs hA x y; paths of the same cost: 0",
    "reach     hA at hB: eqs hB (atm 911) w   ==>   eqs hB (atm 912) w\n      candidates=1, \
     \attempts=1, taken=1, engine_questions=1, normal_forms=2, condition_proofs=1, \
     \condition_failures=0, refl_trans_failures=0, relation_steps=1",
    "reach     hB at hC: eqs hC (atm 921) w   ==>   eqs hC (atm 922) w\n      candidates=1, \
     \attempts=1, taken=1, engine_questions=1, normal_forms=2, condition_proofs=1, \
     \condition_failures=0, refl_trans_failures=0, relation_steps=1",
    "reach     hA at hC: eqs hC (atm 911) w   ==>   eqs hC (atm 911) w   (UNCHANGED)\n      \
     \candidates=1, attempts=1, taken=1, engine_questions=1, normal_forms=2, condition_proofs=1, \
     \condition_failures=1, refl_trans_failures=0, relation_steps=0",
    "reach     hB at hA: eqs hA (atm 921) w   ==>   eqs hA (atm 921) w   (UNCHANGED)\n      \
     \candidates=1, attempts=1, taken=1, engine_questions=1, normal_forms=2, condition_proofs=1, \
     \condition_failures=1, refl_trans_failures=0, relation_steps=0",
    "reach     hC at hB: eqs hB (atm 931) w   ==>   eqs hB (atm 931) w   (UNCHANGED)\n      \
     \candidates=1, attempts=1, taken=1, engine_questions=1, normal_forms=2, condition_proofs=1, \
     \condition_failures=1, refl_trans_failures=0, relation_steps=0",
    "reach     hC at hA: eqs hA (atm 931) w   ==>   eqs hA (atm 931) w   (UNCHANGED)\n      \
     \candidates=1, attempts=1, taken=1, engine_questions=1, normal_forms=2, condition_proofs=1, \
     \condition_failures=1, refl_trans_failures=0, relation_steps=0",
    "node      n_A at hB: eqs hB (node3 (atm 951) (atm 951) (atm 951)) w   ==>   eqs hB (node3 \
     \(atm 952) (atm 951) (atm 951)) w\n      candidates=2, attempts=2, taken=2, \
     \engine_questions=1, normal_forms=2, condition_proofs=1, condition_failures=0, \
     \refl_trans_failures=0, relation_steps=1",
    "node      n_A at hC: eqs hC (node3 (atm 951) (atm 951) (atm 951)) w   ==>   eqs hC (node3 \
     \(atm 951) (atm 951) (atm 951)) w   (UNCHANGED)\n      candidates=2, attempts=1, taken=1, \
     \engine_questions=1, normal_forms=2, condition_proofs=1, condition_failures=1, \
     \refl_trans_failures=0, relation_steps=0",
    "node      n_AB at hC: eqs hC (node3 (atm 951) (atm 951) (atm 951)) w   ==>   eqs hC (node3 \
     \(atm 951) (atm 952) (atm 951)) w\n      candidates=3, attempts=2, taken=2, \
     \engine_questions=6, normal_forms=3, condition_proofs=4, condition_failures=3, \
     \refl_trans_failures=0, relation_steps=1",
    "node      n_BA at hC: eqs hC (node3 (atm 951) (atm 951) (atm 951)) w   ==>   eqs hC (node3 \
     \(atm 951) (atm 952) (atm 951)) w\n      candidates=3, attempts=2, taken=2, \
     \engine_questions=6, normal_forms=3, condition_proofs=2, condition_failures=1, \
     \refl_trans_failures=0, relation_steps=1",
    "reach     hA at hB: eqs hB (atm 911) w   ==>   eqs hB (atm 912) w\n      candidates=1, \
     \attempts=1, taken=1, engine_questions=1, normal_forms=2, condition_proofs=1, \
     \condition_failures=0, refl_trans_failures=0, relation_steps=1",
    "reach     hA at hC: eqs hC (atm 911) w   ==>   eqs hC (atm 911) w   (UNCHANGED)\n      \
     \candidates=1, attempts=1, taken=1, engine_questions=1, normal_forms=2, condition_proofs=1, \
     \condition_failures=1, refl_trans_failures=0, relation_steps=0",
    "reach     hA at hD: eqs hD (atm 911) w   ==>   eqs hD (atm 912) w\n      candidates=1, \
     \attempts=1, taken=1, engine_questions=1, normal_forms=2, condition_proofs=1, \
     \condition_failures=0, refl_trans_failures=0, relation_steps=1",
    "reach     hB at hA: eqs hA (atm 921) w   ==>   eqs hA (atm 921) w   (UNCHANGED)\n      \
     \candidates=1, attempts=1, taken=1, engine_questions=1, normal_forms=2, condition_proofs=1, \
     \condition_failures=1, refl_trans_failures=0, relation_steps=0",
    "reach     hB at hC: eqs hC (atm 921) w   ==>   eqs hC (atm 922) w\n      candidates=1, \
     \attempts=1, taken=1, engine_questions=1, normal_forms=2, condition_proofs=1, \
     \condition_failures=0, refl_trans_failures=0, relation_steps=1",
    "reach     hB at hD: eqs hD (atm 921) w   ==>   eqs hD (atm 922) w\n      candidates=1, \
     \attempts=1, taken=1, engine_questions=1, normal_forms=2, condition_proofs=1, \
     \condition_failures=0, refl_trans_failures=0, relation_steps=1",
    "reach     hC at hA: eqs hA (atm 931) w   ==>   eqs hA (atm 932) w\n      candidates=1, \
     \attempts=1, taken=1, engine_questions=1, normal_forms=2, condition_proofs=1, \
     \condition_failures=0, refl_trans_failures=0, relation_steps=1",
    "reach     hC at hB: eqs hB (atm 931) w   ==>   eqs hB (atm 931) w   (UNCHANGED)\n      \
     \candidates=1, attempts=1, taken=1, engine_questions=1, normal_forms=2, condition_proofs=1, \
     \condition_failures=1, refl_trans_failures=0, relation_steps=0",
    "reach     hC at hD: eqs hD (atm 931) w   ==>   eqs hD (atm 932) w\n      candidates=1, \
     \attempts=1, taken=1, engine_questions=1, normal_forms=2, condition_proofs=1, \
     \condition_failures=0, refl_trans_failures=0, relation_steps=1",
    "reach     hD at hA: eqs hA (atm 941) w   ==>   eqs hA (atm 941) w   (UNCHANGED)\n      \
     \candidates=1, attempts=1, taken=1, engine_questions=1, normal_forms=2, condition_proofs=1, \
     \condition_failures=1, refl_trans_failures=0, relation_steps=0",
    "reach     hD at hB: eqs hB (atm 941) w   ==>   eqs hB (atm 941) w   (UNCHANGED)\n      \
     \candidates=1, attempts=1, taken=1, engine_questions=1, normal_forms=2, condition_proofs=1, \
     \condition_failures=1, refl_trans_failures=0, relation_steps=0",
    "reach     hD at hC: eqs hC (atm 941) w   ==>   eqs hC (atm 941) w   (UNCHANGED)\n      \
     \candidates=1, attempts=1, taken=1, engine_questions=1, normal_forms=2, condition_proofs=1, \
     \condition_failures=1, refl_trans_failures=0, relation_steps=0",
    "node      n_AB: eqs hD (node3 (atm 951) (atm 951) (atm 951)) w   ==>   eqs hD (node3 (atm \
     \951) (atm 952) (atm 951)) w\n      candidates=3, attempts=2, taken=2, engine_questions=6, \
     \normal_forms=3, condition_proofs=4, condition_failures=3, refl_trans_failures=0, \
     \relation_steps=1",
    "node      n_BA: eqs hD (node3 (atm 951) (atm 951) (atm 951)) w   ==>   eqs hD (node3 (atm \
     \951) (atm 952) (atm 951)) w\n      candidates=3, attempts=3, taken=2, engine_questions=6, \
     \normal_forms=3, condition_proofs=6, condition_failures=3, refl_trans_failures=0, \
     \relation_steps=1",
    "node      n_BC: eqs hD (node3 (atm 951) (atm 951) (atm 951)) w   ==>   eqs hD (node3 (atm \
     \951) (atm 951) (atm 952)) w\n      candidates=3, attempts=2, taken=2, engine_questions=6, \
     \normal_forms=3, condition_proofs=4, condition_failures=3, refl_trans_failures=0, \
     \relation_steps=1",
    "node      n_CB: eqs hD (node3 (atm 951) (atm 951) (atm 951)) w   ==>   eqs hD (node3 (atm \
     \951) (atm 951) (atm 952)) w\n      candidates=3, attempts=3, taken=2, engine_questions=6, \
     \normal_forms=3, condition_proofs=6, condition_failures=3, refl_trans_failures=0, \
     \relation_steps=1",
    "node      n_CA: eqs hD (node3 (atm 951) (atm 951) (atm 951)) w   ==>   eqs hD (node3 (atm \
     \952) (atm 951) (atm 951)) w\n      candidates=3, attempts=2, taken=2, engine_questions=6, \
     \normal_forms=3, condition_proofs=4, condition_failures=3, refl_trans_failures=0, \
     \relation_steps=1",
    "node      n_AC: eqs hD (node3 (atm 951) (atm 951) (atm 951)) w   ==>   eqs hD (node3 (atm \
     \952) (atm 951) (atm 951)) w\n      candidates=3, attempts=3, taken=2, engine_questions=6, \
     \normal_forms=3, condition_proofs=6, condition_failures=3, refl_trans_failures=0, \
     \relation_steps=1",
    "node      n_ABC: eqs hD (node3 (atm 951) (atm 951) (atm 951)) w   ==>   eqs hD (node3 (atm \
     \951) (atm 951) (atm 952)) w\n      candidates=4, attempts=4, taken=2, engine_questions=12, \
     \normal_forms=4, condition_proofs=12, condition_failures=6, refl_trans_failures=0, \
     \relation_steps=1",
    "node      n_ACB: eqs hD (node3 (atm 951) (atm 951) (atm 951)) w   ==>   eqs hD (node3 (atm \
     \951) (atm 952) (atm 951)) w\n      candidates=4, attempts=4, taken=2, engine_questions=12, \
     \normal_forms=4, condition_proofs=11, condition_failures=5, refl_trans_failures=0, \
     \relation_steps=1",
    "node      n_CBA: eqs hD (node3 (atm 951) (atm 951) (atm 951)) w   ==>   eqs hD (node3 (atm \
     \952) (atm 951) (atm 951)) w\n      candidates=4, attempts=4, taken=2, engine_questions=12, \
     \normal_forms=4, condition_proofs=11, condition_failures=5, refl_trans_failures=0, \
     \relation_steps=1",
    "reach     hJ at hN: eqs hN (atm 961) w   ==>   eqs hN (atm 962) w\n      candidates=1, \
     \attempts=1, taken=1, engine_questions=1, normal_forms=2, condition_proofs=1, \
     \condition_failures=0, refl_trans_failures=0, relation_steps=1",
    "reach     hL at hN: eqs hN (atm 971) w   ==>   eqs hN (atm 972) w\n      candidates=1, \
     \attempts=1, taken=1, engine_questions=1, normal_forms=2, condition_proofs=1, \
     \condition_failures=0, refl_trans_failures=0, relation_steps=1",
    "reach     hN at hL: eqs hL (atm 981) w   ==>   eqs hL (atm 981) w   (UNCHANGED)\n      \
     \candidates=1, attempts=1, taken=1, engine_questions=1, normal_forms=2, condition_proofs=1, \
     \condition_failures=1, refl_trans_failures=0, relation_steps=0",
    "reach     hJ at hL: eqs hL (atm 961) w   ==>   eqs hL (atm 961) w   (UNCHANGED)\n      \
     \candidates=1, attempts=1, taken=1, engine_questions=1, normal_forms=2, condition_proofs=1, \
     \condition_failures=1, refl_trans_failures=0, relation_steps=0",
    "reach     hL at hJ: eqs hJ (atm 971) w   ==>   eqs hJ (atm 971) w   (UNCHANGED)\n      \
     \candidates=1, attempts=1, taken=1, engine_questions=1, normal_forms=2, condition_proofs=1, \
     \condition_failures=1, refl_trans_failures=0, relation_steps=0",
    "reach     hN at hJ: eqs hJ (atm 981) w   ==>   eqs hJ (atm 981) w   (UNCHANGED)\n      \
     \candidates=1, attempts=1, taken=1, engine_questions=1, normal_forms=2, condition_proofs=1, \
     \condition_failures=1, refl_trans_failures=0, relation_steps=0",
    "node      n_JL (node2_L declared last): eqs hN (node2 (atm 951) (atm 951)) w   ==>   eqs hN \
     \(node2 (atm 951) (atm 952)) w\n      candidates=3, attempts=2, taken=2, engine_questions=6, \
     \normal_forms=3, condition_proofs=4, condition_failures=3, refl_trans_failures=0, \
     \relation_steps=1",
    "node      n_LJ (node2_J declared last): eqs hN (node2 (atm 951) (atm 951)) w   ==>   eqs hN \
     \(node2 (atm 952) (atm 951)) w\n      candidates=3, attempts=2, taken=2, engine_questions=6, \
     \normal_forms=3, condition_proofs=4, condition_failures=3, refl_trans_failures=0, \
     \relation_steps=1",
    "reach     hJ at hN: eqs hN (atm 961) w   ==>   eqs hN (atm 962) w\n      candidates=1, \
     \attempts=1, taken=1, engine_questions=1, normal_forms=2, condition_proofs=1, \
     \condition_failures=0, refl_trans_failures=0, relation_steps=1",
    "reach     hL at hN: eqs hN (atm 971) w   ==>   eqs hN (atm 972) w\n      candidates=1, \
     \attempts=1, taken=1, engine_questions=1, normal_forms=2, condition_proofs=1, \
     \condition_failures=0, refl_trans_failures=0, relation_steps=1",
    "reach     hN at hL: eqs hL (atm 981) w   ==>   eqs hL (atm 982) w\n      candidates=1, \
     \attempts=1, taken=1, engine_questions=1, normal_forms=2, condition_proofs=1, \
     \condition_failures=0, refl_trans_failures=0, relation_steps=1",
    "reach     hJ at hL: eqs hL (atm 961) w   ==>   eqs hL (atm 961) w   (UNCHANGED)\n      \
     \candidates=1, attempts=1, taken=1, engine_questions=1, normal_forms=2, condition_proofs=1, \
     \condition_failures=1, refl_trans_failures=0, relation_steps=0",
    "reach     hL at hJ: eqs hJ (atm 971) w   ==>   eqs hJ (atm 971) w   (UNCHANGED)\n      \
     \candidates=1, attempts=1, taken=1, engine_questions=1, normal_forms=2, condition_proofs=1, \
     \condition_failures=1, refl_trans_failures=0, relation_steps=0",
    "reach     hN at hJ: eqs hJ (atm 981) w   ==>   eqs hJ (atm 981) w   (UNCHANGED)\n      \
     \candidates=1, attempts=1, taken=1, engine_questions=1, normal_forms=2, condition_proofs=1, \
     \condition_failures=1, refl_trans_failures=0, relation_steps=0",
    "node      n_JL (node2_L declared last): eqs hN (node2 (atm 951) (atm 951)) w   ==>   eqs hN \
     \(node2 (atm 951) (atm 952)) w\n      candidates=3, attempts=2, taken=2, engine_questions=6, \
     \normal_forms=3, condition_proofs=2, condition_failures=0, refl_trans_failures=0, \
     \relation_steps=1",
    "node      n_LJ (node2_J declared last): eqs hN (node2 (atm 951) (atm 951)) w   ==>   eqs hN \
     \(node2 (atm 951) (atm 952)) w\n      candidates=3, attempts=3, taken=2, engine_questions=6, \
     \normal_forms=3, condition_proofs=6, condition_failures=3, refl_trans_failures=0, \
     \relation_steps=1"];
in
  (*the engine, which does not look at conditions, among hA, hB, hC*)
  val _ =
    [(0, 1), (1, 0), (1, 2), (2, 1), (0, 2), (2, 0)] |> List.app (fn (i, j) =>
      engine log ctxt0 [] (#2 (nth rels i)) (#2 (nth rels j)));
  (*the chain: the rewrite rule of T at the position of S*)
  val _ =
    [(0, 1), (1, 2), (0, 2), (1, 0), (2, 1), (2, 0)] |> List.app (fn (i, j) =>
      let val (a, _, n) = nth rels i and (b, S, _) = nth rels j in
        probe log ("reach     " ^ a ^ " at " ^ b) ctxt0 ["chain", "leaves"] (at S n)
      end);
  (*the reach of a candidate is not completed through another candidate's relation*)
  val _ =
    probe log "node      n_A at hB" ctxt0 ["chain", "n_A"]
      \<^term>\<open>eqs hB (node3 (atm 951) (atm 951) (atm 951)) w\<close>;
  val _ =
    probe log "node      n_A at hC" ctxt0 ["chain", "n_A"]
      \<^term>\<open>eqs hC (node3 (atm 951) (atm 951) (atm 951)) w\<close>;
  val _ =
    ["n_AB", "n_BA"] |> List.app (fn b =>
      probe log ("node      " ^ b ^ " at hC") ctxt0 ["chain", b]
        \<^term>\<open>eqs hC (node3 (atm 951) (atm 951) (atm 951)) w\<close>);
  (*the strict cycle: the reach, every ordered pair; the node at the position of hD*)
  val _ =
    pairs (fn (a, _, n) => fn (b, S, _) =>
      probe log ("reach     " ^ a ^ " at " ^ b) ctxt0 ["cyc", "leaves"] (at S n));
  val _ =
    ["n_AB", "n_BA", "n_BC", "n_CB", "n_CA", "n_AC", "n_ABC", "n_ACB", "n_CBA"]
    |> List.app (fn b => probe log ("node      " ^ b) ctxt0 ["cyc", b] node);
  (*a composition through the position's relation hN: hN does not entail hL, then it does*)
  val _ = through ["thr"];
  val _ = through ["thr", "thr_nl"];
  val _ = check_lines log expected;
end
\<close>

end
