(* The shape of the paths that the engine's search finds, unconditional rules only: eqs G entails
   eqs (mo G) (a step that grows); eqs (mo gA) entails eqs gB, eqs (mo gB) entails eqs gC,
   eqs (mo gC) entails eqs gA; each of the three entails eqs gD.  The engine finds that gA
   entails gB, gB entails gC, gC entails gA, and no path for the reverse three: the answers are a
   strict cycle.  The choice at a node of rules concluding these relations still chooses: the
   comparison of strength completes the answers transitively.  Any failing check fails the
   build. *)

theory Extended_Cong_Test_Strength_Path_Shape
  imports Extended_Cong_Test_Strength_Base
begin

definition mo :: "mstr \<Rightarrow> mstr" where "mo G = G"
definition gA :: mstr where "gA = MStr 21"
definition gB :: mstr where "gB = MStr 22"
definition gC :: mstr where "gC = MStr 23"
definition gD :: mstr where "gD = MStr 24"

lemma e_up: "eqs G x y \<Longrightarrow> eqs (mo G) x y"
  and e_ab: "eqs (mo gA) x y \<Longrightarrow> eqs gB x y"
  and e_bc: "eqs (mo gB) x y \<Longrightarrow> eqs gC x y"
  and e_ca: "eqs (mo gC) x y \<Longrightarrow> eqs gA x y"
  and e_ad: "eqs gA x y \<Longrightarrow> eqs gD x y"
  and e_bd: "eqs gB x y \<Longrightarrow> eqs gD x y"
  and e_cd: "eqs gC x y \<Longrightarrow> eqs gD x y"
  by (simp_all add: eqs_def)

declare e_up [cong entailment] e_ab [cong entailment] e_bc [cong entailment]
  e_ca [cong entailment] e_ad [cong entailment] e_bd [cong entailment] e_cd [cong entailment]

text \<open>A rewrite rule of each relation: it is used at a position exactly when its relation
  reaches the position's relation there.\<close>

lemma tA: "eqs gA (atm 911) (atm 912)" and tB: "eqs gB (atm 921) (atm 922)"
  and tC: "eqs gC (atm 931) (atm 932)" and tD: "eqs gD (atm 941) (atm 942)"
  by (simp_all add: eqs_def atm_def)

bundle leaves = tA [simp] tB [simp] tC [simp] tD [simp]

text \<open>A relation that is not the term \<open>eqs gA\<close> but has its normal form: \<open>idm G = G\<close> is a
  simp rule.\<close>

definition idm :: "mstr \<Rightarrow> mstr" where "idm G = G"

lemma idm_G [simp]: "idm G = G"
  by (simp add: idm_def)

lemma tI: "eqs (idm gA) (atm 991) (atm 992)"
  by (simp add: eqs_def atm_def)

bundle leaf_idm = tI [simp]

text \<open>The node: three rules of one head with the same left side, concluding gA, gB, gC; each
  rewrites another argument, so the result shows the rule chosen.  The position is gD.\<close>

definition node3 :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int" where "node3 x y z = 0"

lemma node3_A: "eqs gA x x' \<Longrightarrow> eqs gA (node3 x y z) (node3 x' y z)"
  and node3_B: "eqs gB y y' \<Longrightarrow> eqs gB (node3 x y z) (node3 x y' z)"
  and node3_C: "eqs gC z z' \<Longrightarrow> eqs gC (node3 x y z) (node3 x y z')"
  and lf: "eqs G (atm 951) (atm 952)"
  by (simp_all add: node3_def eqs_def atm_def)

bundle n_AB = node3_A [cong "eqs gA"] node3_B [cong "eqs gB"] lf [simp]
bundle n_BA = node3_B [cong "eqs gB"] node3_A [cong "eqs gA"] lf [simp]
bundle n_BC = node3_B [cong "eqs gB"] node3_C [cong "eqs gC"] lf [simp]
bundle n_CB = node3_C [cong "eqs gC"] node3_B [cong "eqs gB"] lf [simp]
bundle n_CA = node3_C [cong "eqs gC"] node3_A [cong "eqs gA"] lf [simp]
bundle n_AC = node3_A [cong "eqs gA"] node3_C [cong "eqs gC"] lf [simp]
bundle n_ABC = node3_A [cong "eqs gA"] node3_B [cong "eqs gB"] node3_C [cong "eqs gC"] lf [simp]
bundle n_ACB = node3_A [cong "eqs gA"] node3_C [cong "eqs gC"] node3_B [cong "eqs gB"] lf [simp]
bundle n_CBA = node3_C [cong "eqs gC"] node3_B [cong "eqs gB"] node3_A [cong "eqs gA"] lf [simp]
bundle n_A = node3_A [cong "eqs gA"] lf [simp]
bundle n_B = node3_B [cong "eqs gB"] lf [simp]
bundle n_C = node3_C [cong "eqs gC"] lf [simp]

ML \<open>
local
  open Strength_Test;
  val log = new ();
  val ctxt0 = \<^context>;
  val rels =
    [("gA", \<^term>\<open>eqs gA\<close>, 911), ("gB", \<^term>\<open>eqs gB\<close>, 921), ("gC", \<^term>\<open>eqs gC\<close>, 931),
     ("gD", \<^term>\<open>eqs gD\<close>, 941)];
  fun at S n = S $ (\<^Const>\<open>atm\<close> $ HOLogic.mk_number \<^Type>\<open>nat\<close> n) $ Free ("w", \<^Type>\<open>int\<close>);
  val node = \<^term>\<open>eqs gD (node3 (atm 951) (atm 951) (atm 951)) w\<close>;
  (*the lines recorded*)
  val expected =
   ["engine    eqs gA  entails  eqs gB: Entails; conditions of the first path []; its theorem: eqs \
     \gA x y \<Longrightarrow> eqs gB x y; paths of the same cost: 0",
    "engine    eqs gA  entails  eqs gC: No_Rule",
    "engine    eqs gA  entails  eqs gD: Entails; conditions of the first path []; its theorem: eqs \
     \gA x y \<Longrightarrow> eqs gD x y; paths of the same cost: 0",
    "engine    eqs gB  entails  eqs gA: No_Rule",
    "engine    eqs gB  entails  eqs gC: Entails; conditions of the first path []; its theorem: eqs \
     \gB x y \<Longrightarrow> eqs gC x y; paths of the same cost: 0",
    "engine    eqs gB  entails  eqs gD: Entails; conditions of the first path []; its theorem: eqs \
     \gB x y \<Longrightarrow> eqs gD x y; paths of the same cost: 0",
    "engine    eqs gC  entails  eqs gA: Entails; conditions of the first path []; its theorem: eqs \
     \gC x y \<Longrightarrow> eqs gA x y; paths of the same cost: 0",
    "engine    eqs gC  entails  eqs gB: No_Rule",
    "engine    eqs gC  entails  eqs gD: Entails; conditions of the first path []; its theorem: eqs \
     \gC x y \<Longrightarrow> eqs gD x y; paths of the same cost: 0",
    "engine    eqs gD  entails  eqs gA: No_Rule",
    "engine    eqs gD  entails  eqs gB: No_Rule",
    "engine    eqs gD  entails  eqs gC: No_Rule",
    "reach     gA at gB: eqs gB (atm 911) w   ==>   eqs gB (atm 912) w\n      candidates=1, \
     \attempts=1, taken=1, engine_questions=1, normal_forms=2, condition_proofs=0, \
     \condition_failures=0, refl_trans_failures=0, relation_steps=1",
    "reach     gA at gC: eqs gC (atm 911) w   ==>   eqs gC (atm 911) w   (UNCHANGED)\n      \
     \candidates=1, attempts=1, taken=1, engine_questions=1, normal_forms=2, condition_proofs=0, \
     \condition_failures=0, refl_trans_failures=0, relation_steps=0",
    "reach     gA at gD: eqs gD (atm 911) w   ==>   eqs gD (atm 912) w\n      candidates=1, \
     \attempts=1, taken=1, engine_questions=1, normal_forms=2, condition_proofs=0, \
     \condition_failures=0, refl_trans_failures=0, relation_steps=1",
    "reach     gB at gA: eqs gA (atm 921) w   ==>   eqs gA (atm 921) w   (UNCHANGED)\n      \
     \candidates=1, attempts=1, taken=1, engine_questions=1, normal_forms=2, condition_proofs=0, \
     \condition_failures=0, refl_trans_failures=0, relation_steps=0",
    "reach     gB at gC: eqs gC (atm 921) w   ==>   eqs gC (atm 922) w\n      candidates=1, \
     \attempts=1, taken=1, engine_questions=1, normal_forms=2, condition_proofs=0, \
     \condition_failures=0, refl_trans_failures=0, relation_steps=1",
    "reach     gB at gD: eqs gD (atm 921) w   ==>   eqs gD (atm 922) w\n      candidates=1, \
     \attempts=1, taken=1, engine_questions=1, normal_forms=2, condition_proofs=0, \
     \condition_failures=0, refl_trans_failures=0, relation_steps=1",
    "reach     gC at gA: eqs gA (atm 931) w   ==>   eqs gA (atm 932) w\n      candidates=1, \
     \attempts=1, taken=1, engine_questions=1, normal_forms=2, condition_proofs=0, \
     \condition_failures=0, refl_trans_failures=0, relation_steps=1",
    "reach     gC at gB: eqs gB (atm 931) w   ==>   eqs gB (atm 931) w   (UNCHANGED)\n      \
     \candidates=1, attempts=1, taken=1, engine_questions=1, normal_forms=2, condition_proofs=0, \
     \condition_failures=0, refl_trans_failures=0, relation_steps=0",
    "reach     gC at gD: eqs gD (atm 931) w   ==>   eqs gD (atm 932) w\n      candidates=1, \
     \attempts=1, taken=1, engine_questions=1, normal_forms=2, condition_proofs=0, \
     \condition_failures=0, refl_trans_failures=0, relation_steps=1",
    "reach     gD at gA: eqs gA (atm 941) w   ==>   eqs gA (atm 941) w   (UNCHANGED)\n      \
     \candidates=1, attempts=1, taken=1, engine_questions=1, normal_forms=2, condition_proofs=0, \
     \condition_failures=0, refl_trans_failures=0, relation_steps=0",
    "reach     gD at gB: eqs gB (atm 941) w   ==>   eqs gB (atm 941) w   (UNCHANGED)\n      \
     \candidates=1, attempts=1, taken=1, engine_questions=1, normal_forms=2, condition_proofs=0, \
     \condition_failures=0, refl_trans_failures=0, relation_steps=0",
    "reach     gD at gC: eqs gC (atm 941) w   ==>   eqs gC (atm 941) w   (UNCHANGED)\n      \
     \candidates=1, attempts=1, taken=1, engine_questions=1, normal_forms=2, condition_proofs=0, \
     \condition_failures=0, refl_trans_failures=0, relation_steps=0",
    "reach     idm gA at gA: eqs gA (atm 991) w   ==>   eqs gA (atm 992) w\n      candidates=1, \
     \attempts=1, taken=1, engine_questions=0, normal_forms=2, condition_proofs=0, \
     \condition_failures=0, refl_trans_failures=0, relation_steps=1",
    "reach     idm gA at gB: eqs gB (atm 991) w   ==>   eqs gB (atm 992) w\n      candidates=1, \
     \attempts=1, taken=1, engine_questions=1, normal_forms=2, condition_proofs=0, \
     \condition_failures=0, refl_trans_failures=0, relation_steps=1",
    "reach     idm gA at gC: eqs gC (atm 991) w   ==>   eqs gC (atm 991) w   (UNCHANGED)\n      \
     \candidates=1, attempts=1, taken=1, engine_questions=1, normal_forms=2, condition_proofs=0, \
     \condition_failures=0, refl_trans_failures=0, relation_steps=0",
    "reach     idm gA at gD: eqs gD (atm 991) w   ==>   eqs gD (atm 992) w\n      candidates=1, \
     \attempts=1, taken=1, engine_questions=1, normal_forms=2, condition_proofs=0, \
     \condition_failures=0, refl_trans_failures=0, relation_steps=1",
    "node      n_A: eqs gD (node3 (atm 951) (atm 951) (atm 951)) w   ==>   eqs gD (node3 (atm 952) \
     \(atm 951) (atm 951)) w\n      candidates=2, attempts=2, taken=2, engine_questions=1, \
     \normal_forms=2, condition_proofs=0, condition_failures=0, refl_trans_failures=0, \
     \relation_steps=1",
    "node      n_B: eqs gD (node3 (atm 951) (atm 951) (atm 951)) w   ==>   eqs gD (node3 (atm 951) \
     \(atm 952) (atm 951)) w\n      candidates=2, attempts=2, taken=2, engine_questions=1, \
     \normal_forms=2, condition_proofs=0, condition_failures=0, refl_trans_failures=0, \
     \relation_steps=1",
    "node      n_C: eqs gD (node3 (atm 951) (atm 951) (atm 951)) w   ==>   eqs gD (node3 (atm 951) \
     \(atm 951) (atm 952)) w\n      candidates=2, attempts=2, taken=2, engine_questions=1, \
     \normal_forms=2, condition_proofs=0, condition_failures=0, refl_trans_failures=0, \
     \relation_steps=1",
    "node      n_AB: eqs gD (node3 (atm 951) (atm 951) (atm 951)) w   ==>   eqs gD (node3 (atm \
     \951) (atm 952) (atm 951)) w\n      candidates=3, attempts=2, taken=2, engine_questions=6, \
     \normal_forms=3, condition_proofs=0, condition_failures=0, refl_trans_failures=0, \
     \relation_steps=1",
    "node      n_BA: eqs gD (node3 (atm 951) (atm 951) (atm 951)) w   ==>   eqs gD (node3 (atm \
     \951) (atm 952) (atm 951)) w\n      candidates=3, attempts=2, taken=2, engine_questions=6, \
     \normal_forms=3, condition_proofs=0, condition_failures=0, refl_trans_failures=0, \
     \relation_steps=1",
    "node      n_BC: eqs gD (node3 (atm 951) (atm 951) (atm 951)) w   ==>   eqs gD (node3 (atm \
     \951) (atm 951) (atm 952)) w\n      candidates=3, attempts=2, taken=2, engine_questions=6, \
     \normal_forms=3, condition_proofs=0, condition_failures=0, refl_trans_failures=0, \
     \relation_steps=1",
    "node      n_CB: eqs gD (node3 (atm 951) (atm 951) (atm 951)) w   ==>   eqs gD (node3 (atm \
     \951) (atm 951) (atm 952)) w\n      candidates=3, attempts=2, taken=2, engine_questions=6, \
     \normal_forms=3, condition_proofs=0, condition_failures=0, refl_trans_failures=0, \
     \relation_steps=1",
    "node      n_CA: eqs gD (node3 (atm 951) (atm 951) (atm 951)) w   ==>   eqs gD (node3 (atm \
     \952) (atm 951) (atm 951)) w\n      candidates=3, attempts=2, taken=2, engine_questions=6, \
     \normal_forms=3, condition_proofs=0, condition_failures=0, refl_trans_failures=0, \
     \relation_steps=1",
    "node      n_AC: eqs gD (node3 (atm 951) (atm 951) (atm 951)) w   ==>   eqs gD (node3 (atm \
     \952) (atm 951) (atm 951)) w\n      candidates=3, attempts=2, taken=2, engine_questions=6, \
     \normal_forms=3, condition_proofs=0, condition_failures=0, refl_trans_failures=0, \
     \relation_steps=1",
    "node      n_ABC: eqs gD (node3 (atm 951) (atm 951) (atm 951)) w   ==>   eqs gD (node3 (atm \
     \951) (atm 951) (atm 952)) w\n      candidates=4, attempts=2, taken=2, engine_questions=12, \
     \normal_forms=4, condition_proofs=0, condition_failures=0, refl_trans_failures=0, \
     \relation_steps=1",
    "node      n_ACB: eqs gD (node3 (atm 951) (atm 951) (atm 951)) w   ==>   eqs gD (node3 (atm \
     \951) (atm 952) (atm 951)) w\n      candidates=4, attempts=2, taken=2, engine_questions=12, \
     \normal_forms=4, condition_proofs=0, condition_failures=0, refl_trans_failures=0, \
     \relation_steps=1",
    "node      n_CBA: eqs gD (node3 (atm 951) (atm 951) (atm 951)) w   ==>   eqs gD (node3 (atm \
     \952) (atm 951) (atm 951)) w\n      candidates=4, attempts=2, taken=2, engine_questions=12, \
     \normal_forms=4, condition_proofs=0, condition_failures=0, refl_trans_failures=0, \
     \relation_steps=1"];
in
  (*the engine, every ordered pair*)
  val _ =
    rels |> List.app (fn (_, T, _) => rels |> List.app (fn (_, S, _) =>
      if T aconv S then () else engine log ctxt0 [] T S));
  (*the simplifier's reach: the rewrite rule of T at the position of S, changed exactly where
    T reaches S here*)
  val _ =
    rels |> List.app (fn (a, T, n) => rels |> List.app (fn (b, S, _) =>
      if T aconv S then ()
      else probe log ("reach     " ^ a ^ " at " ^ b) ctxt0 ["leaves"] (at S n)));
  (*a relation with the normal form of gA, eqs (idm gA): used at gA, gB, gD; not at gC*)
  val _ =
    rels |> List.app (fn (b, S, _) =>
      probe log ("reach     idm gA at " ^ b) ctxt0 ["leaf_idm"] (at S 991));
  (*the node at the position of gD: x changed: node3_A; y: node3_B; z: node3_C; one rule alone,
    two rules in both orders, three rules (the bundle's name is the order of declaration)*)
  val _ = ["n_A", "n_B", "n_C"] |> List.app (fn b => probe log ("node      " ^ b) ctxt0 [b] node);
  val _ =
    ["n_AB", "n_BA", "n_BC", "n_CB", "n_CA", "n_AC"]
    |> List.app (fn b => probe log ("node      " ^ b) ctxt0 [b] node);
  val _ =
    ["n_ABC", "n_ACB", "n_CBA"] |> List.app (fn b => probe log ("node      " ^ b) ctxt0 [b] node);
  val _ = check_lines log expected;
end
\<close>

end
