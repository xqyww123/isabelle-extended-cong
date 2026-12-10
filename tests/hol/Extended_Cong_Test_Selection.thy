(* The choice of one extended congruence rule at a node: the most specific rule, then the last
   declared; the fallback to an earlier rule whose condition holds; strength between the
   conclusion relations; a rule concluding \<equiv> beside an ordinary rule; a cycle of choices; many
   variants.  Every head is the constant 0, so that every rule about it holds; each rule rewrites
   other arguments, so that the result shows the rule applied.  Each check rewrites R G t z,
   where the relation's own rule puts t at the position R G.  Any failing check fails the
   build. *)

theory Extended_Cong_Test_Selection
  imports Extended_Cong_Test_Relations
begin

section \<open>The most specific rule, then the last declared\<close>

definition pm :: "mstr \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int" where "pm G x y = 0"

lemma pm_gen1: "G = G' \<Longrightarrow> eqs G x x' \<Longrightarrow> eqs G (pm G x y) (pm G' x' y)"
  and pm_kK: "eqs kK x x' \<Longrightarrow> eqs kK y y' \<Longrightarrow> eqs kK (pm kK x y) (pm kK x' y')"
  and pm_gen2: "G = G' \<Longrightarrow> eqs G y y' \<Longrightarrow> eqs G (pm G x y) (pm G' x y')"
  and pm_a: "eqs G (atm 701) (atm 702)" and pm_b: "eqs G (atm 703) (atm 704)"
  by (simp_all add: pm_def atm_def eqs_def)

bundle pm_gen1_kK_gen2 = pm_gen1 [cong "eqs G"] pm_kK [cong "eqs kK"] pm_gen2 [cong "eqs G"]
  pm_a [simp] pm_b [simp]
bundle pm_gen2_kK_gen1 = pm_gen2 [cong "eqs G"] pm_kK [cong "eqs kK"] pm_gen1 [cong "eqs G"]
  pm_a [simp] pm_b [simp]


section \<open>Left sides that are not instances of one another\<close>

definition pi2 :: "int \<Rightarrow> int \<Rightarrow> int" where "pi2 x y = 0"

lemma pi2_A: "eqs kK x x' \<Longrightarrow> eqs kK (pi2 x (atm 710)) (pi2 x' (atm 710))"
  and pi2_B: "eqs kK y y' \<Longrightarrow> eqs kK (pi2 (atm 710) y) (pi2 (atm 710) y')"
  and pi2_a: "eqs kK (atm 710) (atm 711)" and pi2_b: "eqs kK (atm 712) (atm 713)"
  by (simp_all add: pi2_def atm_def eqs_def)

bundle pi2_AB = pi2_A [cong "eqs kK"] pi2_B [cong "eqs kK"] pi2_a [simp] pi2_b [simp]
bundle pi2_BA = pi2_B [cong "eqs kK"] pi2_A [cong "eqs kK"] pi2_a [simp] pi2_b [simp]


section \<open>The order of declaration among variants\<close>

definition pv :: "int \<Rightarrow> int \<Rightarrow> int" where "pv x y = 0"

lemma pv_r1: "eqs kK x x' \<Longrightarrow> eqs kK (pv x y) (pv x' y)"
  and pv_r2: "eqs kK y y' \<Longrightarrow> eqs kK (pv x y) (pv x y')"
  and pv_a: "eqs kK (atm 720) (atm 721)" and pv_b: "eqs kK (atm 722) (atm 723)"
  by (simp_all add: pv_def atm_def eqs_def)

bundle pv_12 = pv_r1 [cong "eqs kK"] pv_r2 [cong "eqs kK"] pv_a [simp] pv_b [simp]
bundle pv_r1_again = pv_r1 [cong "eqs kK"]
bundle pv_del_r1 = pv_r1 [cong del "eqs kK"]
bundle pv_del_r2 = pv_r2 [cong del "eqs kK"]
bundle pv_rews = pv_a [simp] pv_b [simp]


section \<open>The fallback: the later rule's condition fails\<close>

definition pg :: "mstr \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int" where "pg G x y = 0"
definition mon :: "mstr \<Rightarrow> bool" where "mon G \<longleftrightarrow> True"
definition grp :: "mstr \<Rightarrow> bool" where "grp G \<longleftrightarrow> G = hH"

lemma mon_kK [simp]: "mon kK"
  by (simp add: mon_def)

lemma pg_early: "mon G \<Longrightarrow> eqs G x x' \<Longrightarrow> eqs G (pg G x y) (pg G x' y)"
  and pg_late: "grp G \<Longrightarrow> eqs G y y' \<Longrightarrow> eqs G (pg G x y) (pg G x y')"
  and pg_a: "eqs G (atm 724) (atm 725)" and pg_b: "eqs G (atm 726) (atm 727)"
  by (simp_all add: pg_def atm_def eqs_def)

bundle pg_rules = pg_early [cong "eqs G"] pg_late [cong "eqs G"] pg_a [simp] pg_b [simp]


section \<open>Strength\<close>

definition ps :: "int \<Rightarrow> int \<Rightarrow> int" where "ps x y = 0"

lemma ps_s: "cp y \<Longrightarrow> ru1 kK y y' \<Longrightarrow> ru1 kK (ps (atm 730) y) (ps (atm 730) y')"
  and ps_g: "ru kK x x' \<Longrightarrow> ru kK (ps x y) (ps x' y)"
  and ps_gf: "cf x \<Longrightarrow> ru kK x x' \<Longrightarrow> ru kK (ps x y) (ps x' y)"
  and ps_a: "ru kK (atm 730) (atm 733)" and ps_b: "ru1 kK (atm 731) (atm 732)"
  by (simp_all add: ps_def atm_def ru_def ru1_def)

bundle ps_s_g = ps_s [cong "ru1 kK"] ps_g [cong "ru kK"] ps_a [simp] ps_b [simp]
bundle ps_g_s = ps_g [cong "ru kK"] ps_s [cong "ru1 kK"] ps_a [simp] ps_b [simp]
bundle ps_s_gf = ps_s [cong "ru1 kK"] ps_gf [cong "ru kK"] ps_a [simp] ps_b [simp]

definition pe :: "int \<Rightarrow> int \<Rightarrow> int" where "pe x y = 0"

lemma pe_e: "eqs kK y y' \<Longrightarrow> pe x y = pe x y'"
  and pe_r: "eqs kK x x' \<Longrightarrow> eqs kK (pe x y) (pe x' y)"
  and pe_rf: "cf x \<Longrightarrow> eqs kK x x' \<Longrightarrow> eqs kK (pe x y) (pe x' y)"
  and pe_a: "eqs kK (atm 734) (atm 736)" and pe_b: "eqs kK (atm 735) (atm 737)"
  by (simp_all add: pe_def atm_def eqs_def)

bundle pe_e_r = pe_e [cong "eqs kK"] pe_r [cong "eqs kK"] pe_a [simp] pe_b [simp]
bundle pe_r_e = pe_r [cong "eqs kK"] pe_e [cong "eqs kK"] pe_a [simp] pe_b [simp]
bundle pe_e_rf = pe_e [cong "eqs kK"] pe_rf [cong "eqs kK"] pe_a [simp] pe_b [simp]


section \<open>Three rules crossing: specific with a condition that fails, and two incomparable\<close>

definition pthree :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int" where "pthree x y z = 0"

lemma pthree_s: "cf z \<Longrightarrow> eqs kK z z' \<Longrightarrow>
    eqs kK (pthree (atm 740) (atm 741) z) (pthree (atm 740) (atm 741) z')"
  and pthree_c: "eqs kK x x' \<Longrightarrow> eqs kK (pthree x y (atm 742)) (pthree x' y (atm 742))"
  and pthree_u: "eqs kK z z' \<Longrightarrow> eqs kK (pthree x (atm 741) z) (pthree x (atm 741) z')"
  and pthree_a: "eqs kK (atm 742) (atm 743)" and pthree_b: "eqs kK (atm 740) (atm 744)"
  by (simp_all add: pthree_def atm_def eqs_def)

bundle pthree_rules = pthree_s [cong "eqs kK"] pthree_c [cong "eqs kK"] pthree_u [cong "eqs kK"]
  pthree_a [simp] pthree_b [simp]


section \<open>An ordinary rule and an extended rule concluding \<open>\<equiv>\<close> on one head\<close>

definition pord :: "int \<Rightarrow> int \<Rightarrow> int" where "pord x y = 0"

lemma pord_ord: "x = x' \<Longrightarrow> pord x y = pord x' y"
  and pord_ext: "eqs kK y y' \<Longrightarrow> pord x y = pord x y'"
  and pord_ext_cf: "cf y \<Longrightarrow> eqs kK y y' \<Longrightarrow> pord x y = pord x y'"
  and pord_a: "atm 755 = atm 756" and pord_b: "eqs kK (atm 757) (atm 758)"
  by (simp_all add: pord_def atm_def eqs_def)

bundle pord_rules = pord_ord [cong] pord_ext [cong "eqs kK"] pord_a [simp] pord_b [simp]
bundle pord_rules_cf = pord_ord [cong] pord_ext_cf [cong "eqs kK"] pord_a [simp] pord_b [simp]
bundle pord_del_ext = pord_ext [cong del "eqs kK"]


section \<open>A cycle of choices\<close>

text \<open>Each rule changes the first argument to where the other rule is chosen; the node stops
  at the repeated term.  Without the rewrite of the second argument, the application comes back
  to its start term and changes nothing.\<close>

definition pc :: "int \<Rightarrow> int \<Rightarrow> int" where "pc x y = 0"

lemma pc_A: "ru1 kK (atm 784) x' \<Longrightarrow> ru kK y y' \<Longrightarrow> ru kK (pc (atm 784) y) (pc x' y')"
  and pc_B: "ru2 kK (atm 785) x' \<Longrightarrow> ru kK y y' \<Longrightarrow> ru kK (pc (atm 785) y) (pc x' y')"
  and pc_a: "ru1 kK (atm 784) (atm 785)" and pc_b: "ru2 kK (atm 785) (atm 784)"
  and pc_c: "ru kK (atm 786) (atm 787)"
  by (simp_all add: pc_def atm_def ru_def ru1_def ru2_def)

bundle pc_cycle = pc_A [cong "ru kK"] pc_B [cong "ru kK"] pc_a [simp] pc_b [simp] pc_c [simp]
bundle pc_cycle_back = pc_A [cong "ru kK"] pc_B [cong "ru kK"] pc_a [simp] pc_b [simp]


section \<open>Variants, all but one failing\<close>

definition pk :: "int \<Rightarrow> int" where "pk x = 0"

lemma pk_0: "eqs kK x x' \<Longrightarrow> eqs kK (pk x) (pk x')"
  and pk_1: "cf (atm 801) \<Longrightarrow> eqs kK x x' \<Longrightarrow> eqs kK (pk x) (pk x')"
  and pk_2: "cf (atm 802) \<Longrightarrow> eqs kK x x' \<Longrightarrow> eqs kK (pk x) (pk x')"
  and pk_3: "cf (atm 803) \<Longrightarrow> eqs kK x x' \<Longrightarrow> eqs kK (pk x) (pk x')"
  and pk_4: "cf (atm 804) \<Longrightarrow> eqs kK x x' \<Longrightarrow> eqs kK (pk x) (pk x')"
  and pk_5: "cf (atm 805) \<Longrightarrow> eqs kK x x' \<Longrightarrow> eqs kK (pk x) (pk x')"
  and pk_6: "cf (atm 806) \<Longrightarrow> eqs kK x x' \<Longrightarrow> eqs kK (pk x) (pk x')"
  and pk_7: "cf (atm 807) \<Longrightarrow> eqs kK x x' \<Longrightarrow> eqs kK (pk x) (pk x')"
  and pk_a: "eqs kK (atm 798) (atm 799)"
  by (simp_all add: pk_def atm_def eqs_def)

bundle pk_variants_1 = pk_0 [cong "eqs kK"] pk_a [simp]
bundle pk_variants_2 = pk_0 [cong "eqs kK"] pk_1 [cong "eqs kK"] pk_a [simp]
bundle pk_variants_4 = pk_0 [cong "eqs kK"] pk_1 [cong "eqs kK"] pk_2 [cong "eqs kK"]
  pk_3 [cong "eqs kK"] pk_a [simp]
bundle pk_variants_8 = pk_0 [cong "eqs kK"] pk_1 [cong "eqs kK"] pk_2 [cong "eqs kK"]
  pk_3 [cong "eqs kK"] pk_4 [cong "eqs kK"] pk_5 [cong "eqs kK"] pk_6 [cong "eqs kK"]
  pk_7 [cong "eqs kK"] pk_a [simp]
bundle pk_variants_8_newest = pk_1 [cong "eqs kK"] pk_2 [cong "eqs kK"] pk_3 [cong "eqs kK"]
  pk_4 [cong "eqs kK"] pk_5 [cong "eqs kK"] pk_6 [cong "eqs kK"] pk_7 [cong "eqs kK"]
  pk_0 [cong "eqs kK"] pk_a [simp]


section \<open>The checks\<close>

ML \<open>
local
  open Extended_Cong_Test;
  val ctxt0 = \<^context>;
  fun ctx bs = include_bundles bs ctxt0;
in

(*the most specific rule, then the last declared*)
val _ = probe "gen1, kK, gen2 at kK: the rule for kK" (ctx ["pm_gen1_kK_gen2"])
  \<^term>\<open>eqs kK (pm kK (atm 701) (atm 703)) z\<close>
  (SOME \<^term>\<open>eqs kK (pm kK (atm 702) (atm 704)) z\<close>) [eq_to "attempts" 2];
val _ = probe "gen1, kK, gen2 at hH: gen2" (ctx ["pm_gen1_kK_gen2"])
  \<^term>\<open>eqs hH (pm hH (atm 701) (atm 703)) z\<close>
  (SOME \<^term>\<open>eqs hH (pm hH (atm 701) (atm 704)) z\<close>) [];
val _ = probe "gen2, kK, gen1 at kK: the rule for kK" (ctx ["pm_gen2_kK_gen1"])
  \<^term>\<open>eqs kK (pm kK (atm 701) (atm 703)) z\<close>
  (SOME \<^term>\<open>eqs kK (pm kK (atm 702) (atm 704)) z\<close>) [eq_to "attempts" 2];
val _ = probe "gen2, kK, gen1 at hH: gen1" (ctx ["pm_gen2_kK_gen1"])
  \<^term>\<open>eqs hH (pm hH (atm 701) (atm 703)) z\<close>
  (SOME \<^term>\<open>eqs hH (pm hH (atm 702) (atm 703)) z\<close>) [];

(*incomparable left sides: the later wins; where one matches, that one*)
val _ = probe "A, B at pi2 0 0: B" (ctx ["pi2_AB"])
  \<^term>\<open>eqs kK (pi2 (atm 710) (atm 710)) z\<close>
  (SOME \<^term>\<open>eqs kK (pi2 (atm 710) (atm 711)) z\<close>) [];
val _ = probe "B, A at pi2 0 0: A" (ctx ["pi2_BA"])
  \<^term>\<open>eqs kK (pi2 (atm 710) (atm 710)) z\<close>
  (SOME \<^term>\<open>eqs kK (pi2 (atm 711) (atm 710)) z\<close>) [];
val _ = probe "A, B at pi2 0 1: B" (ctx ["pi2_AB"])
  \<^term>\<open>eqs kK (pi2 (atm 710) (atm 712)) z\<close>
  (SOME \<^term>\<open>eqs kK (pi2 (atm 710) (atm 713)) z\<close>) [];
val _ = probe "B, A at pi2 0 1: B" (ctx ["pi2_BA"])
  \<^term>\<open>eqs kK (pi2 (atm 710) (atm 712)) z\<close>
  (SOME \<^term>\<open>eqs kK (pi2 (atm 710) (atm 713)) z\<close>) [];

(*the order of declaration among variants*)
val t3 = \<^term>\<open>eqs kK (pv (atm 720) (atm 722)) z\<close>;
val r1 = SOME \<^term>\<open>eqs kK (pv (atm 721) (atm 722)) z\<close>;
val r2 = SOME \<^term>\<open>eqs kK (pv (atm 720) (atm 723)) z\<close>;
val c12 = ctx ["pv_12"];
val _ = probe "r1, r2: r2" c12 t3 r2 [];
val _ = probe "r1, r2, r1 again: r1" (include_bundles ["pv_r1_again"] c12) t3 r1 [];
val _ = probe "r1, r2, cong del r1: r2" (include_bundles ["pv_del_r1"] c12) t3 r2
  [eq_to "candidates" 2];
val _ = probe "r1, r2, cong del r2: r1" (include_bundles ["pv_del_r2"] c12) t3 r1
  [eq_to "candidates" 2];
val _ =
  probe "simp only: keeps the extended rules and their order: r2"
    (c12 |> Raw_Simplifier.clear_simpset |> include_bundles ["pv_rews"]) t3 r2 [];

(*the fallback*)
val t4 = \<^term>\<open>eqs kK (pg kK (atm 724) (atm 726)) z\<close>;
val _ = probe "only mon: the earlier rule" (ctx ["pg_rules"]) t4
  (SOME \<^term>\<open>eqs kK (pg kK (atm 725) (atm 726)) z\<close>)
  [eq_to "attempts" 3, eq_to "condition_proofs" 2, eq_to "condition_failures" 1];
val _ =
  probe "grp assumed: the later rule"
    (ctx ["pg_rules"] |> Extended_Cong_Test_HOL.assume_props [\<^term>\<open>grp kK\<close>])
    t4 (SOME \<^term>\<open>eqs kK (pg kK (atm 724) (atm 727)) z\<close>)
    [eq_to "attempts" 2, eq_to "condition_proofs" 1];

(*strength; the general rule concluding the coarser relation, and the fallbacks*)
val t5 = \<^term>\<open>ru kK (ps (atm 730) (atm 731)) z\<close>;
val t5' = \<^term>\<open>ru1 kK (ps (atm 730) (atm 731)) z\<close>;
val _ = probe "s, g at ru: g, the condition of s not proved" (ctx ["ps_s_g"]) t5
  (SOME \<^term>\<open>ru kK (ps (atm 733) (atm 731)) z\<close>) [eq_to "condition_proofs" 0];
val _ = probe "g, s at ru: g, the condition of s not proved" (ctx ["ps_g_s"]) t5
  (SOME \<^term>\<open>ru kK (ps (atm 733) (atm 731)) z\<close>) [eq_to "condition_proofs" 0];
val _ = probe "s, g at ru1: s, no question to the engine" (ctx ["ps_s_g"]) t5'
  (SOME \<^term>\<open>ru1 kK (ps (atm 730) (atm 732)) z\<close>) [eq_to "engine_questions" 0];
val _ = probe "g, s at ru1: s, no question to the engine" (ctx ["ps_g_s"]) t5'
  (SOME \<^term>\<open>ru1 kK (ps (atm 730) (atm 732)) z\<close>) [eq_to "engine_questions" 0];
val _ = probe "s, gf at ru: the condition of gf fails, s" (ctx ["ps_s_gf"]) t5
  (SOME \<^term>\<open>ru kK (ps (atm 730) (atm 732)) z\<close>) [];
val t5e = \<^term>\<open>eqs kK (pe (atm 734) (atm 735)) z\<close>;
val _ = probe "e (concluding \<equiv>), r at eqs: r" (ctx ["pe_e_r"]) t5e
  (SOME \<^term>\<open>eqs kK (pe (atm 736) (atm 735)) z\<close>) [];
val _ = probe "r, e (concluding \<equiv>) at eqs: r" (ctx ["pe_r_e"]) t5e
  (SOME \<^term>\<open>eqs kK (pe (atm 736) (atm 735)) z\<close>) [];
val _ = probe "e (concluding \<equiv>), rf at eqs: the condition of rf fails, e" (ctx ["pe_e_rf"]) t5e
  (SOME \<^term>\<open>eqs kK (pe (atm 734) (atm 737)) z\<close>) [];

(*three rules crossing: s (specific, its condition fails), c, u; u, after three examinations*)
val _ = probe "s, c, u: u" (ctx ["pthree_rules"])
  \<^term>\<open>eqs kK (pthree (atm 740) (atm 741) (atm 742)) z\<close>
  (SOME \<^term>\<open>eqs kK (pthree (atm 740) (atm 741) (atm 743)) z\<close>) [at_least "attempts" 3];

(*an ordinary rule and an extended rule concluding \<equiv> on one head, at \<equiv>*)
val t9 = \<^term>\<open>pord (atm 755) (atm 757)\<close>;
val _ = probe "the extended rule concluding \<equiv> before the ordinary rule" (ctx ["pord_rules"]) t9
  (SOME \<^term>\<open>pord (atm 755) (atm 758)\<close>) [];
val _ = probe "the extended rule's condition fails: the ordinary rule" (ctx ["pord_rules_cf"]) t9
  (SOME \<^term>\<open>pord (atm 756) (atm 757)\<close>) [];
val _ = probe "the extended rule deleted: the ordinary rule" (ctx ["pord_rules", "pord_del_ext"])
  t9 (SOME \<^term>\<open>pord (atm 756) (atm 757)\<close>) [];

(*a cycle of choices stops at the repeated term*)
val _ = probe "a cycle of choices" (ctx ["pc_cycle"])
  \<^term>\<open>ru kK (pc (atm 784) (atm 786)) z\<close>
  (SOME \<^term>\<open>ru kK (pc (atm 784) (atm 787)) z\<close>) [];
val _ = probe "an application that comes back to its start term: unchanged, two instances"
  (ctx ["pc_cycle_back"])
  \<^term>\<open>ru kK (pc (atm 784) (atm 786)) z\<close> (SOME \<^term>\<open>ru kK (pc (atm 784) (atm 786)) z\<close>)
  [eq_to "instances" 2];

(*k variants, all failing but the oldest: k examinations; the newest usable: one*)
val t15 = \<^term>\<open>eqs kK (pk (atm 798)) z\<close>;
val e15 = SOME \<^term>\<open>eqs kK (pk (atm 799)) z\<close>;
val _ =
  [1, 2, 4, 8] |> List.app (fn k =>
    probe (string_of_int k ^ " variants, the oldest usable")
      (ctx ["pk_variants_" ^ string_of_int k])
      t15 e15 [eq_to "attempts" (k + 1), eq_to "condition_failures" (k - 1)]);
val _ = probe "8 variants, the newest usable" (ctx ["pk_variants_8_newest"]) t15 e15
  [eq_to "attempts" 2, eq_to "condition_proofs" 0];

end
\<close>

end
