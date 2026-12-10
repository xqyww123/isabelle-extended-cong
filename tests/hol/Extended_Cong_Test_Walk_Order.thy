(* The walk order of a rule's premises and what a change of an argument does inside a node: a
   restart of the same rule, a new choice, the weakened mark (a mark that holds only under the
   current assumed propositions), a refused start; the result against simp at the term whose read
   arguments are simplified already; a second simp call on the result makes no step unless the
   weakened mark was given.  The walk order and restart_reads of every rule, and the warning when
   the walk order differs from the written order.  Any failing check fails the build. *)

theory Extended_Cong_Test_Walk_Order
  imports Extended_Cong_Test_Reselection
begin

section \<open>Heads and rules\<close>

definition ftri :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int" where "ftri u k j = 0"
definition chf :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int" where "chf x y w = 0"
definition cyc :: "int \<Rightarrow> int \<Rightarrow> int" where "cyc x y = 0"
definition fhw :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int" where "fhw x y w = 0"
definition pc2 :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int" where "pc2 x y w = 0"
definition uvv :: "int \<Rightarrow> int" where "uvv x = 0"
definition kw2 :: "int \<Rightarrow> int \<Rightarrow> int" where "kw2 z x = 0"
definition gg2 :: "mstr \<Rightarrow> int \<Rightarrow> int" where "gg2 G x = 0"
definition mf :: "mstr \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int" where "mf G x y = 0"
definition mk :: "mstr \<Rightarrow> mstr" where "mk G = G"
definition sub0 :: mstr where "sub0 = kK"

text \<open>M with its premises in other orders: (y, G, x), (x, G, y), (x, y, G), and (G, y, x), the
  walk order of the first; M whose second factor has the hypothesis \<^term>\<open>pa x\<close>, with
  relations of \<open>G\<close> and of \<^term>\<open>kK\<close>; the second factor's rewriting written first; the first
  factor walked under a hypothesis about its own old value; a rule that never matches.\<close>

lemma mults_Mrev: "eqs G y y' \<Longrightarrow> G = G' \<Longrightarrow> eqs G x x' \<Longrightarrow>
    eqs G (mults G x y) (mults G' x' y')"
  and mults_Mx: "eqs G x x' \<Longrightarrow> G = G' \<Longrightarrow> eqs G y y' \<Longrightarrow>
    eqs G (mults G x y) (mults G' x' y')"
  and mults_M': "eqs G x x' \<Longrightarrow> eqs G y y' \<Longrightarrow> G = G' \<Longrightarrow>
    eqs G (mults G x y) (mults G' x' y')"
  and mults_Mrev_walk: "G = G' \<Longrightarrow> eqs G y y' \<Longrightarrow> eqs G x x' \<Longrightarrow>
    eqs G (mults G x y) (mults G' x' y')"
  unfolding eqs_def mults_def by (rule mod_mult_cong; assumption)+

lemma mults_hyp_G: "G = G' \<Longrightarrow> eqs G x x' \<Longrightarrow> (pa x \<Longrightarrow> eqs G y y') \<Longrightarrow>
    eqs G (mults G x y) (mults G' x' y')"
  and mults_hyp_G_kK: "G = G' \<Longrightarrow> eqs kK x x' \<Longrightarrow> (pa x \<Longrightarrow> eqs kK y y') \<Longrightarrow>
    eqs G (mults G x y) (mults G' x' y')"
  and mults_hyp_y_first: "(pa x \<Longrightarrow> eqs kK y y') \<Longrightarrow> eqs kK x x' \<Longrightarrow>
    eqs kK (mults kK x y) (mults kK x' y')"
  and mults_hyp_own: "(pa x \<Longrightarrow> eqs kK x x') \<Longrightarrow> eqs kK y y' \<Longrightarrow>
    eqs kK (mults kK x y) (mults kK x' y')"
  unfolding eqs_def mults_def by (rule mod_mult_cong; simp add: pa_def)+

lemma mults_never: "eqs G y y' \<Longrightarrow> eqs G (mults G (ones G) y) (mults G (ones G) y')"
  unfolding eqs_def mults_def by (rule mod_mult_cong) simp_all

text \<open>M written (y, x, G), and a rule for the first factor \<^term>\<open>ones G\<close> whose hypothesis is a
  fixed proposition; \<open>one1\<close> rewrites to \<^term>\<open>ones kK\<close>.\<close>

lemma mults_M_yxG: "eqs G y y' \<Longrightarrow> eqs G x x' \<Longrightarrow> G = G' \<Longrightarrow>
    eqs G (mults G x y) (mults G' x' y')"
  unfolding eqs_def mults_def by (rule mod_mult_cong; assumption)
lemma mults_fixed_hyp: "(pa (atm 980) \<Longrightarrow> eqs G y y') \<Longrightarrow>
    eqs G (mults G (ones G) y) (mults G (ones G) y')"
  unfolding eqs_def mults_def by (rule mod_mult_cong) (simp_all add: pa_def)

text \<open>Three rules of \<open>ftri\<close>: r reads nothing (premises k, u, j), r' reads u and freezes k, R
  reads k and matches nowhere here.  The rule of \<open>chf\<close> written (x, y, w) and (y, x, w); two
  rewritings of \<open>cyc\<close> whose hypotheses name each other's argument; \<open>fhw\<close> with a hypothesis
  about x's own old value; three rules of \<open>pc2\<close>; rules of \<open>cjx\<close> with a condition that reads
  x and the hypothesis about y's old or new value; and other single rules.\<close>

lemma ftri_r: "eqs kK k k' \<Longrightarrow> eqs kK u u' \<Longrightarrow> eqs kK j j' \<Longrightarrow>
    eqs kK (ftri u k j) (ftri u' k' j')"
  and ftri_r': "eqs kK j j' \<Longrightarrow> eqs kK (ftri (atm 902) k j) (ftri (atm 902) k j')"
  and ftri_R: "eqs kK u u' \<Longrightarrow> eqs kK j j' \<Longrightarrow> eqs kK (ftri u (atm 905) j) (ftri u' (atm 905) j')"
  and chf_rule: "(pa y \<Longrightarrow> eqs kK x x') \<Longrightarrow> eqs kK y y' \<Longrightarrow> (hp x \<Longrightarrow> eqs kK w w') \<Longrightarrow>
    eqs kK (chf x y w) (chf x' y' w')"
  and chf_rule_yxw: "eqs kK y y' \<Longrightarrow> (pa y \<Longrightarrow> eqs kK x x') \<Longrightarrow> (hp x \<Longrightarrow> eqs kK w w') \<Longrightarrow>
    eqs kK (chf x y w) (chf x' y' w')"
  and cyc_r: "(pa y \<Longrightarrow> eqs kK x x') \<Longrightarrow> (hq x \<Longrightarrow> eqs kK y y') \<Longrightarrow>
    eqs kK (cyc x y) (cyc x' y')"
  and fhw_r: "(pa x \<Longrightarrow> eqs kK x x') \<Longrightarrow> eqs kK y y' \<Longrightarrow> (hq y \<Longrightarrow> eqs kK w w') \<Longrightarrow>
    eqs kK (fhw x y w) (fhw x' y' w')"
  and pc2_A: "ru1 kK (atm 931) x' \<Longrightarrow> ru kK y y' \<Longrightarrow> ru kK (pc2 (atm 931) y w) (pc2 x' y' w)"
  and pc2_B: "ru2 kK (atm 932) x' \<Longrightarrow> ru kK y y' \<Longrightarrow> ru kK (pc2 (atm 932) y w) (pc2 x' y' w)"
  and pc2_C: "ru kK w w' \<Longrightarrow> ru kK (pc2 x (atm 934) w) (pc2 x (atm 934) w')"
  and cjx_X: "okp x \<Longrightarrow> ru G y y' \<Longrightarrow> (hq y \<Longrightarrow> ru G x x') \<Longrightarrow> ru G (cjx x y) (cjx x' y')"
  and cjx_Xn: "okp x \<Longrightarrow> ru G y y' \<Longrightarrow> (hq y' \<Longrightarrow> ru G x x') \<Longrightarrow> ru G (cjx x y) (cjx x' y')"
  and cjx_P: "(hq y \<Longrightarrow> ru G x x') \<Longrightarrow> (hp x \<Longrightarrow> ru G y y') \<Longrightarrow> ru G (cjx x y) (cjx x' y')"
  and uvv_ru1: "(hp x \<Longrightarrow> ru1 kK x x') \<Longrightarrow> uvv x = uvv x'"
  and kw2_r: "eqs kK z z' \<Longrightarrow> (hq z' \<Longrightarrow> eqs kK x x') \<Longrightarrow> eqs kK (kw2 z x) (kw2 z' x')"
  and gg2_r: "okp x \<Longrightarrow> eqs G x x' \<Longrightarrow> G = G' \<Longrightarrow> eqs G (gg2 G x) (gg2 G' x')"
  and mf_r: "eqs G y y' \<Longrightarrow> G = G' \<Longrightarrow> eqs G (mf G x y) (mf G' x y')"
  and fr2_R': "fst p = G' \<Longrightarrow> eqs (fst p) y y' \<Longrightarrow> eqs (fst p) (fr2 (fst p) y) (fr2 G' y')"
  by (simp_all add: ftri_def chf_def cyc_def fhw_def pc2_def cjx_def uvv_def kw2_def gg2_def
    mf_def fr2_def eqs_def ru_def ru1_def ru2_def atm_def)

text \<open>Rewrites: the atoms of each check; sub0 is \<^term>\<open>mk kK\<close> at \<open>\<equiv>\<close>; two rules whose
  variable occurs only in the relation, so that the position's relation determines it.\<close>

lemma sub0_mk: "sub0 = mk kK"
  by (simp add: sub0_def mk_def)

lemma sub_mk: "eqs (mk k) (atm 971) (atm 972)"
  and sub_fst: "eqs (fst p) (atm 971) (atm 972)"
  and ftri_u: "eqs kK (atm 901) (atm 902)" and ftri_k: "eqs kK (atm 903) (atm 904)"
  and ftri_j: "eqs kK (atm 906) (atm 907)"
  and cyc_x: "eqs kK (atm 911) (atm 912)" and cyc_y: "hq (atm 912) \<Longrightarrow> eqs kK (atm 913) (atm 914)"
  and cyc_y2: "eqs kK (atm 915) (atm 916)"
  and fhw_y: "eqs kK (atm 921) (atm 922)" and fhw_w: "hq (atm 922) \<Longrightarrow> eqs kK (atm 923) (atm 924)"
  and pc2_x1: "ru1 kK (atm 931) (atm 932)" and pc2_x2: "ru2 kK (atm 932) (atm 931)"
  and pc2_y: "ru kK (atm 933) (atm 934)" and pc2_w: "ru kK (atm 935) (atm 936)"
  and chf_b: "eqs kK (atm 943) (atm 944)"
  and chf_a1: "pa (atm 943) \<Longrightarrow> eqs kK (atm 941) (atm 942)"
  and chf_a2: "pa (atm 944) \<Longrightarrow> eqs kK (atm 941) (atm 946)"
  and cjx_jb: "ru kK (atm 953) (atm 954)" and cjx_ja: "hq (atm 954) \<Longrightarrow> ru kK (atm 951) (atm 952)"
  and fixed_hyp_y: "pa (atm 980) \<Longrightarrow> eqs kK (atm 983) (atm 984)"
  by (simp_all add: eqs_def ru_def ru1_def ru2_def atm_def)

definition one1 :: int where "one1 = 1"

lemma one1_ones: "eqs kK one1 (ones kK)"
  by (simp add: eqs_def one1_def ones_def)

bundle Mrev_MKp = mults_Mrev [cong "eqs G"] mults_MKp [cong "eqs kK"] m_a [simp] m_b [simp]
bundle Mx_NK = mults_Mx [cong "eqs G"] mults_NK [cong "eqs kK"] mults_unit [simp] m_c [simp]
bundle M'_MKp = mults_M' [cong "eqs G"] mults_MKp [cong "eqs kK"] m_a [simp] m_b [simp]
bundle never_matches = mults_never [cong "eqs G"]
bundle ftri_r_r' = ftri_r [cong "eqs kK"] ftri_r' [cong "eqs kK"] ftri_u [simp] ftri_k [simp]
  ftri_j [simp]
bundle ftri_R_rule = ftri_R [cong "eqs kK"]
bundle hyp_y_first = mults_hyp_y_first [cong "eqs kK"] q4a5_a [simp] q4a5_b [simp]
bundle hyp_own = mults_hyp_own [cong "eqs kK"] q4a5_a [simp] q4a5_b [simp]
bundle cyc_rules = cyc_r [cong "eqs kK"] cyc_x [simp] cyc_y [simp] cyc_y2 [simp]
bundle fhw_rules = fhw_r [cong "eqs kK"] q4a5_a [simp] fhw_y [simp] fhw_w [simp]
bundle pc2_rules = pc2_A [cong "ru kK"] pc2_B [cong "ru kK"] pc2_C [cong "ru kK"]
  pc2_x1 [simp] pc2_x2 [simp] pc2_y [simp] pc2_w [simp]
bundle fr2_R'_ordinary = fr2_R' [cong "eqs (fst p)"] fr2_ord [cong] fr2_a [simp]
bundle fr2_R'_alone = fr2_R' [cong "eqs (fst p)"] fr2_a [simp]
bundle hyp_G = mults_hyp_G [cong "eqs G"] mults_unit [simp] m_a [simp]
bundle hyp_G_kK = mults_hyp_G_kK [cong "eqs G"] mults_unit [simp] m_a [simp]
bundle chf_rules = chf_rule [cong "eqs kK"] chf_b [simp] chf_a1 [simp] chf_a2 [simp]
bundle chf_rules_yxw = chf_rule_yxw [cong "eqs kK"] chf_b [simp] chf_a1 [simp] chf_a2 [simp]
bundle cjx_X_rules = cjx_X [cong "ru G"] okp_all [simp] cjx_jb [simp] cjx_ja [simp]
bundle cjx_Xn_rules = cjx_Xn [cong "ru G"] okp_all [simp] cjx_jb [simp] cjx_ja [simp]
bundle position_fixed = mults_M [cong "eqs G"] sub0_mk [simp] sub_mk [simp]
bundle position_mirror = mults_M [cong "eqs G"] sub_fst [simp]
bundle gg2_rules = gg2_r [cong "eqs G"] sub0_mk [simp] sub_mk [simp] okp_all [simp]
bundle M_yxG_fixed_hyp = mults_M_yxG [cong "eqs G"] mults_fixed_hyp [cong "eqs G"]
  one1_ones [simp] fixed_hyp_y [simp]


section \<open>Changes inside a node\<close>

ML \<open>
local
  open Extended_Cong_Test;
  val ctxt0 = \<^context>;
  fun ctx bs = include_bundles bs ctxt0;
  (*two contexts on one term: equal results; equal visits; selections differing by sel*)
  fun same_work name ctxt1 ctxt2 t sel =
    let
      val (r1, _, c1) = rewrite ctxt1 t;
      val (r2, _, c2) = rewrite ctxt2 t;
      val ok =
        (case (r1, r2) of (SOME u1, SOME u2) => u1 aconv u2 | _ => false) andalso
        counter c1 "visits" = counter c2 "visits" andalso
        (case sel of
          SOME k => counter c2 "selections" = counter c1 "selections" + k
        | NONE => true);
    in
      check name ok (fn () =>
        "without: " ^ result_text ctxt1 r1 ^ "\n  with:    " ^ result_text ctxt2 r2 ^
        "\n  counters without: " ^ counters_text shown_counters c1 ^
        "\n  counters with:    " ^ counters_text shown_counters c2)
    end;
in

(*Mrev with M_K': as simp at the term with kK; Mrev enters only the subscript, so three
  applications: the relation's own rule, Mrev, M_K'*)
val _ = probe_at "Mrev with M_K'" (ctx ["Mrev_MKp"])
  \<^term>\<open>eqs kK (mults (fst (kK, hH)) (atm 771) (atm 773)) z\<close>
  (SOME \<^term>\<open>eqs kK (mults kK (atm 772) (atm 774)) z\<close>)
  \<^term>\<open>eqs kK (mults kK (atm 771) (atm 773)) z\<close>
  [eq_to "applications" 3, eq_to "restarts" 0, eq_to "weakened_marks" 0];

(*Mx (x, G, y) with N_K: x keeps the form it arrived in (mults_unit would rewrite it, but it is
  never walked: the choice after the subscript's change gives N_K, which freezes x)*)
val _ = probe_at "Mx with N_K" (ctx ["Mx_NK"])
  \<^term>\<open>eqs kK (mults (fst (kK, hH)) (mults kK (atm 761) (ones kK)) (atm 776)) z\<close>
  (SOME \<^term>\<open>eqs kK (mults kK (mults kK (atm 761) (ones kK)) (atm 777)) z\<close>)
  \<^term>\<open>eqs kK (mults kK (mults kK (atm 761) (ones kK)) (atm 776)) z\<close>
  [eq_to "weakened_marks" 0];

(*M' (x, y, G) with M_K', with and without a rule that never matches*)
val _ = same_work "M' with M_K', and with a rule that never matches" (ctx ["M'_MKp"])
  (ctx ["M'_MKp", "never_matches"]) \<^term>\<open>eqs kK (mults (fst (kK, hH)) (atm 771) (atm 773)) z\<close>
  NONE;

(*three rules of ftri: equal results with and without the rule that never matches*)
val tF = \<^term>\<open>eqs kK (ftri (atm 901) (atm 903) (atm 906)) z\<close>;
val eF = SOME \<^term>\<open>eqs kK (ftri (atm 902) (atm 904) (atm 907)) z\<close>;
val _ = probe "ftri: r and r'" (ctx ["ftri_r_r'"]) tF eF [];
val _ = probe "ftri: r and r', and R, which never matches here" (ctx ["ftri_r_r'", "ftri_R_rule"])
  tF eF [];

(*the arrival forms: M' at the subscript kK gives the same result; ftri with u arrived as atm 902
  does not: r' is chosen at once and freezes k*)
val _ = probe "M' with M_K' at the subscript kK" (ctx ["M'_MKp"])
  \<^term>\<open>eqs kK (mults kK (atm 771) (atm 773)) z\<close>
  (SOME \<^term>\<open>eqs kK (mults kK (atm 772) (atm 774)) z\<close>) [eq_to "weakened_marks" 0];
val _ = probe "ftri with u arrived as atm 902: r' chosen at once, k frozen"
  (ctx ["ftri_r_r'", "ftri_R_rule"]) \<^term>\<open>eqs kK (ftri (atm 902) (atm 903) (atm 906)) z\<close>
  (SOME \<^term>\<open>eqs kK (ftri (atm 902) (atm 903) (atm 907)) z\<close>) [];

(*y's rewriting written first: walked as mults_H, x starts the rule anew*)
val _ = probe "the second factor's rewriting written first: walked x, y" (ctx ["hyp_y_first"])
  \<^term>\<open>eqs kK (mults kK (atm 51) (atm 53)) z\<close>
  (SOME \<^term>\<open>eqs kK (mults kK (atm 52) (atm 54)) z\<close>)
  [eq_to "restarts" 1, eq_to "weakened_marks" 0];

(*x under a hypothesis about its own old value: x not in restart_reads; one application, the
  weakened mark*)
val _ = probe "x under a hypothesis about its own old value: the weakened mark" (ctx ["hyp_own"])
  \<^term>\<open>eqs kK (mults kK (atm 51) (atm 53)) z\<close>
  (SOME \<^term>\<open>eqs kK (mults kK (atm 52) (atm 53)) z\<close>)
  [eq_to "applications" 2, eq_to "restarts" 0, eq_to "weakened_marks" 1];

(*the cycle: a change of x starts anew; a change of y gives the weakened mark; both: the rule
  anew, then y walked under hq of x's new value changes, and the weakened mark*)
val _ = probe "cyc: x changes, the rule anew" (ctx ["cyc_rules"])
  \<^term>\<open>eqs kK (cyc (atm 911) (atm 918)) z\<close>
  (SOME \<^term>\<open>eqs kK (cyc (atm 912) (atm 918)) z\<close>)
  [eq_to "restarts" 1, eq_to "weakened_marks" 0];
val _ = probe "cyc: x changes, the rule anew, then y changes: the weakened mark"
  (ctx ["cyc_rules"]) \<^term>\<open>eqs kK (cyc (atm 911) (atm 913)) z\<close>
  (SOME \<^term>\<open>eqs kK (cyc (atm 912) (atm 914)) z\<close>)
  [eq_to "restarts" 1, eq_to "weakened_marks" 1];
val _ = probe "cyc: y changes, the weakened mark" (ctx ["cyc_rules"])
  \<^term>\<open>eqs kK (cyc (atm 917) (atm 915)) z\<close>
  (SOME \<^term>\<open>eqs kK (cyc (atm 917) (atm 916)) z\<close>)
  [eq_to "restarts" 0, eq_to "weakened_marks" 1];

(*a change under a hypothesis about the old value, then a change in restart_reads: no restart,
  the weakened mark*)
val _ = probe "a change of x under its own old value, then of y: no restart" (ctx ["fhw_rules"])
  \<^term>\<open>eqs kK (fhw (atm 51) (atm 921) (atm 923)) z\<close>
  (SOME \<^term>\<open>eqs kK (fhw (atm 52) (atm 922) (atm 923)) z\<close>)
  [eq_to "restarts" 0, eq_to "weakened_marks" 1];

(*a refused start in an earlier application, a clean finish at another term: the ordinary mark*)
val _ = probe "a refused start, then a clean finish elsewhere" (ctx ["pc2_rules"])
  \<^term>\<open>ru kK (pc2 (atm 931) (atm 933) (atm 935)) z\<close>
  (SOME \<^term>\<open>ru kK (pc2 (atm 931) (atm 934) (atm 936)) z\<close>)
  [eq_to "refused_starts" 1, eq_to "weakened_marks" 0];

(*fr2_R, fr2_R' (its premises in the other order), each with and without an ordinary rule: all
  as simp at fr2 kK (atm 886)*)
val tR = \<^term>\<open>eqs kK (fr2 (fst (kK, hH)) (atm 886)) z\<close>;
val eR = SOME \<^term>\<open>eqs kK (fr2 kK (atm 886)) z\<close>;
val sR = \<^term>\<open>eqs kK (fr2 kK (atm 886)) z\<close>;
val _ = probe_at "fr2_R with an ordinary rule" (ctx ["fr2_R_ordinary"]) tR eR sR [];
val _ = probe_at "fr2_R' with an ordinary rule" (ctx ["fr2_R'_ordinary"]) tR eR sR [];
val _ = probe_at "fr2_R alone" (ctx ["fr2_R_alone"]) tR eR sR [];
val _ = probe_at "fr2_R' alone" (ctx ["fr2_R'_alone"]) tR eR sR [];

(*hypothesis on y about x: the subscript changes, the rule anew (the subscript is in its premise
  relations); x changes, the rule anew from the last choice; three applications at the root (one
  more of the inner node, one of the relation's own rule)*)
val tHG = \<^term>\<open>eqs kK (mults (fst (kK, hH)) (mults kK (atm 761) (ones kK)) (atm 771)) z\<close>;
val eHG = SOME \<^term>\<open>eqs kK (mults kK (atm 761) (atm 772)) z\<close>;
val sHG = \<^term>\<open>eqs kK (mults kK (atm 761) (atm 771)) z\<close>;
val _ = probe_at "the hypothesis pa x on y" (ctx ["hyp_G"]) tHG eHG sHG
  [eq_to "applications" 5, eq_to "restarts" 2, eq_to "differences" 0,
   eq_to "weakened_marks" 0];
val _ = same_work "the hypothesis pa x on y, and a rule that never matches: one more selection"
  (ctx ["hyp_G"]) (ctx ["hyp_G", "never_matches"]) tHG (SOME 1);

(*the same, its relations written eqs kK: the subscript is not in restart_reads; the subscript's
  change keeps the rule going; x's change starts it anew*)
val _ = probe_at "the hypothesis pa x on y, the relations eqs kK" (ctx ["hyp_G_kK"]) tHG eHG sHG
  [eq_to "applications" 4, eq_to "restarts" 1, eq_to "weakened_marks" 0];

(*chf: walk order y, x, w; x walked once, under pa of y's new value; the ordinary mark*)
val tCh = \<^term>\<open>eqs kK (chf (atm 941) (atm 943) (atm 945)) z\<close>;
val eCh = SOME \<^term>\<open>eqs kK (chf (atm 946) (atm 944) (atm 945)) z\<close>;
val _ = probe "chf" (ctx ["chf_rules"]) tCh eCh [eq_to "weakened_marks" 0];
val _ = probe "chf written (y, x, w)" (ctx ["chf_rules_yxw"]) tCh eCh [eq_to "weakened_marks" 0];

(*cjx_X: walk order x, y; one application; the weakened mark; x unchanged.  With hq y': walk
  order y, x; the ordinary mark; x rewritten*)
val _ = probe "cjx_X" (ctx ["cjx_X_rules"])
  \<^term>\<open>ru kK (cjx (atm 951) (atm 953)) z\<close>
  (SOME \<^term>\<open>ru kK (cjx (atm 951) (atm 954)) z\<close>)
  [eq_to "applications" 2, eq_to "weakened_marks" 1];
val _ = probe "cjx_X with hq y'" (ctx ["cjx_Xn_rules"])
  \<^term>\<open>ru kK (cjx (atm 951) (atm 953)) z\<close>
  (SOME \<^term>\<open>ru kK (cjx (atm 952) (atm 954)) z\<close>) [eq_to "weakened_marks" 0];

(*a rule whose variable occurs only in the relation: as simp at mults (mk kK) a (atm 971); M
  twice*)
val _ = probe_at "M anew at the relation written eqs (mk kK)" (ctx ["position_fixed"])
  \<^term>\<open>eqs (mk kK) (mults sub0 (atm 961) (atm 971)) z\<close>
  (SOME \<^term>\<open>eqs (mk kK) (mults (mk kK) (atm 961) (atm 972)) z\<close>)
  \<^term>\<open>eqs (mk kK) (mults (mk kK) (atm 961) (atm 971)) z\<close>
  [eq_to "applications" 3, eq_to "restarts" 1, eq_to "weakened_marks" 0];

(*its mirror: the rule for eqs (fst ?p) is not made once the subscript is kK*)
val _ = probe_at "the rule for eqs (fst ?p) not made" (ctx ["position_mirror"])
  \<^term>\<open>eqs kK (mults (fst (kK, hH)) (atm 961) (atm 971)) z\<close>
  (SOME \<^term>\<open>eqs kK (mults kK (atm 961) (atm 971)) z\<close>)
  \<^term>\<open>eqs kK (mults kK (atm 961) (atm 971)) z\<close> [eq_to "weakened_marks" 0];

(*gg2: walk order x, G; x at eqs sub0 without a step; G changes, the rule anew; x entered again
  by a difference visit at eqs (mk kK), which makes the step*)
val _ = probe_at "x entered again at the relation written with the new subscript"
  (ctx ["gg2_rules"])
  \<^term>\<open>eqs (mk kK) (gg2 sub0 (atm 971)) z\<close>
  (SOME \<^term>\<open>eqs (mk kK) (gg2 (mk kK) (atm 972)) z\<close>)
  \<^term>\<open>eqs (mk kK) (gg2 (mk kK) (atm 971)) z\<close>
  [eq_to "restarts" 1, at_least "differences" 1, eq_to "weakened_marks" 0];

(*M walks y first, then x's change (x is read by mults_fixed_hyp only) chooses that rule, which
  walks y under its hypothesis*)
val _ = probe_at "M (y, x, G), then x's change chooses the rule with the fixed hypothesis"
  (ctx ["M_yxG_fixed_hyp"])
  \<^term>\<open>eqs kK (mults kK one1 (atm 983)) z\<close>
  (SOME \<^term>\<open>eqs kK (mults kK (ones kK) (atm 984)) z\<close>)
  \<^term>\<open>eqs kK (mults kK (ones kK) (atm 983)) z\<close> [eq_to "weakened_marks" 0];

val _ =
  check "the finishes of nodes are checked by the debug comparison"
    (Raw_Simplifier.checked_finishes () > 0) (K "no finish checked");

end
\<close>


section \<open>The walk order and restart_reads of every rule, by argument\<close>

ML \<open>
local
  val ctxt0 = \<^context>;
  fun chk name th walk restart =
    Extended_Cong_Test.check_walk_order ctxt0 ("walk order and restart_reads of " ^ name) th walk
      restart;
in
  val _ = chk "mults_M" @{thm mults_M} [0, 1, 2] [0];
  val _ = chk "mults_MKp" @{thm mults_MKp} [1, 2] [];
  val _ = chk "mults_Mrev" @{thm mults_Mrev} [0, 2, 1] [0];
  val _ = chk "fr2_R" @{thm fr2_R} [0, 1] [0];
  val _ = chk "fr2_R'" @{thm fr2_R'} [0, 1] [0];
  val _ = chk "mults_H" @{thm mults_H} [1, 2] [1];
  val _ = chk "kw2_r" @{thm kw2_r} [0, 1] [];
  val _ = chk "cjx_P" @{thm cjx_P} [0, 1] [0];
  val _ = chk "cjx_SC" @{thm cjx_SC} [0, 1] [];
  val _ = chk "cjx_X" @{thm cjx_X} [0, 1] [];
  val _ = chk "cjx_Xn (hq y')" @{thm cjx_Xn} [1, 0] [];
  val _ = chk "uvv_ru1" @{thm uvv_ru1} [0] [];
  val _ = chk "mults_hyp_G" @{thm mults_hyp_G} [0, 1, 2] [0, 1];
  val _ = chk "mults_hyp_G_kK" @{thm mults_hyp_G_kK} [0, 1, 2] [1];
  val _ = chk "chf_rule" @{thm chf_rule} [1, 0, 2] [0, 1];
  val _ = chk "chf_rule_yxw" @{thm chf_rule_yxw} [1, 0, 2] [0, 1];
  val _ = chk "mults_hyp_y_first" @{thm mults_hyp_y_first} [1, 2] [1];
  val _ = chk "mults_hyp_own" @{thm mults_hyp_own} [1, 2] [];
  val _ = chk "cyc_r" @{thm cyc_r} [0, 1] [0];
  val _ = chk "mults_Mx" @{thm mults_Mx} [0, 1, 2] [0];
  val _ = chk "mults_M'" @{thm mults_M'} [0, 1, 2] [0];
  val _ = chk "gg2_r" @{thm gg2_r} [1, 0] [0];
end
\<close>


section \<open>The warning when the walk order differs from the written order\<close>

ML \<open>
local
  open Extended_Cong_Test;
  val thy = \<^theory>;
  fun w name text ths expected =
    check_outcome name (fn () => ignore (declare thy text ths)) expected;
  val reordered = "WARNING: The simplifier uses this congruence rule with its premises in \
    \another order:\n";
in

val _ = w "the warning: mults_Mrev" "cong \"eqs G\"" @{thms mults_Mrev}
  ("(no error)\n" ^ reordered ^
    "\<lbrakk>G = G'; eqs G y y'; eqs G x x'\<rbrakk> \<Longrightarrow> eqs G (mults G x y) (mults G' x' y')");

val _ = w "the warning: fr2_R" "cong \"eqs (fst p)\"" @{thms fr2_R}
  ("(no error)\n" ^ reordered ^
    "\<lbrakk>fst p = G'; eqs (fst p) y y'\<rbrakk> \<Longrightarrow> eqs (fst p) (fr2 (fst p) y) (fr2 G' y')");

val _ = w "the warning: mults_Mx" "cong \"eqs G\"" @{thms mults_Mx}
  ("(no error)\n" ^ reordered ^
    "\<lbrakk>G = G'; eqs G x x'; eqs G y y'\<rbrakk> \<Longrightarrow> eqs G (mults G x y) (mults G' x' y')");

val _ = w "the warning: cjx_X, the condition stays in place" "cong \"ru G\"" @{thms cjx_X}
  ("(no error)\n" ^ reordered ^
    "\<lbrakk>okp x; hq y \<Longrightarrow> ru G x x'; ru G y y'\<rbrakk> \<Longrightarrow> ru G (cjx x y) (cjx x' y')");

val _ = w "mults_Mrev restated in the printed order: no warning" "cong \"eqs G\""
  @{thms mults_Mrev_walk} "(no error)";

val _ = w "mults_M, the walk order as written: no warning" "cong \"eqs G\"" @{thms mults_M}
  "(no error)";

val _ = w "mults_Mrev deleted: no warning" "cong del \"eqs G\"" @{thms mults_Mrev} "(no error)";

val _ = w "a frozen argument and another order: both warnings, separately" "cong \"eqs G\""
  @{thms mf_r}
  ("(no error)\n" ^
    "WARNING: This congruence rule does not rewrite the argument x, so the simplifier leaves x \
    \unchanged wherever it uses this rule:\n\
    \\<lbrakk>eqs G y y'; G = G'\<rbrakk> \<Longrightarrow> eqs G (mf G x y) (mf G' x y')\n" ^
    reordered ^ "\<lbrakk>G = G'; eqs G y y'\<rbrakk> \<Longrightarrow> eqs G (mf G x y) (mf G' x y')");

end
\<close>

end
