(* Marks of simplified subterms when a step moves a subterm out of a hypothesis: the node made
   under the hypothesis is not skipped where its mark does not hold, and gets a difference
   visit; a mark that rests on answers about candidates that were not chosen; a mark of the
   existing descent after a choice that chose nothing.  Any failing check fails the build. *)

theory Extended_Cong_Test_Marks
  imports Extended_Cong_Test_Relations
begin

section \<open>A node moved out of the hypothesis it was simplified under\<close>

text \<open>\<open>gmark_R1\<close> needs \<^term>\<open>hp m\<close>, which only the rule of \<open>kmark\<close> assumes; \<open>kmark\<close> is an
  identity.  Once moved out, \<open>gmark_R2\<close> is chosen.\<close>

definition gmark :: "int \<Rightarrow> int \<Rightarrow> int" where "gmark m x = 0"
definition kmark :: "int \<Rightarrow> int \<Rightarrow> int" where "kmark n x = x"

lemma gmark_R2: "eqs kK m m' \<Longrightarrow> eqs kK (gmark m x) (gmark m' x)"
  and gmark_R1: "hp m \<Longrightarrow> eqs kK x x' \<Longrightarrow> eqs kK (gmark m x) (gmark m x')"
  and kmark_rule: "(hp n \<Longrightarrow> eqs kK x x') \<Longrightarrow> eqs kK (kmark n x) (kmark n x')"
  and kmark_step: "kmark n x = x"
  and gmark_a: "eqs kK (atm 760) (atm 761)" and gmark_b: "eqs kK (atm 762) (atm 763)"
  by (simp_all add: gmark_def kmark_def hp_def atm_def eqs_def)

bundle mark_moved_out = gmark_R2 [cong "eqs kK"] gmark_R1 [cong "eqs kK"]
  kmark_rule [cong "eqs kK"] kmark_step [simp] gmark_a [simp] gmark_b [simp]


section \<open>A negative answer under a hypothesis that rewrites a relation's parameter\<close>

text \<open>The relation \<open>eqs hS4\<close> of \<open>cvh_P\<close> has the normal form \<open>eqs hS2\<close>, which entails \<open>apx\<close>.  Under
  the hypothesis \<open>hS2 = hS3\<close> of \<open>khs_rule\<close> it is \<open>eqs hS3\<close>, which does not.\<close>

definition hS3 :: mstr where "hS3 = hS2"
definition hS4 :: mstr where "hS4 = hS2"
definition cvh :: "int \<Rightarrow> int \<Rightarrow> int" where "cvh x y = 0"
definition khs :: "int \<Rightarrow> int" where "khs x = x"

lemma cvh_Q: "(hq x \<Longrightarrow> apx y y') \<Longrightarrow> eqs gS2 (cvh x y) (cvh x y')"
  and cvh_P: "(hp x \<Longrightarrow> apx y y') \<Longrightarrow> eqs hS4 (cvh x y) (cvh x y')"
  and khs_rule: "(hS2 = hS3 \<Longrightarrow> apx x x') \<Longrightarrow> apx (khs x) (khs x')"
  and khs_step: "khs x = x"
  and cvh_a: "hp (atm 765) \<Longrightarrow> apx (atm 766) (atm 767)"
  by (simp_all add: cvh_def khs_def hS3_def atm_def eqs_def apx_def)

bundle mark_negative_answer = cvh_Q [cong "eqs gS2"] cvh_P [cong "eqs hS4"] khs_rule [cong "apx"]
  khs_step [simp] cvh_a [simp] hS4_def [simp]
bundle mark_nothing_chosen = cvh_P [cong "eqs hS4"] khs_rule [cong "apx"] khs_step [simp]
  cvh_a [simp] hS4_def [simp]


section \<open>The answers of a choice come from candidates that are not chosen\<close>

text \<open>Inside \<open>ku\<close>, whose rule assumes \<^term>\<open>pu v\<close>, the specific rule \<open>fu_s\<close> (condition
  \<^term>\<open>pu w\<close>) is usable but not chosen there; \<open>fu_c\<close> is.  Outside, \<open>fu_u\<close>.\<close>

definition fu :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int" where "fu x y w = 0"
definition ku :: "int \<Rightarrow> int \<Rightarrow> int" where "ku v y = y"
definition hu :: "int \<Rightarrow> int \<Rightarrow> int" where "hu x y = 0"
definition pu :: "int \<Rightarrow> bool" where "pu x \<longleftrightarrow> True"

lemma fu_s: "pu w \<Longrightarrow> eqs kK w w' \<Longrightarrow>
    eqs kK (fu (atm 820) (atm 821) w) (fu (atm 820) (atm 821) w')"
  and fu_c: "eqs kK x x' \<Longrightarrow> eqs kK (fu x y (atm 822)) (fu x' y (atm 822))"
  and fu_u: "eqs kK w w' \<Longrightarrow> eqs kK (fu x (atm 821) w) (fu x (atm 821) w')"
  and pu_rew: "eqs kK (atm 822) (atm 823)"
  and ku_rule: "(pu v \<Longrightarrow> eqs kK y y') \<Longrightarrow> eqs kK (ku v y) (ku v y')"
  and ku_step: "ku v y = y"
  and hu_xy: "eqs kK x x' \<Longrightarrow> eqs kK y y' \<Longrightarrow> eqs kK (hu x y) (hu x' y')"
  and hu_yx: "eqs kK y y' \<Longrightarrow> eqs kK x x' \<Longrightarrow> eqs kK (hu x y) (hu x' y')"
  by (simp_all add: fu_def ku_def hu_def pu_def atm_def eqs_def)

bundle fu_rules = fu_s [cong "eqs kK"] fu_c [cong "eqs kK"] fu_u [cong "eqs kK"] pu_rew [simp]
  ku_rule [cong "eqs kK"]
bundle hu_xy_rule = hu_xy [cong "eqs kK"]
bundle hu_yx_rule = hu_yx [cong "eqs kK"]
bundle ku_step_rule = ku_step [simp]


section \<open>The checks\<close>

ML \<open>
local
  open Extended_Cong_Test;
  val ctxt0 = \<^context>;
  fun ctx bs = include_bundles bs ctxt0;
in

val _ = probe "moved out of the hypothesis: gmark_R2" (ctx ["mark_moved_out"])
  \<^term>\<open>eqs kK (kmark (atm 762) (gmark (atm 762) (atm 760))) z\<close>
  (SOME \<^term>\<open>eqs kK (gmark (atm 763) (atm 761)) z\<close>) [at_least "differences" 1];
val _ = probe "simp started at the term moved out" (ctx ["mark_moved_out"])
  \<^term>\<open>eqs kK (gmark (atm 762) (atm 761)) z\<close>
  (SOME \<^term>\<open>eqs kK (gmark (atm 763) (atm 761)) z\<close>) [];
val _ = probe "a negative answer under a hypothesis on hS2" (ctx ["mark_negative_answer"])
  \<^term>\<open>apx (khs (cvh (atm 765) (atm 766))) z\<close>
  (SOME \<^term>\<open>apx (cvh (atm 765) (atm 767)) z\<close>) [at_least "differences" 1];
val _ = probe "a choice that chose nothing, then moved out" (ctx ["mark_nothing_chosen"])
  \<^term>\<open>apx (khs (cvh (atm 765) (atm 766))) z\<close> (SOME \<^term>\<open>apx (cvh (atm 765) (atm 767)) z\<close>)
  [at_least "differences" 1];

(*fu_c is chosen inside ku because fu_s, not chosen, is usable there; its answer is in the mark*)
val tU = \<^term>\<open>eqs kK (hu (ku (atm 822) (fu (atm 820) (atm 821) (atm 822)))
  (fu (atm 820) (atm 821) (atm 822))) z\<close>;
val eU = SOME \<^term>\<open>eqs kK (hu (ku (atm 822) (fu (atm 820) (atm 821) (atm 822)))
  (fu (atm 820) (atm 821) (atm 823))) z\<close>;
val eU_step = SOME \<^term>\<open>eqs kK (hu (fu (atm 820) (atm 821) (atm 823))
  (fu (atm 820) (atm 821) (atm 823))) z\<close>;
val _ = probe "fu_c inside ku, fu_u outside" (ctx ["fu_rules", "hu_xy_rule"]) tU eU [];
val _ = probe "fu_c inside ku, fu_u outside, y first" (ctx ["fu_rules", "hu_yx_rule"]) tU eU [];
val _ = probe "with the step of ku: the mark not skipped"
  (ctx ["fu_rules", "hu_xy_rule", "ku_step_rule"]) tU eU_step [at_least "differences" 1];
val _ = probe "with the step of ku, y first" (ctx ["fu_rules", "hu_yx_rule", "ku_step_rule"])
  tU eU_step [at_least "differences" 1];

end
\<close>

end
