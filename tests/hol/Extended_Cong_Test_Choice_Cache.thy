(* The choice made at a node is reused only under the set of assumed propositions it was made
   under: a pair of rules whose rewritings assume a new proposition at every level of a chain
   (one choice per level, none reused), and a choice made again where more is assumed.  Any
   failing check fails the build. *)

theory Extended_Cong_Test_Choice_Cache
  imports Extended_Cong_Test_Relations
begin

text \<open>\<open>cv_P\<close> concludes \<open>eqs hS2\<close>, \<open>cv_Q\<close> concludes \<open>eqs gS2\<close>; \<open>eqs hS2\<close> entails \<open>eqs gS2\<close>
  only under \<^term>\<open>subgrp hS2 gS2\<close>, which is not provable.  \<open>cv_Pn\<close> is \<open>cv_P\<close> with the left
  side \<open>cv x (cv u v)\<close>.  \<open>kk_rule\<close> assumes \<^term>\<open>hS2 = gS2\<close> in its argument.\<close>

definition cv :: "int \<Rightarrow> int \<Rightarrow> int" where "cv x y = 0"
definition hh :: "int \<Rightarrow> int \<Rightarrow> int" where "hh x y = 0"
definition kk :: "int \<Rightarrow> int" where "kk x = 0"

lemma cv_P: "(hp x \<Longrightarrow> eqs gS2 y y') \<Longrightarrow> eqs hS2 (cv x y) (cv x y')"
  and cv_Q: "(hq x \<Longrightarrow> eqs gS2 y y') \<Longrightarrow> eqs gS2 (cv x y) (cv x y')"
  and cv_Pn: "(hp x \<Longrightarrow> eqs gS2 (cv u v) y') \<Longrightarrow> eqs hS2 (cv x (cv u v)) (cv x y')"
  and hh_xy: "eqs gS2 x x' \<Longrightarrow> eqs gS2 y y' \<Longrightarrow> eqs gS2 (hh x y) (hh x' y')"
  and hh_yx: "eqs gS2 y y' \<Longrightarrow> eqs gS2 x x' \<Longrightarrow> eqs gS2 (hh x y) (hh x' y')"
  and kk_rule: "(hS2 = gS2 \<Longrightarrow> eqs gS2 x x') \<Longrightarrow> eqs gS2 (kk x) (kk x')"
  and cv_a: "hp (atm 790) \<Longrightarrow> eqs gS2 (atm 791) (atm 792)"
  by (simp_all add: cv_def hh_def kk_def atm_def eqs_def)

bundle cv_Q_P = cv_Q [cong "eqs gS2"] cv_P [cong "eqs hS2"]
bundle cv_P_Q = cv_P [cong "eqs hS2"] cv_Q [cong "eqs gS2"]
bundle cv_Q_alone = cv_Q [cong "eqs gS2"]
bundle cv_Pn_Q = cv_Pn [cong "eqs hS2"] cv_Q [cong "eqs gS2"]
bundle cv_Q_Pn = cv_Q [cong "eqs gS2"] cv_Pn [cong "eqs hS2"]
bundle cv_hh_xy = cv_Q [cong "eqs gS2"] cv_P [cong "eqs hS2"] hh_xy [cong "eqs gS2"]
  kk_rule [cong "eqs gS2"] cv_a [simp]
bundle cv_hh_yx = cv_Q [cong "eqs gS2"] cv_P [cong "eqs hS2"] hh_yx [cong "eqs gS2"]
  kk_rule [cong "eqs gS2"] cv_a [simp]

ML \<open>
local
  open Extended_Cong_Test;
  val ctxt0 = \<^context>;
  fun ctx bs = include_bundles bs ctxt0;
  (*cv (atm 901) (cv (atm 902) ... (atm 999)), d levels*)
  fun chain d =
    fold (fn k => fn t => \<^Const>\<open>cv\<close> $ (\<^Const>\<open>atm\<close> $ HOLogic.mk_number \<^Type>\<open>nat\<close> (900 + k)) $ t)
      (1 upto d) (\<^Const>\<open>atm\<close> $ HOLogic.mk_number \<^Type>\<open>nat\<close> 999);
  fun at_gS2 t = \<^Const>\<open>eqs\<close> $ \<^Const>\<open>gS2\<close> $ t $ Free ("z", \<^Type>\<open>int\<close>);
  fun on_chain name bundles d conditions =
    probe (name ^ ", a chain of " ^ string_of_int d) (ctx bundles) (at_gS2 (chain d))
      (SOME (at_gS2 (chain d))) conditions;
in

(*one choice per level, no kept choice used*)
val _ = on_chain "the pair, cv_P first, cv_Q last" ["cv_P_Q"] 8
  [eq_to "selection_hits" 0, eq_to "engine_questions" 0, eq_to "normal_forms" 0,
   at_most "attempts" 9];
val _ = on_chain "the pair, cv_Q first, cv_P last" ["cv_Q_P"] 8
  [eq_to "selection_hits" 0, at_most "engine_questions" 1, at_most "normal_forms" 16,
   eq_to "condition_proofs" 0];
val _ = on_chain "cv_Q alone" ["cv_Q_alone"] 8 [eq_to "selection_hits" 0];
val _ = on_chain "cv_P with the left side cv x (cv u v), first" ["cv_Pn_Q"] 8
  [eq_to "condition_proofs" 0];
val _ = on_chain "cv_P with the left side cv x (cv u v), last" ["cv_Q_Pn"] 8
  [eq_to "condition_proofs" 0];

(*a choice made again where more is assumed*)
val t = \<^term>\<open>eqs gS2 (hh (cv (atm 790) (atm 791)) (kk (cv (atm 790) (atm 791)))) z\<close>;
val e = SOME \<^term>\<open>eqs gS2 (hh (cv (atm 790) (atm 791)) (kk (cv (atm 790) (atm 792)))) z\<close>;
val _ = probe "a choice made again where more is assumed, x first" (ctx ["cv_hh_xy"]) t e [];
val _ = probe "a choice made again where more is assumed, y first" (ctx ["cv_hh_yx"]) t e [];

end
\<close>

end
