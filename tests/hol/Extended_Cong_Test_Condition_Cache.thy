(* The cache of the conditions of rules in one call: a condition is proved once for sibling
   nodes; a condition proved under a hypothesis does not serve outside it, and one that fails
   outside a hypothesis is proved again under it; under simp's mutual mode a condition proved
   while one premise is assumed does not serve while that premise is simplified.  Any failing
   check fails the build. *)

theory Extended_Cong_Test_Condition_Cache
  imports Extended_Cong_Test_Relations
begin

definition cnd :: "mstr \<Rightarrow> bool" where "cnd G \<longleftrightarrow> True"
definition nd :: "int \<Rightarrow> int" where "nd x = 0"
definition ne :: "int \<Rightarrow> int" where "ne x = 0"
definition pp2 :: "int \<Rightarrow> int \<Rightarrow> int" where "pp2 a b = 0"
definition brh :: "bool \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int" where "brh c x y = 0"

lemma cnd_kK: "cnd kK"
  by (simp add: cnd_def)

text \<open>The rule of nd has the condition \<^term>\<open>cnd kK\<close>; pp2 walks both arguments; brh walks its
  second argument under the hypothesis of its first, either before or after its third.\<close>

lemma nd_r: "cnd kK \<Longrightarrow> eqs kK x x' \<Longrightarrow> eqs kK (nd x) (nd x')"
  and ne_r: "cnd kK \<Longrightarrow> eqs kK x x' \<Longrightarrow> eqs kK (ne x) (ne x')"
  and pp2_r: "eqs kK a a' \<Longrightarrow> eqs kK b b' \<Longrightarrow> eqs kK (pp2 a b) (pp2 a' b')"
  and brh_xy: "(c \<Longrightarrow> eqs kK x x') \<Longrightarrow> eqs kK y y' \<Longrightarrow> eqs kK (brh c x y) (brh c x' y')"
  and brh_yx: "eqs kK y y' \<Longrightarrow> (c \<Longrightarrow> eqs kK x x') \<Longrightarrow> eqs kK (brh c x y) (brh c x' y')"
  and nd_a: "eqs kK (atm 61) (atm 62)" and nd_b: "eqs kK (atm 63) (atm 64)"
  and nd_c: "eqs kK (atm 65) (atm 66)"
  by (simp_all add: nd_def ne_def pp2_def brh_def atm_def eqs_def)

bundle nd_rules = nd_r [cong "eqs kK"] ne_r [cong "eqs kK"] nd_a [simp] nd_b [simp] nd_c [simp]
bundle siblings = pp2_r [cong "eqs kK"] cnd_kK [simp]
bundle branch_xy = brh_xy [cong "eqs kK"]
bundle branch_yx = brh_yx [cong "eqs kK"]

ML \<open>
local
  open Extended_Cong_Test;
  val ctxt0 = \<^context>;
  fun ctx bs = include_bundles bs ctxt0;
in

(*with one head the second node takes the cached choice and asks nothing; with two heads it
  asks the cached condition*)
val _ = probe "one condition at two sibling nodes of one head: proved once"
  (ctx ["nd_rules", "siblings"])
  \<^term>\<open>eqs kK (pp2 (nd (atm 61)) (nd (atm 63))) z\<close>
  (SOME \<^term>\<open>eqs kK (pp2 (nd (atm 62)) (nd (atm 64))) z\<close>) [eq_to "condition_proofs" 1];
val _ = probe "one condition at two sibling nodes of two heads: proved once, then cached"
  (ctx ["nd_rules", "siblings"])
  \<^term>\<open>eqs kK (pp2 (nd (atm 61)) (ne (atm 63))) z\<close>
  (SOME \<^term>\<open>eqs kK (pp2 (nd (atm 62)) (ne (atm 64))) z\<close>)
  [eq_to "condition_proofs" 1, at_least "condition_cache_hits" 1];

(*cnd kK is provable only under the hypothesis of brh's first argument*)
val _ = probe "proved under the hypothesis first: it does not serve outside"
  (ctx ["nd_rules", "branch_xy"])
  \<^term>\<open>eqs kK (brh (cnd kK) (nd (atm 61)) (nd (atm 63))) z\<close>
  (SOME \<^term>\<open>eqs kK (brh (cnd kK) (nd (atm 62)) (nd (atm 63))) z\<close>) [];
val _ = probe "failed outside the hypothesis first: it is proved under it"
  (ctx ["nd_rules", "branch_yx"])
  \<^term>\<open>eqs kK (brh (cnd kK) (nd (atm 61)) (nd (atm 63))) z\<close>
  (SOME \<^term>\<open>eqs kK (brh (cnd kK) (nd (atm 62)) (nd (atm 63))) z\<close>) [];

(*simp's mutual mode: the first premise is simplified while the second, which gives cnd kK, is
  assumed; the second is simplified while only the first is assumed, so its node stays*)
val _ =
  let
    val ctxt = ctx ["nd_rules"];
    val goal =
      \<^prop>\<open>eqs kK (nd (atm 61)) w \<Longrightarrow> cnd kK \<and> eqs kK (nd (atm 63)) w \<Longrightarrow> eqs kK (nd (atm 65)) w\<close>;
    val res =
      Extended_Cong_Test.capture "mutual mode"
        (fn () =>
          Seq.pull (Simplifier.asm_full_simp_tac ctxt 1 (Goal.init (Thm.cterm_of ctxt goal))));
  in
    (case res of
      SOME (st, _) =>
        check "mutual mode: a condition proved under a premise does not serve that premise"
          (null (Thm.hyps_of st) andalso
            exists (Term.exists_subterm (fn t => t aconv \<^term>\<open>nd (atm 63)\<close>)) (Thm.prems_of st)
            andalso
            not (exists (Term.exists_subterm (fn t => t aconv \<^term>\<open>nd (atm 64)\<close>)) (Thm.prems_of st)))
          (fn () => thm_text ctxt st)
    | NONE => check "mutual mode: the tactic gives a result" false (K "the tactic fails"))
  end;

end
\<close>

end
