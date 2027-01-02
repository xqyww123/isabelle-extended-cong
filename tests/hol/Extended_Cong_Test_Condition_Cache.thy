(* The cache of the conditions of rules in one call: a condition is proved once for sibling
   nodes; a condition proved under a hypothesis does not serve outside it, and one that fails
   outside a hypothesis is proved again under it; under simp's mutual mode a condition proved
   while one premise is assumed does not serve while that premise is simplified; a condition
   proved for a rule does not take the sorts of that rule into other proofs.  Also with
   simp_conditions_once: a condition that asks its own rule again, and conditions of a relation
   solver.  Any failing check fails the build. *)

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

text \<open>No type is of the class lone.  The rule of cnd2 asks cnd kK first and then fails.\<close>

class lone = fixes lone :: 'a

definition cnd2 :: "mstr \<Rightarrow> mstr \<Rightarrow> bool" where "cnd2 G H \<longleftrightarrow> True"
definition no_lone :: "'b::lone \<Rightarrow> bool" where "no_lone x \<longleftrightarrow> False"

lemma cnd2_lone: "cnd kK \<Longrightarrow> no_lone (b::'b::lone) \<Longrightarrow> cnd2 kK kK"
  and nd_r2: "cnd2 kK kK \<Longrightarrow> eqs kK x x' \<Longrightarrow> eqs kK (nd x) (nd x')"
  by (simp_all add: cnd2_def nd_def eqs_def)

bundle lone_rules = cnd2_lone [simp] nd_r2 [cong "eqs kK"]
bundle nd_rules = nd_r [cong "eqs kK"] ne_r [cong "eqs kK"] nd_a [simp] nd_b [simp] nd_c [simp]
bundle siblings = pp2_r [cong "eqs kK"] cnd_kK [simp]
bundle branch_xy = brh_xy [cong "eqs kK"]
bundle branch_yx = brh_yx [cong "eqs kK"]

text \<open>The condition of the rule of \<open>cq\<close> asks \<open>cq\<close> again, at two other arguments.\<close>

definition cyc :: bool where "cyc \<longleftrightarrow> False"
definition cq :: "int \<Rightarrow> bool" where "cq x \<longleftrightarrow> False"

lemma cq_r: "cyc \<Longrightarrow> eqs kK x x' \<Longrightarrow> cq x = cq x'"
  and cyc_1: "cq (atm 61) \<Longrightarrow> cyc" and cyc_2: "cq (atm 63) \<Longrightarrow> cyc"
  by (simp_all add: cyc_def cq_def)

bundle cyc_rules = cq_r [cong "eqs kK"] cyc_1 [simp] cyc_2 [simp] nd_a [simp] nd_b [simp]
  nd_c [simp]

text \<open>The condition of the reflexivity of \<open>ez (atm 70)\<close> is provable only with \<open>fz_eq\<close>.\<close>

definition cz :: "int \<Rightarrow> bool" where "cz x \<longleftrightarrow> True"
definition fz :: "int \<Rightarrow> int" where "fz x = x"
definition ez :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where "ez z x y \<longleftrightarrow> True"
definition kz :: "int \<Rightarrow> bool" where "kz z \<longleftrightarrow> True"
definition wz :: "int \<Rightarrow> bool" where "wz z \<longleftrightarrow> True"
definition rz :: "bool \<Rightarrow> bool \<Rightarrow> bool" where "rz p q \<longleftrightarrow> True"

lemma ez_refl: "cz (fz z) \<Longrightarrow> ez z x x"
  and ez_trans [trans]: "ez z x y \<Longrightarrow> ez z y w \<Longrightarrow> ez z x w"
  and kz_I: "ez (atm 70) (atm 71) u \<Longrightarrow> kz (atm 70)"
  and wz_I: "ez (atm 70) (atm 71) (atm 71) \<Longrightarrow> wz (atm 70)"
  and rz_True: "rz p True"
  and cz_70: "cz (atm 70)"
  and fz_eq: "fz (atm 70) = atm 70"
  by (simp_all add: cz_def fz_def ez_def kz_def wz_def rz_def)

bundle ez_rules = ez_refl [cong "ez z"] wz_I [simp] rz_True [simp] cz_70 [simp]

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

(*nd_r2, the later rule, is tried first: its condition asks cnd kK for cnd2_lone and fails*)
val _ =
  let
    val ctxt = ctx ["nd_rules", "siblings", "lone_rules"];
    val th = Simplifier.rewrite ctxt (Thm.cterm_of ctxt \<^term>\<open>eqs kK (nd (atm 61)) z\<close>);
  in
    check "a condition proved for a rule that then fails: rewritten by the other rule"
      (Thm.term_of (Thm.rhs_of th) aconv \<^term>\<open>eqs kK (nd (atm 62)) z\<close>)
      (fn () => thm_text ctxt th);
    check "a condition proved for a rule that then fails: no sort of that rule in the result"
      (null (Thm.extra_shyps (Thm.strip_shyps th)))
      (fn () => commas (map (Syntax.string_of_sort ctxt) (Thm.extra_shyps th)))
  end;

(*cnd kK is provable only under the hypothesis of brh's first argument*)
val _ = probe "proved under the hypothesis first: it does not serve outside"
  (ctx ["nd_rules", "branch_xy"])
  \<^term>\<open>eqs kK (brh (cnd kK) (nd (atm 61)) (nd (atm 63))) z\<close>
  (SOME \<^term>\<open>eqs kK (brh (cnd kK) (nd (atm 62)) (nd (atm 63))) z\<close>) [];
val _ = probe "failed outside the hypothesis first: it is proved under it"
  (ctx ["nd_rules", "branch_yx"])
  \<^term>\<open>eqs kK (brh (cnd kK) (nd (atm 61)) (nd (atm 63))) z\<close>
  (SOME \<^term>\<open>eqs kK (brh (cnd kK) (nd (atm 62)) (nd (atm 63))) z\<close>) [];

(*without simp_conditions_once the number of calls doubles with each two levels of depth*)
val _ = probe "the condition of a rule asks the rule again"
  (ctx ["cyc_rules"] |> Config.put Raw_Simplifier.simp_conditions_once true)
  \<^term>\<open>cq (atm 65)\<close> (SOME \<^term>\<open>cq (atm 65)\<close>) [at_most "simp_calls" 6];

(*A relation solver proves the condition cz (fz (atm 70)) on the context of its tactic, with no
  call of the simplifier between.  It fails for wz_I; the simproc then asks it with fz_eq*)
val _ =
  let
    val kz_simproc =
      Simplifier.make_simproc \<^context>
       {name = "kz", kind = Simplifier.Simproc, lhss = [\<^term>\<open>kz (atm 70)\<close>],
        proc = fn _ => fn ctxt => fn _ =>
          SINGLE (Simplifier.asm_full_simp_tac (Simplifier.add_simps [@{thm fz_eq}] ctxt) 1)
            (Goal.init (Thm.cprem_of @{thm kz_I} 1))
          |> Option.mapPartial (fn st =>
              if Thm.no_prems st then SOME ((Goal.conclude st RS @{thm kz_I}) RS @{thm Eq_TrueI})
              else NONE),
        identifier = []};
  in
    probe "a condition of a relation solver, asked again with one more rule"
      (ctx ["ez_rules"] |> Simplifier.add_proc kz_simproc
        |> Config.put Raw_Simplifier.simp_conditions_once true)
      \<^term>\<open>rz (wz (atm 70)) (kz (atm 70))\<close> (SOME \<^term>\<open>True\<close>) []
  end;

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
