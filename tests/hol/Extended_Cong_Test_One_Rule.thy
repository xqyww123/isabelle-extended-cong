(* One rule per node: where several rules of a head match, the result is that of the chosen rule
   alone (the last declared of the most specific, after strength), computed here by the same
   rewrite with only that rule declared, at growing sizes; rule sets that loop end at the
   repeated term.  Any failing check fails the build. *)

theory Extended_Cong_Test_One_Rule
  imports Extended_Cong_Test_Relations
begin

section \<open>Heads and rules\<close>

text \<open>\<open>cif\<close> is \<open>If\<close> with rules for two relations; \<open>bnone\<close> has no rule; \<open>ghy\<close> gives its second
  argument two hypotheses about its first; \<open>cq\<close> steps count down at \<open>ru\<close>.\<close>

definition cif :: "bool \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int" where "cif b x y = (if b then x else y)"
definition bnone :: "int \<Rightarrow> int \<Rightarrow> int" where "bnone x y = 0"
definition ghy :: "int \<Rightarrow> int \<Rightarrow> int" where "ghy x y = 0"

lemma cif_True [simp]: "cif True x y = x" and cif_False [simp]: "cif False x y = y"
  by (simp_all add: cif_def)

lemma cif_ru1: "b = b' \<Longrightarrow> (b' \<Longrightarrow> ru1 kK x x') \<Longrightarrow> (\<not> b' \<Longrightarrow> ru1 kK y y') \<Longrightarrow>
    ru1 kK (cif b x y) (cif b' x' y')"
  and cif_ru2: "b = b' \<Longrightarrow> (b' \<Longrightarrow> ru2 kK x x') \<Longrightarrow> (\<not> b' \<Longrightarrow> ru2 kK y y') \<Longrightarrow>
    ru2 kK (cif b x y) (cif b' x' y')"
  by (auto simp: cif_def ru1_def ru2_def)

lemma ghy_hyps: "(hp x \<Longrightarrow> hq x \<Longrightarrow> ru G y y') \<Longrightarrow> ru G (ghy x y) (ghy x y')"
  by (simp add: ghy_def ru_def)

lemma cq_ru: "ru kK (cq i (Su n)) (cq i n)"
  by (simp add: cq_def ru_def)

text \<open>Rule sets that loop: \<open>cjx_SC\<close> with four rewrites whose conditions are each other's
  hypotheses (with and without the condition \<^term>\<open>okp x\<close>); six rewrites of period three
  inside a rule \<open>gg_Rg\<close> whose condition reads its argument; \<open>kh_own\<close>, whose hypothesis is about
  its argument's own value, with \<open>sS_frozen\<close> keeping the member of \<^term>\<open>sS\<close>.\<close>

definition gg :: "int \<Rightarrow> int" where "gg x = 0"
definition kh :: "int \<Rightarrow> int" where "kh x = 0"

lemma t_sc_1: "hq (atm 502) \<Longrightarrow> atm 501 = atm 503"
  and t_sc_2: "hp (atm 503) \<Longrightarrow> atm 502 = atm 504"
  and t_sc_3: "hq (atm 504) \<Longrightarrow> atm 503 = atm 501"
  and t_sc_4: "hp (atm 501) \<Longrightarrow> atm 504 = atm 502"
  and t_sc3_1: "hq (atm 542) \<Longrightarrow> atm 541 = atm 543"
  and t_sc3_2: "hq (atm 544) \<Longrightarrow> atm 543 = atm 545"
  and t_sc3_3: "hq (atm 546) \<Longrightarrow> atm 545 = atm 541"
  and t_sc3_4: "hp (atm 543) \<Longrightarrow> atm 542 = atm 544"
  and t_sc3_5: "hp (atm 545) \<Longrightarrow> atm 544 = atm 546"
  and t_sc3_6: "hp (atm 541) \<Longrightarrow> atm 546 = atm 542"
  and t_own_1: "atm 511 \<in> sS \<Longrightarrow> atm 511 = atm 512"
  and t_own_2: "atm 512 \<in> sS \<Longrightarrow> atm 512 = atm 511"
  by (simp_all add: atm_def)

lemma gg_Rg: "okp x \<Longrightarrow> ru G x x' \<Longrightarrow> ru G (gg x) (gg x')"
  and kh_own: "(x \<in> sS \<Longrightarrow> ru G x x') \<Longrightarrow> ru G (kh x) (kh x')"
  by (simp_all add: gg_def kh_def ru_def)

lemma sS_frozen: "(x \<in> sS) = (x \<in> sS)"
  by (rule refl)

text \<open>Pairs of rules of one head: \<open>cvq_A\<close> (concluding \<open>ru kK\<close>, a hypothesis) and \<open>cvq_B\<close>
  (concluding \<open>ru kK\<close>, declared last), and \<open>cvq_W\<close>, concluding \<open>ru1 kK\<close>, strictly covered;
  rules of \<open>uv\<close> concluding \<open>\<equiv>\<close> whose rewritings are at different relations.\<close>

definition cvq :: "int \<Rightarrow> int \<Rightarrow> int" where "cvq x y = 0"
definition uv :: "int \<Rightarrow> int" where "uv x = 0"

lemma cvq_A: "(hp x \<Longrightarrow> ru1 kK y y') \<Longrightarrow> ru kK (cvq x y) (cvq x y')"
  and cvq_B: "ru kK y y' \<Longrightarrow> ru kK (cvq x y) (cvq x y')"
  and cvq_W: "(hq x \<Longrightarrow> ru1 kK y y') \<Longrightarrow> ru1 kK (cvq x y) (cvq x y')"
  and uv_ru1: "(hp x \<Longrightarrow> ru1 kK x x') \<Longrightarrow> uv x = uv x'"
  and uv_ru: "(hp x \<Longrightarrow> ru kK x x') \<Longrightarrow> uv x = uv x'"
  and uv_ru2: "(hp x \<Longrightarrow> ru2 kK x x') \<Longrightarrow> uv x = uv x'"
  and uv_ru3: "(hp x \<Longrightarrow> ru3 kK x x') \<Longrightarrow> uv x = uv x'"
  and leaf_ru1: "ru1 kK (atm 811) (atm 812)" and leaf_ru3: "ru3 kK (atm 813) (atm 814)"
  by (simp_all add: cvq_def uv_def atm_def ru_def ru1_def ru3_def)


section \<open>Bundles\<close>

bundle ghy_rule = ghy_hyps [cong "ru G"]
bundle cjx_A_B = cjx_A [cong "ru G"] cjx_B [cong "ru G"]
bundle cjx_B_alone = cjx_B [cong "ru G"]
bundle cq_steps = cq_ru [simp]
bundle copy_M = mults_M [cong "eqs G"] mults_unit [simp]
bundle copy_MK = mults_MK [cong "eqs kK"]
bundle copy_MKp = mults_MKp [cong "eqs kK"]
bundle copy_NK = mults_NK [cong "eqs kK"]
bundle MK_alone = mults_MK [cong "eqs kK"] mults_unit [simp]
bundle MKp_alone = mults_MKp [cong "eqs kK"] mults_unit [simp]
bundle NK_alone = mults_NK [cong "eqs kK"] mults_unit [simp]
bundle cif_ru1_ru2 = cif_ru1 [cong "ru1 kK"] cif_ru2 [cong "ru2 kK"]
bundle cif_ru2_alone = cif_ru2 [cong "ru2 kK"]

bundle loop_sc = cjx_SC [cong "ru G"] t_sc_1 [simp] t_sc_2 [simp] t_sc_3 [simp] t_sc_4 [simp]
bundle loop_sc_condition = cjx_SCp [cong "ru G"] t_sc_1 [simp] t_sc_2 [simp] t_sc_3 [simp]
  t_sc_4 [simp] okp_all [simp]
bundle loop_sc_period3 = gg_Rg [cong "ru G"] cjx_SC [cong "ru G"] t_sc3_1 [simp] t_sc3_2 [simp]
  t_sc3_3 [simp] t_sc3_4 [simp] t_sc3_5 [simp] t_sc3_6 [simp] okp_all [simp]
bundle loop_own_value = kh_own [cong "ru G"] t_own_1 [simp] t_own_2 [simp] sS_frozen [cong]

bundle cvq_A_B = cvq_A [cong "ru kK"] cvq_B [cong "ru kK"] leaf_ru1 [simp]
bundle cvq_A_B_W = cvq_A [cong "ru kK"] cvq_B [cong "ru kK"] cvq_W [cong "ru1 kK"]
  leaf_ru1 [simp]
bundle cvq_B_alone = cvq_B [cong "ru kK"] leaf_ru1 [simp]
bundle uv_ru1_ru = uv_ru1 [cong "ru1 kK"] uv_ru [cong "ru kK"] leaf_ru1 [simp]
bundle uv_ru_alone = uv_ru [cong "ru kK"] leaf_ru1 [simp]
bundle uv_ru1_ru2_ru3 = uv_ru1 [cong "ru1 kK"] uv_ru2 [cong "ru2 kK"] uv_ru3 [cong "ru3 kK"]
  leaf_ru3 [simp]
bundle uv_ru3_alone = uv_ru3 [cong "ru3 kK"] leaf_ru3 [simp]


section \<open>The checks\<close>

ML \<open>
local
  open Extended_Cong_Test;
  val ctxt0 = \<^context>;
  fun ctx bs = include_bundles bs ctxt0;

  val kK = \<^Const>\<open>kK\<close>;
  fun ifree name = Free (name, \<^Type>\<open>int\<close>);
  fun numbered name i = name ^ string_of_int i;
  val z = ifree "z" and d = ifree "d" and c = ifree "c";
  val b = Free ("b", \<^Type>\<open>bool\<close>);
  fun un k = funpow k (fn t => \<^Const>\<open>Su\<close> $ t) \<^Const>\<open>Zu\<close>;
  fun at_ru t = \<^Const>\<open>ru\<close> $ kK $ t $ z;
  fun at_eqs t = \<^Const>\<open>eqs\<close> $ kK $ t $ z;
  fun atm i = \<^Const>\<open>atm\<close> $ HOLogic.mk_number \<^Type>\<open>nat\<close> i;

  (*the result of the rules of pair at each size is that of the chosen rule alone, which changes
    the term or keeps it*)
  fun against name pair alone goal sizes changes =
    sizes |> List.app (fn n =>
      let
        val t = goal n;
        val label = name ^ ", size " ^ string_of_int n;
        val (expect, _, _) = rewrite alone t;
        val changed = (case expect of SOME u => not (u aconv t) | NONE => true);
      in
        check (label ^ ": the chosen rule alone " ^ (if changes then "changes" else "keeps"))
          (changed = changes) (fn () => if changed then "changed" else "unchanged");
        probe label pair t expect []
      end);

  (*ghy x1 (ghy x2 (\<dots> c))*)
  fun hypotheses n = fold_rev (fn j => fn t => \<^Const>\<open>ghy\<close> $ ifree (numbered "x" j) $ t) (1 upto n) c;
  (*cjx nested to the left or to the right; leaves p1 \<dots> or cq j (Su Zu)*)
  fun conjunctions left changing n =
    let
      fun leaf j = if changing then \<^Const>\<open>cq\<close> $ HOLogic.mk_nat j $ un 1 else ifree (numbered "p" j);
      fun cj x y = \<^Const>\<open>cjx\<close> $ x $ y;
    in
      if left then fold (fn j => fn t => cj t (leaf j)) (2 upto n + 1) (leaf 1)
      else fold_rev (fn j => fn t => cj (leaf j) t) (1 upto n) (leaf (n + 1))
    end;
  (*mults kK (mults kK a1 (ones kK)) (mults kK (mults kK a2 (ones kK)) \<dots> c)*)
  fun copies n =
    let
      fun m x y = \<^Const>\<open>mults\<close> $ kK $ x $ y;
      fun level j =
        if j > n then c else m (m (ifree (numbered "a" j)) (\<^Const>\<open>ones\<close> $ kK)) (level (j + 1));
    in level 1 end;
  (*cif b (a balanced tree of bnone with n leaves) d*)
  fun big_argument n =
    let
      fun range lo hi =
        if lo = hi then ifree (numbered "x" lo)
        else let val mid = (lo + hi) div 2 in \<^Const>\<open>bnone\<close> $ range lo mid $ range (mid + 1) hi end;
    in \<^Const>\<open>cif\<close> $ b $ range 1 n $ d end;
in

val _ = against "ghy with two hypotheses" (ctx ["ghy_rule"]) (ctx ["ghy_rule"])
  (at_ru o hypotheses) [1, 2, 4, 8] false;
val _ = against "cjx_A, cjx_B nested to the left: as cjx_B" (ctx ["cjx_A_B"]) (ctx ["cjx_B_alone"])
  (at_ru o conjunctions true false) [1, 2, 4, 8] false;
val _ = against "cjx_A, cjx_B nested to the right: as cjx_B" (ctx ["cjx_A_B"])
  (ctx ["cjx_B_alone"]) (at_ru o conjunctions false false) [1, 2, 4, 8] false;
val _ = against "cjx_A, cjx_B nested to the left, every leaf changing: as cjx_B"
  (ctx ["cjx_A_B", "cq_steps"]) (ctx ["cjx_B_alone", "cq_steps"])
  (at_ru o conjunctions true true) [1, 2, 4, 6] true;
val _ = against "cjx_A, cjx_B nested to the right, every leaf changing: as cjx_B"
  (ctx ["cjx_A_B", "cq_steps"]) (ctx ["cjx_B_alone", "cq_steps"])
  (at_ru o conjunctions false true) [1, 2, 4, 6] true;
val _ = against "M with the unit at every level" (ctx ["copy_M"]) (ctx ["copy_M"])
  (at_eqs o copies) [1, 2, 4, 8] true;
val _ = against "M and M_K: as M_K" (ctx ["copy_M", "copy_MK"]) (ctx ["MK_alone"])
  (at_eqs o copies) [1, 2, 4, 8] true;
val _ = against "M and M_K': as M_K'" (ctx ["copy_M", "copy_MKp"]) (ctx ["MKp_alone"])
  (at_eqs o copies) [1, 2, 4, 8] true;
val _ = against "M and N_K: as N_K" (ctx ["copy_M", "copy_NK"]) (ctx ["NK_alone"])
  (at_eqs o copies) [1, 2, 4, 8] false;
val _ = against "cif with rules at ru1 and ru2, a big argument without rules: as the rule at ru2"
  (ctx ["cif_ru1_ru2"]) (ctx ["cif_ru2_alone"]) (at_ru o big_argument) [4, 16, 64] false;

(*with N_K, more specific, the first factor is frozen at every level: nothing changes*)
val _ =
  probe "M and N_K: the first factor frozen at every level" (ctx ["copy_M", "copy_NK"])
    (at_eqs (copies 2)) (SOME (at_eqs (copies 2))) [];

(*rule sets that loop end at the repeated term*)
val shallow = Config.put Raw_Simplifier.simp_depth_limit 4;
val _ = probe "cjx_SC, conditions rewriting each other" (shallow (ctx ["loop_sc"]))
  \<^term>\<open>ru kK (cjx (atm 501) (atm 502)) z\<close> (SOME \<^term>\<open>ru kK (cjx (atm 503) (atm 504)) z\<close>) [];
val _ = probe "cjx_SC with a condition that reads x" (shallow (ctx ["loop_sc_condition"]))
  \<^term>\<open>ru kK (cjx (atm 501) (atm 502)) z\<close> (SOME \<^term>\<open>ru kK (cjx (atm 503) (atm 504)) z\<close>) [];
val _ = probe "cjx_SC with rewrites of period three, inside a rule that reads its argument"
  (shallow (ctx ["loop_sc_period3"]))
  \<^term>\<open>ru kK (gg (cjx (atm 541) (atm 542))) z\<close>
  (SOME \<^term>\<open>ru kK (gg (cjx (atm 543) (atm 544))) z\<close>) [];
val _ = probe "a hypothesis about the argument's own value" (ctx ["loop_own_value"])
  \<^term>\<open>ru kK (kh (atm 511)) z\<close> (SOME \<^term>\<open>ru kK (kh (atm 512)) z\<close>) [];

(*pairs whose rules give hypotheses: as the chosen rule alone*)
fun spine head d inner =
  fold (fn k => fn t => head $ Free ("x" ^ string_of_int k, \<^Type>\<open>int\<close>) $ t) (1 upto d) inner;
fun unary head d inner = funpow d (fn t => head $ t) inner;
val _ = against "cvq_A, cvq_B: as cvq_B, declared last" (ctx ["cvq_A_B"]) (ctx ["cvq_B_alone"])
  (fn d => at_ru (spine \<^Const>\<open>cvq\<close> d (atm 811))) [4, 8, 16] true;
val _ = against "cvq_A, cvq_B, cvq_W (strictly covered): as cvq_B" (ctx ["cvq_A_B_W"])
  (ctx ["cvq_B_alone"]) (fn d => at_ru (spine \<^Const>\<open>cvq\<close> d (atm 811))) [4, 8, 16] true;
val _ = against "uv at ru1 and at ru: as the rule at ru, declared last" (ctx ["uv_ru1_ru"])
  (ctx ["uv_ru_alone"]) (fn d => unary \<^Const>\<open>uv\<close> d (atm 811)) [4, 8, 16] true;
val _ = against "uv at ru1, ru2, ru3: as the rule at ru3, declared last" (ctx ["uv_ru1_ru2_ru3"])
  (ctx ["uv_ru3_alone"]) (fn d => unary \<^Const>\<open>uv\<close> d (atm 813)) [4, 8, 16] true;

end
\<close>


section \<open>Two rules that give one argument different hypotheses, and the rule with both\<close>

text \<open>Of two rules that give the same argument different hypotheses, only the chosen one's
  hypothesis is available.  The rule with both hypotheses follows from the two by cases on the
  first hypothesis, for any heads and relations, when the hypotheses do not mention the
  premise's own bound variables (\<open>both_hypotheses\<close>); \<open>gh2_PQ\<close> is derived so from \<open>gh2_P\<close> and
  \<open>gh2_Q\<close>.\<close>

lemma both_hypotheses:
  assumes first: "\<And>x y y'. (P x \<Longrightarrow> R y y') \<Longrightarrow> S (f x y) (f x y')"
    and second: "\<And>x y y'. (Q x \<Longrightarrow> R y y') \<Longrightarrow> S (f x y) (f x y')"
    and both: "P x \<Longrightarrow> Q x \<Longrightarrow> R y y'"
  shows "S (f x y) (f x y')"
proof (cases "P x")
  case True
  show ?thesis by (rule second) (rule both [OF True])
next
  case False
  show ?thesis by (rule first) (simp add: False)
qed

definition gh2 :: "int \<Rightarrow> int \<Rightarrow> int" where "gh2 x y = 0"
definition gq :: "int \<Rightarrow> int" where "gq x = 0"

lemma gh2_P: "(hp x \<Longrightarrow> ru G y y') \<Longrightarrow> ru G (gh2 x y) (gh2 x y')"
  and gh2_Q: "(hq x \<Longrightarrow> ru G y y') \<Longrightarrow> ru G (gh2 x y) (gh2 x y')"
  and gq_both: "hp x \<Longrightarrow> hq x \<Longrightarrow> ru kK (gq x) (atm 622)"
  by (simp_all add: gh2_def gq_def atm_def ru_def)

lemma gh2_PQ: "(hp x \<Longrightarrow> hq x \<Longrightarrow> ru G y y') \<Longrightarrow> ru G (gh2 x y) (gh2 x y')"
  by (rule both_hypotheses [where P = hp and Q = hq and R = "ru G" and S = "ru G" and f = gh2,
    OF gh2_P gh2_Q])

bundle gh2_two = gh2_P [cong "ru G"] gh2_Q [cong "ru G"] gq_both [simp]
bundle gh2_derived = gh2_PQ [cong "ru G"] gq_both [simp]

ML \<open>
local
  open Extended_Cong_Test;
  fun ctx bs = include_bundles bs \<^context>;
  val t = \<^term>\<open>ru kK (gh2 (atm 621) (gq (atm 621))) z\<close>;
in

val _ = probe "two rules with different hypotheses: only the hypothesis of gh2_Q, declared last"
  (ctx ["gh2_two"]) t (SOME t) [];
val _ = probe "the rule with both hypotheses, derived from the two" (ctx ["gh2_derived"]) t
  (SOME \<^term>\<open>ru kK (gh2 (atm 621) (atm 622)) z\<close>) [];

end
\<close>

end
