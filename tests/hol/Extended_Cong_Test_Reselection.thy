(* A rule that changes an argument the choice reads: the node chooses again on the new term, the
   same rule starts anew from it, or the existing descent runs and a rule is chosen after it.
   Partial applications, a subscript that is a beta-redex, a head changed by the descent.  Any
   failing check fails the build. *)

theory Extended_Cong_Test_Reselection
  imports Extended_Cong_Test_Relations
begin

section \<open>The subscript simplified inside the node\<close>

text \<open>\<open>mults_Mh\<close>: M whose second factor is rewritten under a hypothesis about the first one's new
  value.  The rewrites: \<open>atm 771 \<leadsto> atm 772\<close>, \<open>atm 773 \<leadsto> atm 774\<close> under
  \<^term>\<open>atm 772 \<in> carr kK\<close>, \<open>atm 776 \<leadsto> atm 777\<close>, \<open>atm 779 \<leadsto> atm 780\<close> under
  \<^term>\<open>atm 778 \<in> carr kK\<close>.\<close>

lemma mults_Mh: "G = G' \<Longrightarrow> eqs G x x' \<Longrightarrow> (x' \<in> carr G \<Longrightarrow> eqs G y y') \<Longrightarrow>
    eqs G (mults G x y) (mults G' x' y')"
  unfolding eqs_def mults_def carr_def by (rule mod_mult_cong) simp_all

lemma m_a: "eqs kK (atm 771) (atm 772)"
  and m_b: "atm 772 \<in> carr kK \<Longrightarrow> eqs kK (atm 773) (atm 774)"
  and m_c: "eqs kK (atm 776) (atm 777)"
  and m_d: "atm 778 \<in> carr kK \<Longrightarrow> eqs kK (atm 779) (atm 780)"
  by (simp_all add: mults_def atm_def eqs_def)

bundle M_MKp = mults_M [cong "eqs G"] mults_MKp [cong "eqs kK"] m_a [simp] m_b [simp]
bundle M_NK = mults_M [cong "eqs G"] mults_NK [cong "eqs kK"] mults_unit [simp] m_c [simp]
bundle Mh = mults_Mh [cong "eqs G"] m_d [simp]
bundle MK_only = mults_MK [cong "eqs kK"] mults_unit [simp] m_c [simp]


section \<open>A rule that starts anew after the change of an argument its hypothesis names\<close>

text \<open>\<open>mults_H\<close> walks \<open>y\<close> under \<^term>\<open>pa x\<close>; \<open>kq\<close> and \<open>kq2\<close> are identities, the rule of
  \<open>kq\<close> assumes \<^term>\<open>bat 9\<close> in its argument.\<close>

definition kq :: "int \<Rightarrow> int" where "kq x = x"
definition kq2 :: "int \<Rightarrow> int" where "kq2 x = x"

lemma mults_H: "eqs kK x x' \<Longrightarrow> (pa x \<Longrightarrow> eqs kK y y') \<Longrightarrow>
    eqs kK (mults kK x y) (mults kK x' y')"
  unfolding eqs_def mults_def by (rule mod_mult_cong) (simp_all add: pa_def)

lemma kq_rule: "(bat 9 \<Longrightarrow> eqs kK x x') \<Longrightarrow> eqs kK (kq x) (kq x')"
  and kq_step: "kq x = x"
  and kq2_rule: "eqs kK x x' \<Longrightarrow> eqs kK (kq2 x) (kq2 x')"
  and kq2_step: "kq2 x = x"
  by (simp_all add: kq_def kq2_def bat_def)

bundle mults_H_in_kq = mults_H [cong "eqs kK"] q4a5_a [simp] q4a5_b [simp]
  kq_rule [cong "eqs kK"] kq_step [simp]
bundle mults_H_in_kq2 = mults_H [cong "eqs kK"] q4a5_a [simp] q4a5_b [simp]
  kq2_rule [cong "eqs kK"] kq2_step [simp]


section \<open>A partial application\<close>

text \<open>A head with a rule concluding \<open>\<equiv>\<close> that reads only its second argument; a partial
  application of it is a node of the existing descent.\<close>

definition pq :: "int \<Rightarrow> int \<Rightarrow> int" where "pq x y = 0"

lemma pq_r: "eqs kK x x' \<Longrightarrow> pq x (atm 889) = pq x' (atm 889)"
  by (simp add: pq_def)

bundle pq_rule = pq_r [cong "eqs kK"]


section \<open>A rule whose own change of the subscript leaves no rule; a changed head\<close>

text \<open>\<open>fr2_R\<close> walks the subscript first; once it is \<^term>\<open>kK\<close>, \<open>fr2_R\<close>, whose relation is
  written \<open>eqs (fst p)\<close>, no longer matches, and the existing descent runs.  \<open>fr2_ord\<close> is an
  ordinary rule of the head that freezes the second argument; \<open>fr2_kK\<close> rewrites the partial
  application, so that the head changes.\<close>

definition fr2 :: "mstr \<Rightarrow> int \<Rightarrow> int" where "fr2 G y = 0"
definition fr3 :: "int \<Rightarrow> int" where "fr3 y = 0"
definition pk2 :: "int \<Rightarrow> int \<Rightarrow> int" where "pk2 x w = 0"
definition wrap :: "int \<Rightarrow> int" where "wrap x = 0"

lemma fr2_R: "eqs (fst p) y y' \<Longrightarrow> fst p = G' \<Longrightarrow> eqs (fst p) (fr2 (fst p) y) (fr2 G' y')"
  and fr2_ord: "G = G' \<Longrightarrow> fr2 G y = fr2 G' y"
  and pk2_r: "eqs kK x x' \<Longrightarrow> eqs kK (pk2 x w) (pk2 x' w)"
  and fr2_a: "eqs kK (atm 886) (atm 887)"
  and pk2_b: "atm 883 = atm 884"
  by (simp_all add: fr2_def pk2_def atm_def eqs_def)

lemma fr2_kK: "fr2 kK = fr3"
  by (rule ext) (simp add: fr2_def fr3_def)

lemma wrap_r: "eqs kK x x' \<Longrightarrow> eqs kK (wrap x) (wrap x')"
  and wrap_step: "wrap x = fr2 kK x"
  by (simp_all add: wrap_def fr2_def)

bundle fr2_R_alone = fr2_R [cong "eqs (fst p)"] fr2_a [simp]
bundle fr2_R_ordinary = fr2_R [cong "eqs (fst p)"] fr2_ord [cong] fr2_a [simp]
bundle fr2_head = fr2_R [cong "eqs (fst p)"] fr2_ord [cong] fr2_kK [simp] pk2_r [cong "eqs kK"]
  pk2_b [simp]

text \<open>The node \<^term>\<open>fr2 kK y\<close> arrives as the right side of the step of \<open>wrap\<close>, \<open>y\<close> with the
  mark of a rule that froze an argument at \<open>eqs kK\<close>; nothing is chosen there; the existing
  descent (the ordinary rule freezes \<open>y\<close>) and the simp rule for the partial application change
  the head.\<close>

bundle fr2_head_none_chosen = wrap_r [cong "eqs kK"] wrap_step [simp] fr2_ord [cong]
  fr2_kK [simp] pk2_r [cong "eqs kK"] pk2_b [simp]


section \<open>The checks\<close>

ML \<open>
local
  open Extended_Cong_Test;
  val ctxt0 = \<^context>;
  fun ctx bs = include_bundles bs ctxt0;
  fun atm i = \<^Const>\<open>atm\<close> $ HOLogic.mk_number \<^Type>\<open>nat\<close> i;
  val z = Free ("z", \<^Type>\<open>int\<close>);
in

(*a new choice after the node's own change of the subscript*)
val _ = probe "M, M_K' at mults (fst (K, H)) a b: as at mults K a b" (ctx ["M_MKp"])
  \<^term>\<open>eqs kK (mults (fst (kK, hH)) (atm 771) (atm 773)) z\<close>
  (SOME \<^term>\<open>eqs kK (mults kK (atm 772) (atm 774)) z\<close>) [at_least "reselections" 1];
val _ = probe "M, M_K' at mults K a b" (ctx ["M_MKp"])
  \<^term>\<open>eqs kK (mults kK (atm 771) (atm 773)) z\<close>
  (SOME \<^term>\<open>eqs kK (mults kK (atm 772) (atm 774)) z\<close>) [];
val _ = probe "M, N_K: x not entered" (ctx ["M_NK"])
  \<^term>\<open>eqs kK (mults (fst (kK, hH)) (mults kK (atm 775) (ones kK)) (atm 776)) z\<close>
  (SOME \<^term>\<open>eqs kK (mults kK (mults kK (atm 775) (ones kK)) (atm 777)) z\<close>) [];
val _ = probe "Mh alone: started anew after the subscript changed" (ctx ["Mh"])
  \<^term>\<open>eqs kK (mults (fst (kK, hH)) (atm 778) (atm 779)) z\<close>
  (SOME \<^term>\<open>eqs kK (mults kK (atm 778) (atm 780)) z\<close>) [];
val _ = probe "only M_K: a new choice after the existing descent" (ctx ["MK_only"])
  \<^term>\<open>eqs kK (mults (fst (kK, hH)) (mults kK (atm 775) (ones kK)) (atm 776)) z\<close>
  (SOME \<^term>\<open>eqs kK (mults kK (atm 775) (atm 777)) z\<close>) [at_least "reselections" 1];

(*a read argument whose only change is a beta reduction: a new choice is made*)
val t_beta =
  \<^Const>\<open>eqs\<close> $ \<^Const>\<open>kK\<close> $
    (\<^Const>\<open>mults\<close> $ (Abs ("u", \<^Type>\<open>mstr\<close>, Bound 0) $ \<^Const>\<open>kK\<close>) $ atm 775 $ atm 776) $ z;
val _ = probe "only M_K, the subscript a beta-redex" (ctx ["MK_only"]) t_beta
  (SOME \<^term>\<open>eqs kK (mults kK (atm 775) (atm 777)) z\<close>) [];

(*x is in the restart_reads of mults_H, so the rule starts anew after x's change and walks y
  once, under pa of x's new value, with and without kq's hypothesis; the step out of the
  hypothesis gives a recorded skip, not a difference visit; two applications of mults_H, one
  each of the relation's own rule and of kq's rule*)
val _ = probe "mults_H inside kq's hypothesis, then moved out" (ctx ["mults_H_in_kq"])
  \<^term>\<open>eqs kK (kq (mults kK (atm 51) (atm 53))) z\<close>
  (SOME \<^term>\<open>eqs kK (mults kK (atm 52) (atm 54)) z\<close>)
  [eq_to "differences" 0, at_least "recorded_skips" 1, eq_to "applications" 4,
   eq_to "restarts" 1, eq_to "weakened_marks" 0];
val _ = probe "mults_H inside kq2, without a hypothesis: skipped in the same set"
  (ctx ["mults_H_in_kq2"])
  \<^term>\<open>eqs kK (kq2 (mults kK (atm 51) (atm 53))) z\<close>
  (SOME \<^term>\<open>eqs kK (mults kK (atm 52) (atm 54)) z\<close>)
  [eq_to "differences" 0, eq_to "applications" 4, eq_to "restarts" 1,
   eq_to "weakened_marks" 0];

(*a partial application of a head whose rule concluding \<equiv> reads a later argument*)
val _ = probe "the partial application pq (n + 0): no exception" (ctx ["pq_rule"])
  \<^term>\<open>pq (n + 0) (atm 5)\<close> (SOME \<^term>\<open>pq n (atm 5)\<close>) [];

(*the rule's own change of the subscript gives a new choice with no rule; the walk order enters
  the subscript first, the application stops, and the existing descent runs: atm 886 stays, as
  simp gives at fr2 kK (atm 886)*)
val tR = \<^term>\<open>eqs kK (fr2 (fst (kK, hH)) (atm 886)) z\<close>;
val eR = SOME \<^term>\<open>eqs kK (fr2 kK (atm 886)) z\<close>;
val _ = probe "fr2_R alone: stopped, then the existing descent" (ctx ["fr2_R_alone"]) tR eR
  [at_least "reselections" 1];
val _ = probe "fr2_R with an ordinary rule on the head" (ctx ["fr2_R_ordinary"]) tR eR
  [at_least "reselections" 1];
val _ = probe "simp started at fr2 kK (atm 886)" (ctx ["fr2_R_alone"])
  \<^term>\<open>eqs kK (fr2 kK (atm 886)) z\<close> (SOME \<^term>\<open>eqs kK (fr2 kK (atm 886)) z\<close>) [];

(*a head changed by the existing descent, the result not holding at \<equiv>: the node is visited
  again, and the argument that pk2's rule froze at eqs is simplified at \<equiv>*)
val _ = probe "a changed head, the result not holding at \<equiv>: visited again" (ctx ["fr2_head"])
  \<^term>\<open>eqs kK (fr2 (fst (kK, hH)) (pk2 (atm 882) (atm 883))) z\<close>
  (SOME \<^term>\<open>eqs kK (fr3 (pk2 (atm 882) (atm 884))) z\<close>) [];
val _ = probe "nothing chosen, a changed head, the result not holding at \<equiv>"
  (ctx ["fr2_head_none_chosen"]) \<^term>\<open>eqs kK (wrap (pk2 (atm 882) (atm 883))) z\<close>
  (SOME \<^term>\<open>eqs kK (fr3 (pk2 (atm 882) (atm 884))) z\<close>) [at_least "reselections" 1];

end
\<close>

end
