(* Marks of simplified subterms that a step moves: a part simplified where nothing is assumed,
   moved into a frozen argument under a hypothesis and taken out there, is simplified again under
   the hypothesis; a mark made under the hypothesis it enters is kept; an ordinary weak rule whose
   post-processing changes the head; the body of an abstraction after a beta step whose argument
   is not a bound variable; a node whose rule used the position's own relation, proved under a
   hypothesis, moved out of it.  Any failing check fails the build. *)

theory Extended_Cong_Test_Marks_Moved
  imports Extended_Cong_Test_Freezing
begin

section \<open>Heads\<close>

definition zhh :: "bool \<Rightarrow> int \<Rightarrow> int" where "zhh c y = 0"
definition zwr :: "int \<Rightarrow> bool \<Rightarrow> int" where "zwr x b = 0"
definition zcfu :: "bool \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int" where "zcfu b x y = 0"
definition zpf :: "int \<Rightarrow> int \<Rightarrow> int" where "zpf x y = 0"
definition zqq :: "bool \<Rightarrow> int" where "zqq c = 0"
definition zwf :: "int \<Rightarrow> int \<Rightarrow> int" where "zwf x y = 0"
definition zh3 :: "bool \<Rightarrow> bool \<Rightarrow> int \<Rightarrow> int" where "zh3 c q e = 0"
definition zwr3 :: "(int \<Rightarrow> int) \<Rightarrow> int \<Rightarrow> bool \<Rightarrow> int"
  where "zwr3 f x b = zcfu b (f x) (atm 911)"
definition zh5 :: "int \<Rightarrow> int \<Rightarrow> int" where "zh5 x y = 0"
definition zph :: "int \<Rightarrow> bool \<Rightarrow> int" where "zph x b = 0"
definition zpg :: "bool \<Rightarrow> int" where "zpg b = 0"
definition zgs :: "bool \<Rightarrow> mstr" where "zgs b = kK"
definition zwr9 :: "bool \<Rightarrow> bool \<Rightarrow> int" where "zwr9 x b = 0"
definition zwr10 :: "bool \<Rightarrow> bool \<Rightarrow> int" where "zwr10 x b = 0"
definition zkq :: "int \<Rightarrow> int \<Rightarrow> int" where "zkq x y = 0"
definition zkq2 :: "int \<Rightarrow> int \<Rightarrow> int" where "zkq2 x y = 0"
definition zwq3 :: "int \<Rightarrow> int \<Rightarrow> int" where "zwq3 x y = 0"
definition zlet :: "mstr \<times> mstr \<Rightarrow> (mstr \<times> mstr \<Rightarrow> int) \<Rightarrow> int" where "zlet s f = f s"
definition zlet2 :: "int \<Rightarrow> (int \<Rightarrow> bool) \<Rightarrow> bool" where "zlet2 s f = f s"
definition zg :: "mstr \<Rightarrow> bool \<Rightarrow> int" where "zg G q = 0"


section \<open>Rules\<close>

text \<open>\<open>zcfu_C\<close> assumes its first argument in its second; \<open>zpf_F\<close> freezes the first argument of
  \<open>zpf\<close>, \<open>zpf_N\<close> enters it; \<open>zwf_weak\<close> is an ordinary rule that freezes it; \<open>zph_weak\<close>
  freezes the second argument of \<open>zph\<close>, and \<open>zph_pg\<close> rewrites the partial application, so
  that the post-processing after \<open>zph_weak\<close> changes the head.\<close>

lemma zhh_H: "c = c' \<Longrightarrow> eqs kK y y' \<Longrightarrow> eqs kK (zhh c y) (zhh c' y')"
  and zwr_W: "eqs kK x x' \<Longrightarrow> eqs kK (zwr x b) (zwr x' b)"
  and zcfu_C: "b = b' \<Longrightarrow> (b' \<Longrightarrow> eqs kK x x') \<Longrightarrow> eqs kK (zcfu b x y) (zcfu b' x' y)"
  and zpf_F: "eqs kK y y' \<Longrightarrow> eqs kK (zpf x y) (zpf x y')"
  and zpf_N: "eqs kK x x' \<Longrightarrow> eqs kK y y' \<Longrightarrow> eqs kK (zpf x y) (zpf x' y')"
  and zh3_H: "c = c' \<Longrightarrow> eqs kK (zh3 c q e) (zh3 c' q e)"
  and zh5_H: "eqs kK x x' \<Longrightarrow> eqs kK y y' \<Longrightarrow> eqs kK (zh5 x y) (zh5 x' y')"
  and zkq_K: "(hq x \<Longrightarrow> eqs kK y y') \<Longrightarrow> eqs kK (zkq x y) (zkq x y')"
  and zkq2_K: "(hq x \<Longrightarrow> eqs kK y y') \<Longrightarrow> eqs kK (zkq2 x y) (zkq2 x y')"
  and zwq3_W: "eqs kK y y' \<Longrightarrow> eqs kK (zwq3 x y) (zwq3 x y')"
  by (simp_all add: zhh_def zwr_def zcfu_def zpf_def zh3_def zh5_def zkq_def zkq2_def zwq3_def
    eqs_def)

text \<open>The first argument of \<open>zwr9\<close> and \<open>zwr10\<close> is a truth value.\<close>

lemma zwr10_W: "b = b' \<Longrightarrow> eqs kK (zwr10 x b) (zwr10 x b')"
  by (simp add: zwr10_def eqs_def)

lemma zwf_weak: "y = y' \<Longrightarrow> zwf x y = zwf x y'"
  and zph_weak: "x = x' \<Longrightarrow> zph x b = zph x' b"
  by simp_all

lemma zph_pg: "zph (atm 961) = zpg"
  by (rule ext) (simp add: zph_def zpg_def)

lemma zwr_move: "zwr x b = zcfu b (zpf x (atm 910)) (atm 911)"
  and zpf_open: "zpf (zhh c v) w = zqq c"
  and zwr_move3: "zwr x b = zcfu b (zwf x (atm 910)) (atm 911)"
  and zwf_open: "zwf (zhh c v) w = zqq c"
  and zpf_whole: "zpf x y = zob x"
  and zpf5_open: "zpf (zh5 u v) w = zsw u"
  and zkq_kq2: "zkq x y = zkq2 x y"
  and zwq3_kq2: "zwq3 x y = zkq2 x y"
  and zsw_a: "eqs kK (atm 940) (atm 941)"
  by (simp_all add: zwr_def zcfu_def zpf_def zqq_def zwf_def zob_def zsw_def zkq_def zkq2_def
    zwq3_def atm_def eqs_def)

lemma zwr9_move: "zwr9 x b = zcfu b (zph (zidf (atm 961)) x) (atm 911)"
  and zwr10_move: "zwr10 x b = zcfu b (zph (zidf (atm 961)) x) (atm 911)"
  by (simp_all add: zwr9_def zwr10_def zcfu_def)


section \<open>Bundles: the rules of one check\<close>

bundle frozen_under_hyp = zhh_H [cong "eqs kK"] zwr_W [cong "eqs kK"] zcfu_C [cong "eqs kK"]
  zpf_F [cong "eqs kK"] zwr_move [simp] zpf_open [simp]
bundle entered_under_hyp = zhh_H [cong "eqs kK"] zwr_W [cong "eqs kK"] zcfu_C [cong "eqs kK"]
  zpf_N [cong "eqs kK"] zwr_move [simp] zpf_open [simp]
bundle weak_under_hyp = zhh_H [cong "eqs kK"] zwr_W [cong "eqs kK"] zcfu_C [cong "eqs kK"]
  zwf_weak [cong] zwr_move3 [simp] zwf_open [simp]
bundle partial_app_under_hyp = zh3_H [cong "eqs kK"] zcfu_C [cong "eqs kK"] zwr3_def [simp]
bundle frozen_whole_under_hyp = zhh_H [cong "eqs kK"] zwr_W [cong "eqs kK"]
  zcfu_C [cong "eqs kK"] zpf_F [cong "eqs kK"] zwr_move [simp] zpf_whole [simp]
bundle recorded_part_under_hyp = zh5_H [cong "eqs kK"] zwr_W [cong "eqs kK"]
  zcfu_C [cong "eqs kK"] zpf_F [cong "eqs kK"] zsw_S [cong "eqs kK"] zwr_move [simp]
  zpf5_open [simp]
bundle weak_head_change = zcfu_C [cong "eqs kK"] zph_weak [cong] zwr9_move [simp] zph_pg [simp]
  zidf_id [simp]
bundle weak_head_change_unvisited = zcfu_C [cong "eqs kK"] zph_weak [cong]
  zwr10_W [cong "eqs kK"] zwr10_move [simp] zph_pg [simp] zidf_id [simp]
bundle zkq_move = zmu_Mf [cong "eqs G"] zkq_K [cong "eqs kK"] zkq2_K [cong "eqs kK"]
  zkq_kq2 [simp]
bundle zkq_still = zmu_Mf [cong "eqs G"] zkq_K [cong "eqs kK"] zkq2_K [cong "eqs kK"]
bundle zwq3_move = zmu_Mf [cong "eqs G"] zkq_K [cong "eqs kK"] zkq2_K [cong "eqs kK"]
  zwq3_W [cong "eqs kK"] zwq3_kq2 [simp]
bundle zwq3_still = zmu_Mf [cong "eqs G"] zkq_K [cong "eqs kK"] zkq2_K [cong "eqs kK"]
  zwq3_W [cong "eqs kK"]
bundle zlet_beta = zlet_def [simp]
bundle zlet2_beta = zlet2_def [simp] zsw_S [cong "eqs kK"] zsw_a [simp]
bundle one_point = zsw_S [cong "eqs kK"] zsw_a [simp]


section \<open>A part simplified outside a hypothesis, moved under it\<close>

text \<open>\<^term>\<open>zhh (bat 801) (atm 903)\<close> is simplified at \<open>eqs kK\<close> where nothing is assumed; \<open>zwr_move\<close>
  puts it into the argument of \<open>zpf\<close> that \<open>zpf_F\<close> freezes, inside the premise of \<open>zcfu_C\<close> that
  assumes \<^term>\<open>bat 801\<close>; \<open>zpf_open\<close> then takes \<^term>\<open>bat 801\<close> out of it to a position of
  \<open>\<equiv>\<close>, where the assumed \<^term>\<open>bat 801\<close> rewrites it to \<open>True\<close>.\<close>

ML \<open>
local
  open Extended_Cong_Test;
  val ctxt0 = \<^context>;
  fun ctx bs = include_bundles bs ctxt0;
  fun probe_by conv idempotent name ctxt t e =
    gen_probe {conv = conv, idempotent = idempotent} name ctxt t (SOME e) NONE;
  val x1_in = \<^term>\<open>eqs kK (zwr (zhh (bat 801) (atm 903)) (bat 801)) z\<close>;
  val x1_out = \<^term>\<open>eqs kK (zcfu (bat 801) (zqq True) (atm 911)) z\<close>;
  val x4_out =
    \<^term>\<open>eqs kK (zcfu (bat 801) (zh3 True (eqs kK (atm 921) (atm 922)) (atm 930)) (atm 911)) z\<close>;
  fun tree 0 = \<^term>\<open>atm 950\<close>
    | tree d = \<^Const>\<open>zmu\<close> $ \<^Const>\<open>kK\<close> $ tree (d - 1) $ \<^term>\<open>atm 951\<close>;
  fun at_kK t = \<^Const>\<open>eqs\<close> $ \<^Const>\<open>kK\<close> $ t $ Free ("z", \<^Type>\<open>int\<close>);
  fun kq head t = head $ \<^term>\<open>atm 970\<close> $ t;
  fun visits ctxt t = counter (#3 (rewrite ctxt t)) "visits";
in

val _ = probe "simplified outside the hypothesis, moved into a frozen argument under it, then \
  \taken apart" (ctx ["frozen_under_hyp"]) x1_in (SOME x1_out) [];
val _ = probe "the same, the argument frozen by an ordinary weak cong rule"
  (ctx ["weak_under_hyp"]) x1_in (SOME x1_out) [];
val _ = probe "a partial application simplified outside the hypothesis, applied under it"
  (ctx ["partial_app_under_hyp"])
  \<^term>\<open>eqs kK (zwr3 (zh3 (bat 801) (eqs kK (atm 921) (atm 922))) (atm 930) (bat 801)) z\<close>
  (SOME x4_out) [];
(*the same where something is assumed already: the conclusion of a meta-implication, by the three
  modes that use the premise*)
val _ = probe_by Simplifier.asm_full_rewrite true
  "the same in the conclusion of an implication (asm_full_rewrite)" (ctx ["frozen_under_hyp"])
  \<^prop>\<open>bat 801 \<Longrightarrow> eqs kK (zwr (zhh (bat 802) (atm 903)) (bat 802)) z\<close>
  \<^prop>\<open>bat 801 \<Longrightarrow> eqs kK (zcfu (bat 802) (zqq True) (atm 911)) z\<close> [];
val _ = probe_by Simplifier.asm_rewrite true
  "the same with asm_rewrite (the premise used, not simplified)" (ctx ["frozen_under_hyp"])
  \<^prop>\<open>bat 801 \<Longrightarrow> eqs kK (zwr (zhh (bat 802) (atm 903)) (bat 802)) z\<close>
  \<^prop>\<open>bat 801 \<Longrightarrow> eqs kK (zcfu (bat 802) (zqq True) (atm 911)) z\<close> [];
val _ = probe_by Simplifier.asm_lr_rewrite true
  "the same with asm_lr_rewrite (the premise simplified, then used)" (ctx ["frozen_under_hyp"])
  \<^prop>\<open>bat 801 \<Longrightarrow> eqs kK (zwr (zhh (bat 802) (atm 903)) (bat 802)) z\<close>
  \<^prop>\<open>bat 801 \<Longrightarrow> eqs kK (zcfu (bat 802) (zqq True) (atm 911)) z\<close> [];

val _ = probe "the term after zwr_move, from scratch" (ctx ["frozen_under_hyp"])
  \<^term>\<open>eqs kK (zcfu (bat 801) (zpf (zhh (bat 801) (atm 903)) (atm 910)) (atm 911)) z\<close>
  (SOME x1_out) [];
val _ = probe "the same, zpf_N enters the argument" (ctx ["entered_under_hyp"]) x1_in
  (SOME x1_out) [];
val _ = probe "the term after zwr_move3, from scratch" (ctx ["weak_under_hyp"])
  \<^term>\<open>eqs kK (zcfu (bat 801) (zwf (zhh (bat 801) (atm 903)) (atm 910)) (atm 911)) z\<close>
  (SOME x1_out) [];
val _ = probe "the term after zwr3_def, from scratch" (ctx ["partial_app_under_hyp"])
  \<^term>\<open>eqs kK (zcfu (bat 801) (zh3 (bat 801) (eqs kK (atm 921) (atm 922)) (atm 930))
    (atm 911)) z\<close> (SOME x4_out) [];
val _ = probe "the frozen argument moved whole to a position of \<equiv>"
  (ctx ["frozen_whole_under_hyp"]) x1_in
  (SOME \<^term>\<open>eqs kK (zcfu (bat 801) (zob (zhh True (atm 903))) (atm 911)) z\<close>) [];
val _ = probe "the part taken out has a recorded mark" (ctx ["recorded_part_under_hyp"])
  \<^term>\<open>eqs kK (zwr (zh5 (atm 940) (atm 903)) (eqs kK (atm 940) (atm 941))) z\<close>
  (SOME \<^term>\<open>eqs kK (zcfu (eqs kK (atm 940) (atm 941)) (zsw (atm 941)) (atm 911)) z\<close>) [];

(*a mark made under the hypothesis entered is kept: the tree under it is visited once, so a larger
  tree costs the moved term as many more visits as it costs the term that does not move*)
fun kept name moved still term =
  let
    val (m6, m12) = (visits (ctx [moved]) (term 6), visits (ctx [moved]) (term 12));
    val (s6, s12) = (visits (ctx [still]) (term 6), visits (ctx [still]) (term 12));
  in
    check name (m12 - m6 = s12 - s6) (fn () =>
      "visits at 6 and 12 levels: moved " ^ string_of_int m6 ^ ", " ^ string_of_int m12 ^
      "; not moved " ^ string_of_int s6 ^ ", " ^ string_of_int s12)
  end;
val _ = kept "entered under the hypothesis it was made under: not visited again" "zkq_move"
  "zkq_still" (fn d => at_kK (kq \<^Const>\<open>zkq\<close> (tree d)));
val _ = probe "the result of the last at 6 levels" (ctx ["zkq_move"])
  (at_kK (kq \<^Const>\<open>zkq\<close> (tree 6))) (SOME (at_kK (kq \<^Const>\<open>zkq2\<close> (tree 6))))
  [at_least "recorded_skips" 1];
val _ = kept "a node made outside, its argument made under the hypothesis entered: the node is \
  \visited again, the argument is not" "zwq3_move" "zwq3_still"
  (fn d => at_kK (kq \<^Const>\<open>zwq3\<close> (kq \<^Const>\<open>zkq\<close> (tree d))));
val _ = probe "the result of the last at 6 levels" (ctx ["zwq3_move"])
  (at_kK (kq \<^Const>\<open>zwq3\<close> (kq \<^Const>\<open>zkq\<close> (tree 6))))
  (SOME (at_kK (kq \<^Const>\<open>zkq2\<close> (kq \<^Const>\<open>zkq\<close> (tree 6))))) [at_least "recorded_skips" 1];

(*the frozen argument of zph_weak has a mark made outside the hypothesis; after the head changes,
  the node is run again unless the marks of its arguments hold at \<equiv>.  From scratch, the ordinary
  rule leaves the argument it froze, and a second call finds it*)
val _ = probe "an ordinary weak cong rule whose post-processing changes the head, the frozen \
  \argument marked outside the hypothesis" (ctx ["weak_head_change"])
  \<^term>\<open>eqs kK (zwr9 (eqs (zgs (bat 801)) (atm 921) (atm 922)) (bat 801)) z\<close>
  (SOME \<^term>\<open>eqs kK (zcfu (bat 801) (zpg (eqs (zgs True) (atm 921) (atm 922))) (atm 911)) z\<close>)
  [];
val _ = probe_by Simplifier.rewrite false "the term after zwr9_move, from scratch"
  (ctx ["weak_head_change"])
  \<^term>\<open>eqs kK (zcfu (bat 801) (zph (zidf (atm 961)) (eqs (zgs (bat 801)) (atm 921) (atm 922)))
    (atm 911)) z\<close>
  \<^term>\<open>eqs kK (zcfu (bat 801) (zpg (eqs (zgs (bat 801)) (atm 921) (atm 922))) (atm 911)) z\<close> [];
(*the same node arriving with an argument that was never visited (zwr10_W freezes it): the
  frozen argument of zph_weak is visited after the head changes*)
val _ = probe "the same, the frozen argument never visited before"
  (ctx ["weak_head_change_unvisited"])
  \<^term>\<open>eqs kK (zwr10 (eqs (zgs (bat 801)) (atm 921) (atm 922)) (bat 801)) z\<close>
  (SOME \<^term>\<open>eqs kK (zcfu (bat 801) (zpg (eqs (zgs True) (atm 921) (atm 922))) (atm 911)) z\<close>)
  [];

end
\<close>


section \<open>The mark of a body after a beta step\<close>

ML \<open>
local
  open Extended_Cong_Test;
  val ctxt0 = \<^context>;
  fun ctx bs = include_bundles bs ctxt0;
  val x8_out = \<^term>\<open>eqs kK (zsw (atm 941)) (atm 903)\<close>;
in

(*the body has a recorded mark (it contains a statement of eqs kK); beta puts (kK, hH) for the
  bound variable, which makes fst (kK, hH) a redex*)
val _ = probe "zlet s f = f s, the body of f has a recorded mark" (ctx ["zlet_beta"])
  \<^term>\<open>eqs kK (zlet (kK, hH) (\<lambda>x. zg (fst x) (eqs kK (atm 921) (atm 922)))) z\<close>
  (SOME \<^term>\<open>eqs kK (zg kK (eqs kK (atm 921) (atm 922))) z\<close>) [];
(*the bound variable is at a position of eqs kK in the body; beta puts atm 940 there, which a rule
  of eqs kK rewrites*)
val _ = probe "zlet2 s f = f s, the bound variable at a position of eqs kK" (ctx ["zlet2_beta"])
  \<^term>\<open>zlet2 (atm 940) (\<lambda>x. eqs kK (zsw x) (atm 903))\<close> (SOME x8_out) [];
val _ = probe "the one-point rule for the existential quantifier" (ctx ["one_point"])
  \<^term>\<open>\<exists>x. x = atm 940 \<and> eqs kK (zsw x) (atm 903)\<close> (SOME x8_out) [];
val _ = probe "the one-point rule, the redex made by beta at \<equiv>" (ctx ["one_point"])
  \<^term>\<open>\<exists>x. x = (kK, hH) \<and> eqs (fst x) (atm 921) (atm 922)\<close>
  (SOME \<^term>\<open>eqs kK (atm 921) (atm 922)\<close>) [];
val _ = probe "the term after the beta step of zlet, from scratch" (ctx ["zlet_beta"])
  \<^term>\<open>eqs kK (zg (fst (kK, hH)) (eqs kK (atm 921) (atm 922))) z\<close>
  (SOME \<^term>\<open>eqs kK (zg kK (eqs kK (atm 921) (atm 922))) z\<close>) [];
val _ = probe "the body has no recorded mark" (ctx ["zlet_beta"])
  \<^term>\<open>eqs kK (zlet (kK, hH) (\<lambda>x. zg (fst x) (bat 801))) z\<close>
  (SOME \<^term>\<open>eqs kK (zg kK (bat 801)) z\<close>) [];
val _ = probe "the term after the beta step of zlet2, from scratch" (ctx ["zlet2_beta"])
  \<^term>\<open>eqs kK (zsw (atm 940)) (atm 903)\<close> (SOME x8_out) [];
val _ = probe "the term after the one-point step, from scratch" (ctx ["one_point"])
  \<^term>\<open>eqs kK (zsw (atm 940)) (atm 903)\<close> (SOME x8_out) [];
val _ = probe "the one-point rule for the universal quantifier" (ctx ["one_point"])
  \<^term>\<open>\<forall>x. x = atm 940 \<longrightarrow> eqs kK (zsw x) (atm 903)\<close> (SOME x8_out) [];

end
\<close>


section \<open>A rule chosen with the position's own relation, moved out of a hypothesis\<close>

text \<open>The reflexivity of \<open>eqc G\<close> has the condition \<^term>\<open>mmon G\<close>, which holds for
  \<^term>\<open>hH\<close> but is proved only under a hypothesis.  \<open>zkw_K\<close> walks its first argument under
  the hypothesis \<^term>\<open>mmon hH\<close>; there \<open>eqc_cong\<close> puts the node of \<open>zn\<close> at \<open>eqc hH\<close>,
  and \<open>zn_N\<close>, concluding \<open>\<equiv>\<close>, is chosen with its premise at that same relation.
  \<open>zkw_open\<close> then moves the node out of the hypothesis to a position of \<open>\<equiv>\<close>: there
  \<open>zn_N\<close> cannot be used, and the argument it froze is simplified.\<close>

definition eqc :: "mstr \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where "eqc G x y \<longleftrightarrow> x mod 4 = y mod 4"
definition zn :: "mstr \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int" where "zn G x y = 0"
definition zkw :: "mstr \<Rightarrow> bool \<Rightarrow> int \<Rightarrow> bool" where "zkw G b y \<longleftrightarrow> b"

lemma eqc_refl: "mmon G \<Longrightarrow> eqc G x x"
  and eqc_trans [trans]: "eqc G x y \<Longrightarrow> eqc G y z \<Longrightarrow> eqc G x z"
  and eqc_cong: "G = G' \<Longrightarrow> eqc G x x' \<Longrightarrow> eqc G y y' \<Longrightarrow> eqc G x y = eqc G' x' y'"
  and zn_N: "eqc G x x' \<Longrightarrow> zn G x y = zn G x' y"
  and zkw_K: "(mmon hH \<Longrightarrow> b = b') \<Longrightarrow> eqs hH y y' \<Longrightarrow> zkw hH b y = zkw hH b' y'"
  and zkw_open: "zkw G b y = b"
  and zc_step: "atm 985 = atm 986"
  by (simp_all add: eqc_def zn_def zkw_def atm_def mmon_def hH_def)

declare eqc_refl [cong "eqc G"] eqc_cong [cong "eqc G"]

bundle own_relation_moved = zn_N [cong "eqc G"] zkw_K [cong "eqs hH"] zkw_open [simp]
  zc_step [simp]

ML \<open>
local
  open Extended_Cong_Test;
  val ctxt = include_bundles ["own_relation_moved"] \<^context>;
  val out = \<^term>\<open>eqc hH (zn hH a (atm 986)) d\<close>;
in

val _ = probe "a rule chosen with the position's own relation under a hypothesis, moved out of it"
  ctxt \<^term>\<open>zkw hH (eqc hH (zn hH a (atm 985)) d) c\<close> (SOME out) [];
val _ = probe "the term after zkw_open, from scratch" ctxt
  \<^term>\<open>eqc hH (zn hH a (atm 985)) d\<close> (SOME out) [];

end
\<close>

end
