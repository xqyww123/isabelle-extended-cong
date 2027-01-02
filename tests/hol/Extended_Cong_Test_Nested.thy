(* Nested workloads at small sizes, every level a node whose rule assumes or reads something new:
   each member's result against the baseline (the term at =, simplified with the equations of
   the steps and no congruence rule) or against the recorded result where it differs by design,
   a second call on the result (no step, unless the weakened mark was given), the counters, the
   steps counted, which the debug comparison leaves as they are without it.  The
   members are the extended rules under the debug comparison, and the ordinary congruence rules of
   the same hypotheses without it.  Also the walk order, restart_reads, reads and hyp_reads of
   every rule here.  Any failing check fails the build. *)

theory Extended_Cong_Test_Nested
  imports Extended_Cong_Test_Walk_Order
begin

text \<open>The counters below count what extended congruence rules do by themselves.\<close>

declare [[simp_conditions_once = false]]

section \<open>Heads\<close>

definition onez :: "int \<Rightarrow> int" where "onez u = 1"
definition one1z :: "int \<Rightarrow> int" where "one1z u = 1"
definition pr2 :: "int \<Rightarrow> int \<Rightarrow> int" where "pr2 a b = 0"
definition r2f :: "int \<Rightarrow> int \<Rightarrow> int" where "r2f u y = 0"
definition twr :: "int \<Rightarrow> int" where "twr z = 0"
definition svr :: "int \<Rightarrow> int" where "svr z = 0"
definition qk :: "int \<Rightarrow> bool" where "qk x \<longleftrightarrow> True"
definition kw :: "int \<Rightarrow> int \<Rightarrow> int" where "kw z x = x"
definition okx :: "int \<Rightarrow> bool" where "okx x \<longleftrightarrow> True"
definition gsub :: "int \<Rightarrow> mstr" where "gsub x = kK"


section \<open>Rules\<close>

text \<open>M written (y, x, G) beside a rule for the first factor \<^term>\<open>ones G\<close> whose hypothesis is a
  fixed proposition (from Extended_Cong_Test_Walk_Order), or one that names the level's own
  argument; their equations, and the ordinary rules of the same hypotheses.\<close>

lemma mults_own_hyp: "(pa u \<Longrightarrow> eqs G y y') \<Longrightarrow>
    eqs G (mults G (onez u) y) (mults G (onez u) y')"
  unfolding eqs_def mults_def by (rule mod_mult_cong; simp add: pa_def)

lemma nest_onez: "eqs kK (one1z u) (onez u)"
  and nest_eq_one1: "one1 = ones kK"
  and nest_eq_983: "atm 983 = atm 984"
  and nest_eq_983_c: "pa (atm 980) \<Longrightarrow> atm 983 = atm 984"
  and nest_eq_onez: "one1z u = onez u"
  and nest_onez_ru: "ru kK (one1z u) (onez u)"
  by (simp_all add: eqs_def ru_def one1_def ones_def one1z_def onez_def atm_def)

lemma mults_cong_fixed_hyp: "(pa (atm 980) \<Longrightarrow> y = y') \<Longrightarrow> x = x' \<Longrightarrow> G = G' \<Longrightarrow>
    mults G x y = mults G' x' y'"
  and mults_cong_hyp_new_x: "G = G' \<Longrightarrow> x = x' \<Longrightarrow> (pa x' \<Longrightarrow> y = y') \<Longrightarrow>
    mults G x y = mults G' x' y'"
  by (simp_all add: pa_def)

text \<open>The binary node of the trees: it walks both arguments, without hypotheses.\<close>

lemma pr2_r: "eqs kK a a' \<Longrightarrow> eqs kK b b' \<Longrightarrow> eqs kK (pr2 a b) (pr2 a' b')"
  and pr2_ru: "ru kK a a' \<Longrightarrow> ru kK b b' \<Longrightarrow> ru kK (pr2 a b) (pr2 a' b')"
  by (simp_all add: pr2_def eqs_def ru_def)

text \<open>A reads the nested argument y (its condition) and walks it first; once y has changed
  (\<open>twr z\<close> becomes \<open>svr z\<close>), B, whose left side has \<open>svr z\<close>, is chosen and walks y under a
  hypothesis: a fixed one (B), or one about the level's own frozen argument u (B_u).\<close>

lemma r2f_A: "okp y \<Longrightarrow> eqs kK y y' \<Longrightarrow> eqs kK (r2f u y) (r2f u y')"
  and r2f_B: "(pa (atm 980) \<Longrightarrow> eqs kK (svr z) y') \<Longrightarrow> eqs kK (r2f u (svr z)) (r2f u y')"
  and r2f_Bu: "(pa u \<Longrightarrow> eqs kK (svr z) y') \<Longrightarrow> eqs kK (r2f u (svr z)) (r2f u y')"
  and twr_r: "eqs kK z z' \<Longrightarrow> eqs kK (twr z) (twr z')"
  and svr_r: "eqs kK z z' \<Longrightarrow> eqs kK (svr z) (svr z')"
  and nest_tw: "eqs kK (twr z) (svr z)"
  and nest_eq_tw: "twr z = svr z"
  and r2f_cong_fixed: "(pa (atm 980) \<Longrightarrow> y = y') \<Longrightarrow> r2f u y = r2f u y'"
  and r2f_cong_u: "(pa u \<Longrightarrow> y = y') \<Longrightarrow> r2f u y = r2f u y'"
  by (simp_all add: r2f_def twr_def svr_def eqs_def)

text \<open>The rule with a hypothesis about the first factor's own old value; the wrapper kw, whose
  rule gives its argument a hypothesis about its own first argument and whose step removes it;
  the cycle rule and the rule of chf (from Extended_Cong_Test_Walk_Order) with their ordinary
  twins.\<close>

lemma mults_cong_hyp_own: "(pa x \<Longrightarrow> x = x') \<Longrightarrow> y = y' \<Longrightarrow> mults kK x y = mults kK x' y'"
  and nest_eq_51: "atm 51 = atm 52"
  by (simp_all add: pa_def atm_def)

lemma kw_rule: "eqs kK z z' \<Longrightarrow> (qk z' \<Longrightarrow> eqs kK x x') \<Longrightarrow> eqs kK (kw z x) (kw z' x')"
  and kw_rule_ru: "ru kK z z' \<Longrightarrow> (qk z' \<Longrightarrow> ru kK x x') \<Longrightarrow> ru kK (kw z x) (kw z' x')"
  and kw_step: "kw z x = x"
  and kw_cong: "z = z' \<Longrightarrow> (qk z' \<Longrightarrow> x = x') \<Longrightarrow> kw z x = kw z' x'"
  by (simp_all add: kw_def qk_def)

lemma cyc_cong: "(pa y \<Longrightarrow> x = x') \<Longrightarrow> (hq x \<Longrightarrow> y = y') \<Longrightarrow> cyc x y = cyc x' y'"
  and chf_cong: "(pa y \<Longrightarrow> x = x') \<Longrightarrow> y = y' \<Longrightarrow> (hp x \<Longrightarrow> w = w') \<Longrightarrow>
    chf x y w = chf x' y' w'"
  by (simp_all add: cyc_def chf_def)

lemma nest_eq_911: "atm 911 = atm 912" and nest_eq_915: "atm 915 = atm 916"
  and nest_eq_943: "atm 943 = atm 944" and nest_eq_941: "atm 941 = atm 946"
  and nest_eq_941_c: "pa (atm 944) \<Longrightarrow> atm 941 = atm 946"
  and nest_eq_771: "atm 771 = atm 772" and nest_eq_773: "atm 773 = atm 774"
  and nest_eq_773_c: "atm 772 \<in> carr kK \<Longrightarrow> atm 773 = atm 774"
  by (simp_all add: atm_def)

text \<open>cjx_X with the condition okx, which holds at atm 961 only (so it fails once x is rewritten),
  written with \<open>hq y\<close> (Xf) and with \<open>hq y'\<close> (Xnf); ordinary rules of cjx.\<close>

lemma cjx_Xf: "okx x \<Longrightarrow> ru G y y' \<Longrightarrow> (hq y \<Longrightarrow> ru G x x') \<Longrightarrow> ru G (cjx x y) (cjx x' y')"
  and cjx_Xnf: "okx x \<Longrightarrow> ru G y y' \<Longrightarrow> (hq y' \<Longrightarrow> ru G x x') \<Longrightarrow> ru G (cjx x y) (cjx x' y')"
  and cjx_cong: "x = x' \<Longrightarrow> y = y' \<Longrightarrow> cjx x y = cjx x' y'"
  and cjx_cong_hq: "y = y' \<Longrightarrow> (hq y \<Longrightarrow> x = x') \<Longrightarrow> cjx x y = cjx x' y'"
  and cjx_cong_hqn: "y = y' \<Longrightarrow> (hq y' \<Longrightarrow> x = x') \<Longrightarrow> cjx x y = cjx x' y'"
  by (simp_all add: cjx_def ru_def)

lemma okx_961: "okx (atm 961)"
  by (simp add: okx_def)

lemma nest_961_ru: "ru kK (atm 961) (atm 962)"
  and nest_eq_961: "atm 961 = atm 962" and nest_eq_953: "atm 953 = atm 954"
  by (simp_all add: ru_def atm_def)

text \<open>The ordinary twins of the rule with the hypothesis pa x on y, and of M_K'; a hypothesis
  about the argument's own old value, without wrapper.\<close>

lemma mults_cong_hyp_G: "G = G' \<Longrightarrow> x = x' \<Longrightarrow> (pa x \<Longrightarrow> y = y') \<Longrightarrow>
    mults G x y = mults G' x' y'"
  and mults_cong_carr: "G = G' \<Longrightarrow> x = x' \<Longrightarrow> (x' \<in> carr G' \<Longrightarrow> y = y') \<Longrightarrow>
    mults G x y = mults G' x' y'"
  by (simp_all add: pa_def carr_def)

lemma uvv_r: "(hp x \<Longrightarrow> eqs kK x x') \<Longrightarrow> eqs kK (uvv x) (uvv x')"
  and uvv_cong: "(hp x \<Longrightarrow> x = x') \<Longrightarrow> uvv x = uvv x'"
  by (simp_all add: uvv_def eqs_def)

text \<open>The subscript \<open>gsub x\<close> is kK only where \<open>x \<in> carr kK\<close> is assumed, which M_K'
  (mults_MKp) of the level above gives its second factor.  So each level's existing descent
  changes its own subscript, and only there.\<close>

lemma gsub_kK: "x \<in> carr kK \<Longrightarrow> gsub x = kK" and gsub_eq: "gsub x = kK"
  by (simp_all add: gsub_def)


text \<open>The arrival forms: one node reached with its arguments in two forms.  The existing
  descent rewrites x at \<open>\<equiv>\<close>, then N_K freezes x; cj2_A reads x (its condition) and x's rewriting
  names y's new value, so y is walked first; cj2_B, chosen once x is atm 962, freezes y; rewrites
  that need the hypothesis about the arrived value; h5_A walks the read argument x at ru1 and then
  the subscript, h5_B, chosen at the subscript kK, walks x at ru2.\<close>

definition h5 :: "mstr \<Rightarrow> int \<Rightarrow> int" where "h5 G x = 0"
definition cj2 :: "int \<Rightarrow> int \<Rightarrow> int" where "cj2 x y = 0"

lemma arrival_991: "atm 991 = atm 992" and arrival_993: "eqs kK (atm 993) (atm 994)"
  by (simp_all add: atm_def eqs_def)

lemma cj2_A: "okp x \<Longrightarrow> eqs kK y y' \<Longrightarrow> (hq y' \<Longrightarrow> eqs kK x x') \<Longrightarrow>
    eqs kK (cj2 x y) (cj2 x' y')"
  and cj2_B: "eqs kK (atm 962) x' \<Longrightarrow> eqs kK (cj2 (atm 962) y) (cj2 x' y)"
  and cj2_x: "eqs kK (atm 961) (atm 962)" and cj2_y: "eqs kK (atm 963) (atm 964)"
  by (simp_all add: cj2_def eqs_def atm_def)

lemma arrival_52: "pa (atm 52) \<Longrightarrow> eqs kK (atm 52) (atm 55)"
  and arrival_917: "pa (atm 916) \<Longrightarrow> eqs kK (atm 917) (atm 918)"
  by (simp_all add: eqs_def atm_def)

lemma h5_A: "okp x \<Longrightarrow> ru1 kK x x' \<Longrightarrow> G = G' \<Longrightarrow> ru G (h5 G x) (h5 G' x')"
  and h5_B: "ru2 kK x x' \<Longrightarrow> ru kK (h5 kK x) (h5 kK x')"
  by (simp_all add: h5_def ru_def)


section \<open>Bundles\<close>

bundle nest_fixed = mults_M_yxG [cong "eqs G"] mults_fixed_hyp [cong "eqs G"] pr2_r [cong "eqs kK"]
  one1_ones [simp] fixed_hyp_y [simp]
bundle nest_fixed_M = mults_M [cong "eqs G"] mults_fixed_hyp [cong "eqs G"] pr2_r [cong "eqs kK"]
  one1_ones [simp] fixed_hyp_y [simp]
bundle nest_own = mults_M_yxG [cong "eqs G"] mults_own_hyp [cong "eqs G"] pr2_r [cong "eqs kK"]
  nest_onez [simp]
bundle nest_own_M = mults_M [cong "eqs G"] mults_own_hyp [cong "eqs G"] pr2_r [cong "eqs kK"]
  nest_onez [simp]
bundle nest_read = r2f_A [cong "eqs kK"] r2f_B [cong "eqs kK"] twr_r [cong "eqs kK"]
  svr_r [cong "eqs kK"] pr2_r [cong "eqs kK"] nest_tw [simp] okp_all [simp]
bundle nest_read_u = r2f_A [cong "eqs kK"] r2f_Bu [cong "eqs kK"] twr_r [cong "eqs kK"]
  svr_r [cong "eqs kK"] pr2_r [cong "eqs kK"] nest_tw [simp] okp_all [simp]
bundle nest_own_old = mults_hyp_own [cong "eqs kK"] pr2_r [cong "eqs kK"] q4a5_a [simp]
bundle nest_kw = kw_rule [cong "eqs kK"] kw_step [simp]
bundle nest_kw_ru = kw_rule_ru [cong "ru kK"] kw_step [simp]
bundle nest_onez_eqs = nest_onez [simp]
bundle nest_onez_ru = nest_onez_ru [simp]
bundle nest_cyc = cyc_r [cong "eqs kK"] pr2_r [cong "eqs kK"] cyc_x [simp] cyc_y2 [simp]
bundle nest_cjxX = cjx_X [cong "ru G"] pr2_ru [cong "ru kK"] okp_all [simp] cjx_jb [simp]
  nest_961_ru [simp]
bundle nest_cjxXf = cjx_Xf [cong "ru G"] cjx_cong [cong] pr2_ru [cong "ru kK"] okx_961 [simp]
  nest_961_ru [simp]
bundle nest_cjxXnf = cjx_Xnf [cong "ru G"] cjx_cong [cong] pr2_ru [cong "ru kK"] okx_961 [simp]
  nest_961_ru [simp]
bundle nest_chf = chf_rule [cong "eqs kK"] pr2_r [cong "eqs kK"] chf_b [simp] chf_a2 [simp]
bundle nest_hyp_G = mults_hyp_G [cong "eqs G"] pr2_r [cong "eqs kK"] mults_unit [simp] m_a [simp]
bundle nest_uvv = uvv_r [cong "eqs kK"] mults_MK [cong "eqs kK"] pr2_r [cong "eqs kK"]
  mults_unit [simp]
bundle nest_MKp_kw = mults_MKp [cong "eqs kK"] pr2_r [cong "eqs kK"] mults_unit [simp] m_a [simp]
  m_b [simp] kw_rule [cong "eqs kK"] kw_step [simp]
bundle nest_descent = mults_MKp [cong "eqs kK"] pr2_r [cong "eqs kK"] gsub_kK [simp]
bundle nest_descent_M = mults_M [cong "eqs G"] mults_MKp [cong "eqs kK"] pr2_r [cong "eqs kK"]
  gsub_kK [simp]

bundle arrival_NK = mults_NK [cong "eqs kK"] arrival_991 [simp] arrival_993 [simp]
bundle arrival_cj2 = cj2_A [cong "eqs kK"] cj2_B [cong "eqs kK"] okp_all [simp] cj2_x [simp]
  cj2_y [simp]
bundle arrival_own_old = mults_hyp_own [cong "eqs kK"] q4a5_a [simp] arrival_52 [simp]
bundle arrival_cyc = cyc_r [cong "eqs kK"] cyc_y2 [simp] arrival_917 [simp]
bundle arrival_pc2 = pc2_A [cong "ru kK"] pc2_B [cong "ru kK"] pc2_x1 [simp] pc2_x2 [simp]
  pc2_y [simp]
bundle arrival_h5 = h5_A [cong "ru G"] h5_B [cong "ru kK"] okp_all [simp] q4a8_1 [simp]
  q4a8_2 [simp]

section \<open>The walk order, restart_reads, reads and hyp_reads of the rules, by argument\<close>

ML \<open>
local
  open Extended_Cong_Test;
  val ctxt0 = \<^context>;
  fun reading th =
    (case Simplifier.read_cong ctxt0 NONE th of
      Simplifier.Extended r =>
        "walk order " ^ ints (map #arg (#premises r)) ^ ", restart_reads " ^
          ints (#restart_reads r) ^ ", reads " ^ ints (#reads r) ^ ", hyp_reads " ^
          ints (#hyp_reads r)
    | _ => "no extended rule");
  (*the walk order, restart_reads, reads and hyp_reads recorded, by argument*)
  val expected =
   [("mults_M_yxG", @{thm mults_M_yxG},
     "walk order [0, 2, 1], restart_reads [0], reads [0], hyp_reads []"),
    ("mults_fixed_hyp", @{thm mults_fixed_hyp},
     "walk order [2], restart_reads [], reads [0, 1], hyp_reads []"),
    ("mults_own_hyp", @{thm mults_own_hyp},
     "walk order [2], restart_reads [], reads [0, 1], hyp_reads [1]"),
    ("mults_M", @{thm mults_M},
     "walk order [0, 1, 2], restart_reads [0], reads [0], hyp_reads []"),
    ("mults_MKp", @{thm mults_MKp},
     "walk order [1, 2], restart_reads [], reads [0], hyp_reads []"),
    ("mults_NK", @{thm mults_NK},
     "walk order [2], restart_reads [], reads [0], hyp_reads [1]"),
    ("pr2_r", @{thm pr2_r},
     "walk order [0, 1], restart_reads [], reads [], hyp_reads []"),
    ("r2f_A", @{thm r2f_A},
     "walk order [1], restart_reads [], reads [1], hyp_reads []"),
    ("r2f_B", @{thm r2f_B},
     "walk order [1], restart_reads [], reads [1], hyp_reads []"),
    ("r2f_Bu", @{thm r2f_Bu},
     "walk order [1], restart_reads [], reads [1], hyp_reads [0]"),
    ("twr_r", @{thm twr_r},
     "walk order [0], restart_reads [], reads [], hyp_reads []"),
    ("mults_hyp_own", @{thm mults_hyp_own},
     "walk order [1, 2], restart_reads [], reads [0], hyp_reads [1]"),
    ("kw_rule", @{thm kw_rule},
     "walk order [0, 1], restart_reads [], reads [], hyp_reads []"),
    ("cyc_r", @{thm cyc_r},
     "walk order [0, 1], restart_reads [0], reads [], hyp_reads [0, 1]"),
    ("chf_rule", @{thm chf_rule},
     "walk order [1, 0, 2], restart_reads [0, 1], reads [], hyp_reads [0, 1]"),
    ("cjx_X", @{thm cjx_X},
     "walk order [0, 1], restart_reads [], reads [0], hyp_reads [1]"),
    ("cjx_Xf", @{thm cjx_Xf},
     "walk order [0, 1], restart_reads [], reads [0], hyp_reads [1]"),
    ("cjx_Xnf", @{thm cjx_Xnf},
     "walk order [1, 0], restart_reads [], reads [0], hyp_reads []"),
    ("mults_hyp_G", @{thm mults_hyp_G},
     "walk order [0, 1, 2], restart_reads [0, 1], reads [0], hyp_reads [1]"),
    ("uvv_r", @{thm uvv_r},
     "walk order [0], restart_reads [], reads [], hyp_reads [0]"),
    ("cj2_A", @{thm cj2_A},
     "walk order [1, 0], restart_reads [], reads [0], hyp_reads []"),
    ("cj2_B", @{thm cj2_B},
     "walk order [0], restart_reads [], reads [0], hyp_reads []"),
    ("h5_A", @{thm h5_A},
     "walk order [1, 0], restart_reads [], reads [0, 1], hyp_reads []"),
    ("h5_B", @{thm h5_B},
     "walk order [1], restart_reads [], reads [0], hyp_reads []"),
    ("pc2_A", @{thm pc2_A},
     "walk order [0, 1], restart_reads [], reads [0], hyp_reads []")];
in
  val _ = expected |> List.app (fn (name, th, e) => check_text ("the rule " ^ name) e (reading th));
end
\<close>


section \<open>The workloads at small sizes\<close>

ML \<open>
structure Nested_Test =
struct

val kK = \<^Const>\<open>kK\<close>;
fun ifree name = Free (name, \<^Type>\<open>int\<close>);
fun atm i = \<^Const>\<open>atm\<close> $ HOLogic.mk_number \<^Type>\<open>nat\<close> i;
val z = ifree "z" and c = ifree "c";
fun at rel t = rel $ t $ z;
fun hol t = HOLogic.mk_eq (t, z);
val fst_kK = \<^term>\<open>fst (kK, hH)\<close>;
fun mults G x y = \<^Const>\<open>mults\<close> $ G $ x $ y;
fun unit_of x = mults kK x (\<^Const>\<open>ones\<close> $ kK);
fun pr2 a b = \<^Const>\<open>pr2\<close> $ a $ b;
fun var prefix i = ifree (prefix ^ string_of_int i);
fun kw i x = \<^Const>\<open>kw\<close> $ var "w" i $ x;
fun cyc x y = \<^Const>\<open>cyc\<close> $ x $ y;
fun cjx x y = \<^Const>\<open>cjx\<close> $ x $ y;
fun chf x y w = \<^Const>\<open>chf\<close> $ x $ y $ w;
fun gsub x = \<^Const>\<open>gsub\<close> $ x;
fun one1z i = \<^Const>\<open>one1z\<close> $ var "v" i;
fun leaf j = var "y" j;

(*d levels, level 1 outermost: node i t*)
fun spine node inner d = fold_rev node (1 upto d) inner;

(*a balanced tree of height h: node i (pr2 L R), L and R of height h - 1, numbered after their
  parent; the leaves leaf' 1, leaf' 2, ...*)
fun ptree node leaf' h =
  let
    val nodes = Unsynchronized.ref 0;
    val leaves = Unsynchronized.ref 0;
    fun go 0 = (leaves := ! leaves + 1; leaf' (! leaves))
      | go k =
          let
            val _ = nodes := ! nodes + 1;
            val i = ! nodes;
            val l = go (k - 1);
            val r = go (k - 1);
          in node i (pr2 l r) end;
  in go h end;

(*M_K' inside the wrapper, and its tree*)
fun mk_spine d =
  spine (fn i => fn t => kw i (mults fst_kK (if i = d then atm 771 else unit_of (var "x" i)) t))
    (atm 773) d;
fun mk_tree h = ptree (fn i => fn t => kw i (mults fst_kK (unit_of (var "x" i)) t)) leaf h;

(*level 1's subscript is fst (kK, hH); level i's is gsub x_(i-1)*)
fun descent_spine d =
  spine (fn i => fn t => mults (if i = 1 then fst_kK else gsub (var "x" (i - 1))) (var "x" i) t)
    c d;
fun descent_tree h =
  let
    val nodes = Unsynchronized.ref 0;
    val leaves = Unsynchronized.ref 0;
    fun go 0 _ = (leaves := ! leaves + 1; leaf (! leaves))
      | go k sub =
          let
            val _ = nodes := ! nodes + 1;
            val x = var "x" (! nodes);
            val l = go (k - 1) (gsub x);
            val r = go (k - 1) (gsub x);
          in mults sub x (pr2 l r) end;
  in go h fst_kK end;

type member = {name: string, ctxt: Proof.context, goal: term};

(*every workload as a spine and as a tree: its name, its sizes, its members at a size.  The
  baseline: the term at =, the theory's simpset and the equations of the steps, no cong rule.
  today: the ordinary cong rules of the same hypotheses*)
fun workloads ctxt0 (depths, heights) =
  let
    val eqs = at (\<^Const>\<open>eqs\<close> $ kK);
    val ru = at (\<^Const>\<open>ru\<close> $ kK);
    fun mk name ctxt goal : member = {name = name, ctxt = ctxt, goal = goal};
    fun feature name bundles goal =
      mk name (Extended_Cong_Test.include_bundles bundles ctxt0) goal;
    fun with_eqs simps congs =
      ctxt0 |> Simplifier.add_simps simps |> fold Simplifier.add_cong congs;
    fun baseline simps t = mk "baseline" (with_eqs simps []) (hol t);
    fun today name simps congs t = mk name (with_eqs simps congs) (hol t);
    fun both name spine_of tree_of members =
      [(name ^ " spine", depths, members o spine_of), (name ^ " tree", heights, members o tree_of)];
    fun nested name node inner leaf' members =
      both name (spine node inner) (ptree node leaf') members;
  in
    nested "fixed hypothesis" (fn _ => fn t => mults kK (\<^Const>\<open>one1\<close>) t) (atm 983) leaf (fn t =>
      [feature "M_yxG+fixed" ["nest_fixed"] (eqs t), feature "M+fixed" ["nest_fixed_M"] (eqs t),
       baseline @{thms nest_eq_one1 nest_eq_983} t,
       today "today" @{thms nest_eq_one1 nest_eq_983_c} @{thms mults_cong_fixed_hyp} t]) @
    nested "hypothesis on the level's own argument"
      (fn i => fn t => mults kK (\<^Const>\<open>one1z\<close> $ var "w" i) t) c leaf (fn t =>
      [feature "M_yxG+own" ["nest_own"] (eqs t), feature "M+own" ["nest_own_M"] (eqs t),
       baseline @{thms nest_eq_onez} t,
       today "today" @{thms nest_eq_onez} @{thms mults_cong_hyp_new_x} t]) @
    nested "through the read argument" (fn i => fn t => \<^Const>\<open>r2f\<close> $ var "w" i $ (\<^Const>\<open>twr\<close> $ t))
      c leaf (fn t =>
        [feature "A+B" ["nest_read"] (eqs t), feature "A+Bu" ["nest_read_u"] (eqs t),
         baseline @{thms nest_eq_tw} t,
         today "today fixed" @{thms nest_eq_tw} @{thms r2f_cong_fixed} t,
         today "today u" @{thms nest_eq_tw} @{thms r2f_cong_u} t]) @
    nested "own old value in kw through x" (fn i => fn t => kw i (mults kK t (var "b" i)))
      (atm 51) leaf (fn t =>
      [feature "own_old+kw" ["nest_own_old", "nest_kw"] (eqs t),
       baseline @{thms nest_eq_51 kw_step} t,
       today "today" @{thms nest_eq_51 kw_step} @{thms mults_cong_hyp_own kw_cong} t]) @
    nested "own old value through x" (fn i => fn t => mults kK t (var "b" i)) (atm 51) (K (atm 51))
      (fn t =>
      [feature "own_old" ["nest_own_old"] (eqs t),
       baseline @{thms nest_eq_51} t,
       today "today" @{thms nest_eq_51} @{thms mults_cong_hyp_own} t]) @
    nested "own old value in kw through y" (fn i => fn t => kw i (mults kK (one1z i) t)) c leaf
      (fn t =>
      [feature "own_old+kw" ["nest_own_old", "nest_kw", "nest_onez_eqs"] (eqs t),
       baseline @{thms nest_eq_onez kw_step} t,
       today "today" @{thms nest_eq_onez kw_step} @{thms mults_cong_hyp_own kw_cong} t]) @
    nested "cycle in kw through x" (fn i => fn t => kw i (cyc t (one1z i))) (atm 911) leaf (fn t =>
      [feature "cyc+kw" ["nest_cyc", "nest_kw", "nest_onez_eqs"] (eqs t),
       baseline @{thms nest_eq_911 nest_eq_onez kw_step} t,
       today "today" @{thms nest_eq_911 nest_eq_onez kw_step} @{thms cyc_cong kw_cong} t]) @
    nested "cycle through x" (fn i => fn t => cyc t (one1z i)) (atm 911) (K (atm 911)) (fn t =>
      [feature "cyc" ["nest_cyc", "nest_onez_eqs"] (eqs t),
       baseline @{thms nest_eq_911 nest_eq_onez} t,
       today "today" @{thms nest_eq_911 nest_eq_onez} @{thms cyc_cong} t]) @
    nested "cjx_X in kw through x" (fn i => fn t => kw i (cjx t (one1z i))) c leaf (fn t =>
      [feature "cjxX+kw" ["nest_cjxX", "nest_kw_ru", "nest_onez_ru"] (ru t),
       baseline @{thms nest_eq_onez kw_step} t,
       today "today" @{thms nest_eq_onez kw_step} @{thms cjx_cong_hq kw_cong} t]) @
    nested "cjx_X through x" (fn i => fn t => cjx t (one1z i)) (atm 961) (K (atm 961)) (fn t =>
      [feature "cjxX" ["nest_cjxX", "nest_onez_ru"] (ru t),
       baseline @{thms nest_eq_onez nest_eq_961} t,
       today "today" @{thms nest_eq_onez nest_eq_961} @{thms cjx_cong_hq} t]) @
    nested "cjx_X with a failing condition through y" (fn _ => fn t => cjx (atm 961) t) c leaf
      (fn t =>
      [feature "Xf(hq y)" ["nest_cjxXf"] (ru t), feature "Xnf(hq y')" ["nest_cjxXnf"] (ru t),
       baseline @{thms nest_eq_961} t,
       today "today" @{thms nest_eq_961} @{thms cjx_cong} t,
       today "today hq" @{thms nest_eq_961} @{thms cjx_cong_hq} t,
       today "today hqn" @{thms nest_eq_961} @{thms cjx_cong_hqn} t]) @
    nested "chf in kw through x" (fn i => fn t => kw i (chf t (one1z i) (var "c" i))) c leaf
      (fn t =>
      [feature "chf+kw" ["nest_chf", "nest_kw", "nest_onez_eqs"] (eqs t),
       baseline @{thms nest_eq_onez kw_step} t,
       today "today" @{thms nest_eq_onez kw_step} @{thms chf_cong kw_cong} t]) @
    nested "hypothesis pa x on y, through x" (fn _ => fn t => mults fst_kK (unit_of t) (atm 771)) c
      leaf (fn t =>
      [feature "hyp_G" ["nest_hyp_G"] (eqs t),
       baseline @{thms mults_unit_eq nest_eq_771} t,
       today "today" @{thms mults_unit_eq nest_eq_771} @{thms mults_cong_hyp_G} t]) @
    nested "own value of uvv, through its argument" (fn _ => fn t => \<^Const>\<open>uvv\<close> $ unit_of t) c
      leaf (fn t =>
      [feature "uvv" ["nest_uvv"] (eqs t),
       baseline @{thms mults_unit_eq} t,
       today "today" @{thms mults_unit_eq} @{thms uvv_cong} t]) @
    both "M_K' in kw" mk_spine mk_tree (fn t =>
      [feature "MKp+kw" ["nest_MKp_kw"] (eqs t),
       baseline @{thms kw_step mults_unit_eq nest_eq_771 nest_eq_773} t,
       today "today" @{thms kw_step mults_unit_eq nest_eq_771 nest_eq_773_c}
         @{thms kw_cong mults_cong_carr} t]) @
    both "a choice after the existing descent" descent_spine descent_tree (fn t =>
      [feature "MKp" ["nest_descent"] (eqs t), feature "M+MKp" ["nest_descent_M"] (eqs t),
       baseline @{thms gsub_eq} t,
       today "today" @{thms gsub_kK} @{thms mults_cong_carr} t])
  end;

val shown =
  ["visits", "differences", "selections", "reselections", "applications", "instances",
   "combinations", "restarts", "refused_starts", "weakened_marks", "simp_calls"];
fun counters counts =
  space_implode " " (map (fn c => c ^ "=" ^ string_of_int (Extended_Cong_Test.counter counts c))
    shown);

val norm = Envir.beta_eta_contract;

(*the related term of a goal R t z or t = z*)
fun inner (_ $ t $ _) = t
  | inner t = t;

fun text ctxt t =
  space_implode " " (space_explode " " (translate_string (fn "\n" => " " | s => s)
    (Extended_Cong_Test.plain
      (Print_Mode.setmp [] (fn () => Syntax.string_of_term ctxt t) ())))
    |> filter_out (equal ""));

(*a rewrite of the goal, with the debug comparison when flag holds*)
fun run flag ctxt goal =
  Extended_Cong_Test.run_conv Simplifier.rewrite 200000
    (Config.put Raw_Simplifier.extended_cong_compare_choices flag ctxt) goal;

end
\<close>

ML \<open>
local
  open Nested_Test;
  val ctxt0 = \<^context>;
  datatype result = Baseline | Differs of string;
  datatype second = Unchanged | Not_Checked;
  (*recorded: workload, size, member; the result, the second call, the counters*)
  val expected =
   [("fixed hypothesis spine", 3, "M_yxG+fixed",
     Baseline, Unchanged,
     "visits=165 differences=0 selections=11 reselections=3 applications=9 instances=5 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=3"),
    ("fixed hypothesis spine", 3, "M+fixed",
     Baseline, Unchanged,
     "visits=107 differences=0 selections=9 reselections=3 applications=7 instances=7 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=2"),
    ("fixed hypothesis spine", 3, "today",
     Baseline, Unchanged,
     "visits=144 differences=0 selections=0 reselections=0 applications=0 instances=0 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=11"),
    ("fixed hypothesis spine", 6, "M_yxG+fixed",
     Baseline, Unchanged,
     "visits=204 differences=0 selections=20 reselections=6 applications=18 instances=8 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=3"),
    ("fixed hypothesis spine", 6, "M+fixed",
     Baseline, Unchanged,
     "visits=134 differences=0 selections=15 reselections=6 applications=13 instances=13 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=2"),
    ("fixed hypothesis spine", 6, "today",
     Baseline, Unchanged,
     "visits=210 differences=0 selections=0 reselections=0 applications=0 instances=0 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=20"),
    ("fixed hypothesis tree", 2, "M_yxG+fixed",
     Baseline, Unchanged,
     "visits=67 differences=0 selections=17 reselections=3 applications=15 instances=5 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=1"),
    ("fixed hypothesis tree", 2, "M+fixed",
     Baseline, Unchanged,
     "visits=46 differences=0 selections=12 reselections=3 applications=10 instances=6 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=1"),
    ("fixed hypothesis tree", 2, "today",
     Baseline, Unchanged,
     "visits=83 differences=0 selections=0 reselections=0 applications=0 instances=0 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=10"),
    ("fixed hypothesis tree", 3, "M_yxG+fixed",
     Baseline, Unchanged,
     "visits=151 differences=0 selections=37 reselections=7 applications=35 instances=11 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=1"),
    ("fixed hypothesis tree", 3, "M+fixed",
     Baseline, Unchanged,
     "visits=98 differences=0 selections=24 reselections=7 applications=22 instances=14 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=1"),
    ("fixed hypothesis tree", 3, "today",
     Baseline, Unchanged,
     "visits=187 differences=0 selections=0 reselections=0 applications=0 instances=0 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=22"),
    ("hypothesis on the level's own argument spine", 3, "M_yxG+own",
     Baseline, Unchanged,
     "visits=52 differences=0 selections=12 reselections=3 applications=10 instances=4 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=1"),
    ("hypothesis on the level's own argument spine", 3, "M+own",
     Baseline, Unchanged,
     "visits=37 differences=0 selections=9 reselections=3 applications=7 instances=6 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=1"),
    ("hypothesis on the level's own argument spine", 3, "today",
     Baseline, Unchanged,
     "visits=74 differences=0 selections=0 reselections=0 applications=0 instances=0 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=10"),
    ("hypothesis on the level's own argument spine", 6, "M_yxG+own",
     Baseline, Unchanged,
     "visits=133 differences=0 selections=30 reselections=6 applications=28 instances=7 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=1"),
    ("hypothesis on the level's own argument spine", 6, "M+own",
     Baseline, Unchanged,
     "visits=67 differences=0 selections=15 reselections=6 applications=13 instances=12 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=1"),
    ("hypothesis on the level's own argument spine", 6, "today",
     Baseline, Unchanged,
     "visits=143 differences=0 selections=0 reselections=0 applications=0 instances=0 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=19"),
    ("hypothesis on the level's own argument tree", 2, "M_yxG+own",
     Baseline, Unchanged,
     "visits=80 differences=0 selections=19 reselections=3 applications=17 instances=5 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=1"),
    ("hypothesis on the level's own argument tree", 2, "M+own",
     Baseline, Unchanged,
     "visits=49 differences=0 selections=12 reselections=3 applications=10 instances=6 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=1"),
    ("hypothesis on the level's own argument tree", 2, "today",
     Baseline, Unchanged,
     "visits=86 differences=0 selections=0 reselections=0 applications=0 instances=0 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=10"),
    ("hypothesis on the level's own argument tree", 3, "M_yxG+own",
     Baseline, Unchanged,
     "visits=220 differences=0 selections=51 reselections=7 applications=49 instances=11 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=1"),
    ("hypothesis on the level's own argument tree", 3, "M+own",
     Baseline, Unchanged,
     "visits=105 differences=0 selections=24 reselections=7 applications=22 instances=14 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=1"),
    ("hypothesis on the level's own argument tree", 3, "today",
     Baseline, Unchanged,
     "visits=194 differences=0 selections=0 reselections=0 applications=0 instances=0 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=22"),
    ("through the read argument spine", 3, "A+B",
     Baseline, Unchanged,
     "visits=41 differences=0 selections=20 reselections=3 applications=18 instances=6 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=1"),
    ("through the read argument spine", 3, "A+Bu",
     Baseline, Unchanged,
     "visits=52 differences=0 selections=24 reselections=3 applications=22 instances=6 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=1"),
    ("through the read argument spine", 3, "today fixed",
     Baseline, Unchanged,
     "visits=41 differences=0 selections=0 reselections=0 applications=0 instances=0 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=4"),
    ("through the read argument spine", 3, "today u",
     Baseline, Unchanged,
     "visits=41 differences=0 selections=0 reselections=0 applications=0 instances=0 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=4"),
    ("through the read argument spine", 6, "A+B",
     Baseline, Unchanged,
     "visits=77 differences=0 selections=38 reselections=6 applications=36 instances=12 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=1"),
    ("through the read argument spine", 6, "A+Bu",
     Baseline, Unchanged,
     "visits=142 differences=0 selections=63 reselections=6 applications=61 instances=12 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=1"),
    ("through the read argument spine", 6, "today fixed",
     Baseline, Unchanged,
     "visits=77 differences=0 selections=0 reselections=0 applications=0 instances=0 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=7"),
    ("through the read argument spine", 6, "today u",
     Baseline, Unchanged,
     "visits=77 differences=0 selections=0 reselections=0 applications=0 instances=0 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=7"),
    ("through the read argument tree", 2, "A+B",
     Baseline, Unchanged,
     "visits=65 differences=0 selections=26 reselections=3 applications=24 instances=6 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=1"),
    ("through the read argument tree", 2, "A+Bu",
     Baseline, Unchanged,
     "visits=79 differences=0 selections=30 reselections=3 applications=28 instances=6 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=1"),
    ("through the read argument tree", 2, "today fixed",
     Baseline, Unchanged,
     "visits=53 differences=0 selections=0 reselections=0 applications=0 instances=0 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=4"),
    ("through the read argument tree", 2, "today u",
     Baseline, Unchanged,
     "visits=53 differences=0 selections=0 reselections=0 applications=0 instances=0 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=4"),
    ("through the read argument tree", 3, "A+B",
     Baseline, Unchanged,
     "visits=145 differences=0 selections=58 reselections=7 applications=56 instances=14 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=1"),
    ("through the read argument tree", 3, "A+Bu",
     Baseline, Unchanged,
     "visits=223 differences=0 selections=82 reselections=7 applications=80 instances=14 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=1"),
    ("through the read argument tree", 3, "today fixed",
     Baseline, Unchanged,
     "visits=117 differences=0 selections=0 reselections=0 applications=0 instances=0 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=8"),
    ("through the read argument tree", 3, "today u",
     Baseline, Unchanged,
     "visits=117 differences=0 selections=0 reselections=0 applications=0 instances=0 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=8"),
    ("own old value in kw through x spine", 3, "own_old+kw",
     Baseline, Not_Checked,
     "visits=135 differences=3 selections=15 reselections=0 applications=13 instances=7 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=3 simp_calls=1"),
    ("own old value in kw through x spine", 3, "today",
     Baseline, Unchanged,
     "visits=115 differences=0 selections=0 reselections=0 applications=0 instances=0 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=13"),
    ("own old value in kw through x spine", 6, "own_old+kw",
     Baseline, Not_Checked,
     "visits=279 differences=6 selections=36 reselections=0 applications=34 instances=13 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=6 simp_calls=1"),
    ("own old value in kw through x spine", 6, "today",
     Baseline, Unchanged,
     "visits=196 differences=0 selections=0 reselections=0 applications=0 instances=0 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=25"),
    ("own old value in kw through x tree", 2, "own_old+kw",
     Baseline, Not_Checked,
     "visits=73 differences=1 selections=18 reselections=0 applications=16 instances=0 \
      \combinations=4 restarts=0 refused_starts=0 weakened_marks=1 simp_calls=1"),
    ("own old value in kw through x tree", 2, "today",
     Baseline, Unchanged,
     "visits=98 differences=0 selections=0 reselections=0 applications=0 instances=0 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=13"),
    ("own old value in kw through x tree", 3, "own_old+kw",
     Baseline, Not_Checked,
     "visits=215 differences=3 selections=50 reselections=0 applications=48 instances=0 \
      \combinations=10 restarts=0 refused_starts=0 weakened_marks=3 simp_calls=1"),
    ("own old value in kw through x tree", 3, "today",
     Baseline, Unchanged,
     "visits=222 differences=0 selections=0 reselections=0 applications=0 instances=0 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=29"),
    ("own old value through x spine", 3, "own_old",
     Baseline, Not_Checked,
     "visits=51 differences=0 selections=6 reselections=0 applications=4 instances=4 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=3 simp_calls=1"),
    ("own old value through x spine", 3, "today",
     Baseline, Unchanged,
     "visits=76 differences=0 selections=0 reselections=0 applications=0 instances=0 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=7"),
    ("own old value through x spine", 6, "own_old",
     Baseline, Not_Checked,
     "visits=66 differences=0 selections=9 reselections=0 applications=7 instances=7 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=6 simp_calls=1"),
    ("own old value through x spine", 6, "today",
     Baseline, Unchanged,
     "visits=118 differences=0 selections=0 reselections=0 applications=0 instances=0 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=13"),
    ("own old value through x tree", 2, "own_old",
     Baseline, Not_Checked,
     "visits=150 differences=0 selections=9 reselections=0 applications=7 instances=7 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=3 simp_calls=1"),
    ("own old value through x tree", 2, "today",
     Baseline, Unchanged,
     "visits=175 differences=0 selections=0 reselections=0 applications=0 instances=0 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=7"),
    ("own old value through x tree", 3, "own_old",
     Baseline, Not_Checked,
     "visits=302 differences=0 selections=17 reselections=0 applications=15 instances=15 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=7 simp_calls=1"),
    ("own old value through x tree", 3, "today",
     Baseline, Unchanged,
     "visits=363 differences=0 selections=0 reselections=0 applications=0 instances=0 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=15"),
    ("own old value in kw through y spine", 3, "own_old+kw",
     Baseline, Not_Checked,
     "visits=67 differences=3 selections=12 reselections=0 applications=10 instances=7 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=3 simp_calls=1"),
    ("own old value in kw through y spine", 3, "today",
     Baseline, Unchanged,
     "visits=98 differences=0 selections=0 reselections=0 applications=0 instances=0 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=13"),
    ("own old value in kw through y spine", 6, "own_old+kw",
     Baseline, Not_Checked,
     "visits=127 differences=6 selections=21 reselections=0 applications=19 instances=13 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=6 simp_calls=1"),
    ("own old value in kw through y spine", 6, "today",
     Baseline, Unchanged,
     "visits=191 differences=0 selections=0 reselections=0 applications=0 instances=0 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=25"),
    ("own old value in kw through y tree", 2, "own_old+kw",
     Baseline, Not_Checked,
     "visits=79 differences=3 selections=15 reselections=0 applications=13 instances=8 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=3 simp_calls=1"),
    ("own old value in kw through y tree", 2, "today",
     Baseline, Unchanged,
     "visits=110 differences=0 selections=0 reselections=0 applications=0 instances=0 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=13"),
    ("own old value in kw through y tree", 3, "own_old+kw",
     Baseline, Not_Checked,
     "visits=175 differences=7 selections=31 reselections=0 applications=29 instances=18 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=7 simp_calls=1"),
    ("own old value in kw through y tree", 3, "today",
     Baseline, Unchanged,
     "visits=250 differences=0 selections=0 reselections=0 applications=0 instances=0 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=29"),
    ("cycle in kw through x spine", 3, "cyc+kw",
     Baseline, Not_Checked,
     "visits=184 differences=3 selections=15 reselections=0 applications=16 instances=10 \
      \combinations=0 restarts=3 refused_starts=0 weakened_marks=3 simp_calls=1"),
    ("cycle in kw through x spine", 3, "today",
     Baseline, Unchanged,
     "visits=143 differences=0 selections=0 reselections=0 applications=0 instances=0 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=13"),
    ("cycle in kw through x spine", 6, "cyc+kw",
     Baseline, Not_Checked,
     "visits=370 differences=6 selections=36 reselections=0 applications=40 instances=19 \
      \combinations=0 restarts=6 refused_starts=0 weakened_marks=6 simp_calls=1"),
    ("cycle in kw through x spine", 6, "today",
     Baseline, Unchanged,
     "visits=236 differences=0 selections=0 reselections=0 applications=0 instances=0 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=25"),
    ("cycle in kw through x tree", 2, "cyc+kw",
     Baseline, Not_Checked,
     "visits=99 differences=3 selections=22 reselections=0 applications=21 instances=9 \
      \combinations=0 restarts=1 refused_starts=0 weakened_marks=3 simp_calls=1"),
    ("cycle in kw through x tree", 2, "today",
     Baseline, Unchanged,
     "visits=110 differences=0 selections=0 reselections=0 applications=0 instances=0 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=13"),
    ("cycle in kw through x tree", 3, "cyc+kw",
     Baseline, Not_Checked,
     "visits=275 differences=7 selections=58 reselections=0 applications=59 instances=21 \
      \combinations=0 restarts=3 refused_starts=0 weakened_marks=7 simp_calls=1"),
    ("cycle in kw through x tree", 3, "today",
     Baseline, Unchanged,
     "visits=250 differences=0 selections=0 reselections=0 applications=0 instances=0 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=29"),
    ("cycle through x spine", 3, "cyc",
     Baseline, Not_Checked,
     "visits=76 differences=0 selections=6 reselections=0 applications=7 instances=7 \
      \combinations=0 restarts=3 refused_starts=0 weakened_marks=3 simp_calls=1"),
    ("cycle through x spine", 3, "today",
     Baseline, Unchanged,
     "visits=104 differences=0 selections=0 reselections=0 applications=0 instances=0 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=7"),
    ("cycle through x spine", 6, "cyc",
     Baseline, Not_Checked,
     "visits=100 differences=0 selections=9 reselections=0 applications=13 instances=13 \
      \combinations=0 restarts=6 refused_starts=0 weakened_marks=6 simp_calls=1"),
    ("cycle through x spine", 6, "today",
     Baseline, Unchanged,
     "visits=158 differences=0 selections=0 reselections=0 applications=0 instances=0 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=13"),
    ("cycle through x tree", 2, "cyc",
     Baseline, Not_Checked,
     "visits=223 differences=0 selections=9 reselections=0 applications=10 instances=10 \
      \combinations=0 restarts=3 refused_starts=0 weakened_marks=3 simp_calls=1"),
    ("cycle through x tree", 2, "today",
     Baseline, Unchanged,
     "visits=251 differences=0 selections=0 reselections=0 applications=0 instances=0 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=7"),
    ("cycle through x tree", 3, "cyc",
     Baseline, Not_Checked,
     "visits=451 differences=0 selections=17 reselections=0 applications=22 instances=22 \
      \combinations=0 restarts=7 refused_starts=0 weakened_marks=7 simp_calls=1"),
    ("cycle through x tree", 3, "today",
     Baseline, Unchanged,
     "visits=519 differences=0 selections=0 reselections=0 applications=0 instances=0 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=15"),
    ("cjx_X in kw through x spine", 3, "cjxX+kw",
     Baseline, Not_Checked,
     "visits=73 differences=3 selections=17 reselections=2 applications=13 instances=7 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=3 simp_calls=1"),
    ("cjx_X in kw through x spine", 3, "today",
     Baseline, Unchanged,
     "visits=95 differences=0 selections=0 reselections=0 applications=0 instances=0 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=13"),
    ("cjx_X in kw through x spine", 6, "cjxX+kw",
     Baseline, Not_Checked,
     "visits=193 differences=6 selections=41 reselections=5 applications=34 instances=13 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=6 simp_calls=1"),
    ("cjx_X in kw through x spine", 6, "today",
     Baseline, Unchanged,
     "visits=185 differences=0 selections=0 reselections=0 applications=0 instances=0 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=25"),
    ("cjx_X in kw through x tree", 2, "cjxX+kw",
     Baseline, Not_Checked,
     "visits=99 differences=3 selections=23 reselections=1 applications=20 instances=8 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=3 simp_calls=1"),
    ("cjx_X in kw through x tree", 2, "today",
     Baseline, Unchanged,
     "visits=107 differences=0 selections=0 reselections=0 applications=0 instances=0 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=13"),
    ("cjx_X in kw through x tree", 3, "cjxX+kw",
     Baseline, Not_Checked,
     "visits=275 differences=7 selections=61 reselections=3 applications=56 instances=18 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=7 simp_calls=1"),
    ("cjx_X in kw through x tree", 3, "today",
     Baseline, Unchanged,
     "visits=243 differences=0 selections=0 reselections=0 applications=0 instances=0 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=29"),
    ("cjx_X through x spine", 3, "cjxX",
     Baseline, Not_Checked,
     "visits=76 differences=0 selections=9 reselections=3 applications=4 instances=4 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=3 simp_calls=1"),
    ("cjx_X through x spine", 3, "today",
     Baseline, Unchanged,
     "visits=101 differences=0 selections=0 reselections=0 applications=0 instances=0 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=7"),
    ("cjx_X through x spine", 6, "cjxX",
     Baseline, Not_Checked,
     "visits=100 differences=0 selections=15 reselections=6 applications=7 instances=7 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=6 simp_calls=1"),
    ("cjx_X through x spine", 6, "today",
     Baseline, Unchanged,
     "visits=152 differences=0 selections=0 reselections=0 applications=0 instances=0 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=13"),
    ("cjx_X through x tree", 2, "cjxX",
     Baseline, Not_Checked,
     "visits=223 differences=0 selections=12 reselections=3 applications=7 instances=7 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=3 simp_calls=1"),
    ("cjx_X through x tree", 2, "today",
     Baseline, Unchanged,
     "visits=248 differences=0 selections=0 reselections=0 applications=0 instances=0 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=7"),
    ("cjx_X through x tree", 3, "cjxX",
     Baseline, Not_Checked,
     "visits=451 differences=0 selections=24 reselections=7 applications=15 instances=15 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=7 simp_calls=1"),
    ("cjx_X through x tree", 3, "today",
     Baseline, Unchanged,
     "visits=512 differences=0 selections=0 reselections=0 applications=0 instances=0 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=15"),
    ("cjx_X with a failing condition through y spine", 3, "Xf(hq y)",
     Differs
       "ru kK (cjx (atm 962) (cjx (atm 961) (cjx (atm 961) c))) z", Unchanged,
     "visits=182 differences=0 selections=5 reselections=1 applications=2 instances=2 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=8"),
    ("cjx_X with a failing condition through y spine", 3, "Xnf(hq y')",
     Baseline, Unchanged,
     "visits=379 differences=0 selections=9 reselections=3 applications=4 instances=4 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=14"),
    ("cjx_X with a failing condition through y spine", 3, "today",
     Baseline, Unchanged,
     "visits=176 differences=0 selections=0 reselections=0 applications=0 instances=0 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=7"),
    ("cjx_X with a failing condition through y spine", 3, "today hq",
     Baseline, Unchanged,
     "visits=179 differences=0 selections=0 reselections=0 applications=0 instances=0 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=7"),
    ("cjx_X with a failing condition through y spine", 3, "today hqn",
     Baseline, Unchanged,
     "visits=179 differences=0 selections=0 reselections=0 applications=0 instances=0 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=7"),
    ("cjx_X with a failing condition through y spine", 6, "Xf(hq y)",
     Differs
       "ru kK (cjx (atm 962) (cjx (atm 961) (cjx (atm 961) (cjx (atm 961) (cjx (atm 961) (cjx (atm \
        \961) c)))))) z", Unchanged,
     "visits=284 differences=0 selections=5 reselections=1 applications=2 instances=2 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=14"),
    ("cjx_X with a failing condition through y spine", 6, "Xnf(hq y')",
     Baseline, Unchanged,
     "visits=1030 differences=0 selections=15 reselections=6 applications=7 instances=7 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=44"),
    ("cjx_X with a failing condition through y spine", 6, "today",
     Baseline, Unchanged,
     "visits=347 differences=0 selections=0 reselections=0 applications=0 instances=0 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=13"),
    ("cjx_X with a failing condition through y spine", 6, "today hq",
     Baseline, Unchanged,
     "visits=353 differences=0 selections=0 reselections=0 applications=0 instances=0 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=13"),
    ("cjx_X with a failing condition through y spine", 6, "today hqn",
     Baseline, Unchanged,
     "visits=353 differences=0 selections=0 reselections=0 applications=0 instances=0 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=13"),
    ("cjx_X with a failing condition through y tree", 2, "Xf(hq y)",
     Differs
       "ru kK (cjx (atm 962) (pr2 (cjx (atm 961) (pr2 y1 y2)) (cjx (atm 961) (pr2 y3 y4)))) z",
     Unchanged,
     "visits=194 differences=0 selections=5 reselections=1 applications=2 instances=2 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=8"),
    ("cjx_X with a failing condition through y tree", 2, "Xnf(hq y')",
     Baseline, Unchanged,
     "visits=377 differences=0 selections=12 reselections=3 applications=7 instances=5 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=12"),
    ("cjx_X with a failing condition through y tree", 2, "today",
     Baseline, Unchanged,
     "visits=188 differences=0 selections=0 reselections=0 applications=0 instances=0 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=7"),
    ("cjx_X with a failing condition through y tree", 2, "today hq",
     Baseline, Unchanged,
     "visits=191 differences=0 selections=0 reselections=0 applications=0 instances=0 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=7"),
    ("cjx_X with a failing condition through y tree", 2, "today hqn",
     Baseline, Unchanged,
     "visits=191 differences=0 selections=0 reselections=0 applications=0 instances=0 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=7"),
    ("cjx_X with a failing condition through y tree", 3, "Xf(hq y)",
     Differs
       "ru kK (cjx (atm 962) (pr2 (cjx (atm 961) (pr2 (cjx (atm 961) (pr2 y1 y2)) (cjx (atm 961) \
        \(pr2 y3 y4)))) (cjx (atm 961) (pr2 (cjx (atm 961) (pr2 y5 y6)) (cjx (atm 961) (pr2 y7 \
        \y8)))))) z", Unchanged,
     "visits=346 differences=0 selections=5 reselections=1 applications=2 instances=2 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=16"),
    ("cjx_X with a failing condition through y tree", 3, "Xnf(hq y')",
     Baseline, Unchanged,
     "visits=1037 differences=0 selections=24 reselections=7 applications=15 instances=11 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=36"),
    ("cjx_X with a failing condition through y tree", 3, "today",
     Baseline, Unchanged,
     "visits=432 differences=0 selections=0 reselections=0 applications=0 instances=0 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=15"),
    ("cjx_X with a failing condition through y tree", 3, "today hq",
     Baseline, Unchanged,
     "visits=439 differences=0 selections=0 reselections=0 applications=0 instances=0 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=15"),
    ("cjx_X with a failing condition through y tree", 3, "today hqn",
     Baseline, Unchanged,
     "visits=439 differences=0 selections=0 reselections=0 applications=0 instances=0 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=15"),
    ("chf in kw through x spine", 3, "chf+kw",
     Baseline, Unchanged,
     "visits=49 differences=0 selections=9 reselections=0 applications=12 instances=9 \
      \combinations=0 restarts=5 refused_starts=0 weakened_marks=0 simp_calls=1"),
    ("chf in kw through x spine", 3, "today",
     Baseline, Unchanged,
     "visits=116 differences=0 selections=0 reselections=0 applications=0 instances=0 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=16"),
    ("chf in kw through x spine", 6, "chf+kw",
     Baseline, Unchanged,
     "visits=91 differences=0 selections=15 reselections=0 applications=24 instances=18 \
      \combinations=0 restarts=11 refused_starts=0 weakened_marks=0 simp_calls=1"),
    ("chf in kw through x spine", 6, "today",
     Baseline, Unchanged,
     "visits=227 differences=0 selections=0 reselections=0 applications=0 instances=0 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=31"),
    ("chf in kw through x tree", 2, "chf+kw",
     Baseline, Unchanged,
     "visits=61 differences=0 selections=12 reselections=0 applications=14 instances=9 \
      \combinations=0 restarts=4 refused_starts=0 weakened_marks=0 simp_calls=1"),
    ("chf in kw through x tree", 2, "today",
     Baseline, Unchanged,
     "visits=128 differences=0 selections=0 reselections=0 applications=0 instances=0 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=16"),
    ("chf in kw through x tree", 3, "chf+kw",
     Baseline, Unchanged,
     "visits=133 differences=0 selections=24 reselections=0 applications=32 instances=21 \
      \combinations=0 restarts=10 refused_starts=0 weakened_marks=0 simp_calls=1"),
    ("chf in kw through x tree", 3, "today",
     Baseline, Unchanged,
     "visits=292 differences=0 selections=0 reselections=0 applications=0 instances=0 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=36"),
    ("hypothesis pa x on y, through x spine", 3, "hyp_G",
     Baseline, Unchanged,
     "visits=210 differences=0 selections=12 reselections=3 applications=15 instances=9 \
      \combinations=3 restarts=8 refused_starts=0 weakened_marks=0 simp_calls=1"),
    ("hypothesis pa x on y, through x spine", 3, "today",
     Baseline, Unchanged,
     "visits=278 differences=0 selections=0 reselections=0 applications=0 instances=0 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=19"),
    ("hypothesis pa x on y, through x spine", 6, "hyp_G",
     Baseline, Unchanged,
     "visits=405 differences=0 selections=21 reselections=6 applications=30 instances=18 \
      \combinations=6 restarts=17 refused_starts=0 weakened_marks=0 simp_calls=1"),
    ("hypothesis pa x on y, through x spine", 6, "today",
     Baseline, Unchanged,
     "visits=551 differences=0 selections=0 reselections=0 applications=0 instances=0 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=37"),
    ("hypothesis pa x on y, through x tree", 2, "hyp_G",
     Baseline, Unchanged,
     "visits=222 differences=0 selections=15 reselections=3 applications=17 instances=9 \
      \combinations=3 restarts=7 refused_starts=0 weakened_marks=0 simp_calls=1"),
    ("hypothesis pa x on y, through x tree", 2, "today",
     Baseline, Unchanged,
     "visits=290 differences=0 selections=0 reselections=0 applications=0 instances=0 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=19"),
    ("hypothesis pa x on y, through x tree", 3, "hyp_G",
     Baseline, Unchanged,
     "visits=498 differences=0 selections=31 reselections=7 applications=39 instances=21 \
      \combinations=7 restarts=17 refused_starts=0 weakened_marks=0 simp_calls=1"),
    ("hypothesis pa x on y, through x tree", 3, "today",
     Baseline, Unchanged,
     "visits=670 differences=0 selections=0 reselections=0 applications=0 instances=0 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=43"),
    ("own value of uvv, through its argument spine", 3, "uvv",
     Baseline, Not_Checked,
     "visits=34 differences=0 selections=9 reselections=0 applications=7 instances=6 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=3 simp_calls=1"),
    ("own value of uvv, through its argument spine", 3, "today",
     Baseline, Unchanged,
     "visits=50 differences=0 selections=0 reselections=0 applications=0 instances=0 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=4"),
    ("own value of uvv, through its argument spine", 6, "uvv",
     Baseline, Not_Checked,
     "visits=61 differences=0 selections=15 reselections=0 applications=13 instances=12 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=6 simp_calls=1"),
    ("own value of uvv, through its argument spine", 6, "today",
     Baseline, Unchanged,
     "visits=95 differences=0 selections=0 reselections=0 applications=0 instances=0 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=7"),
    ("own value of uvv, through its argument tree", 2, "uvv",
     Baseline, Not_Checked,
     "visits=46 differences=0 selections=12 reselections=0 applications=10 instances=6 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=3 simp_calls=1"),
    ("own value of uvv, through its argument tree", 2, "today",
     Baseline, Unchanged,
     "visits=62 differences=0 selections=0 reselections=0 applications=0 instances=0 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=4"),
    ("own value of uvv, through its argument tree", 3, "uvv",
     Baseline, Not_Checked,
     "visits=98 differences=0 selections=24 reselections=0 applications=22 instances=14 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=7 simp_calls=1"),
    ("own value of uvv, through its argument tree", 3, "today",
     Baseline, Unchanged,
     "visits=138 differences=0 selections=0 reselections=0 applications=0 instances=0 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=8"),
    ("M_K' in kw spine", 3, "MKp+kw",
     Baseline, Unchanged,
     "visits=266 differences=2 selections=10 reselections=1 applications=7 instances=5 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=2"),
    ("M_K' in kw spine", 3, "today",
     Baseline, Unchanged,
     "visits=283 differences=0 selections=0 reselections=0 applications=0 instances=0 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=23"),
    ("M_K' in kw spine", 6, "MKp+kw",
     Baseline, Unchanged,
     "visits=374 differences=2 selections=16 reselections=1 applications=13 instances=8 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=2"),
    ("M_K' in kw spine", 6, "today",
     Baseline, Unchanged,
     "visits=460 differences=0 selections=0 reselections=0 applications=0 instances=0 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=47"),
    ("M_K' in kw tree", 2, "MKp+kw",
     Baseline, Unchanged,
     "visits=139 differences=2 selections=14 reselections=1 applications=11 instances=6 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=1"),
    ("M_K' in kw tree", 2, "today",
     Baseline, Unchanged,
     "visits=194 differences=0 selections=0 reselections=0 applications=0 instances=0 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=25"),
    ("M_K' in kw tree", 3, "MKp+kw",
     Baseline, Unchanged,
     "visits=315 differences=2 selections=26 reselections=1 applications=23 instances=12 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=1"),
    ("M_K' in kw tree", 3, "today",
     Baseline, Unchanged,
     "visits=446 differences=0 selections=0 reselections=0 applications=0 instances=0 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=57"),
    ("a choice after the existing descent spine", 3, "MKp",
     Baseline, Unchanged,
     "visits=123 differences=3 selections=9 reselections=3 applications=4 instances=3 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=6"),
    ("a choice after the existing descent spine", 3, "M+MKp",
     Baseline, Unchanged,
     "visits=95 differences=0 selections=9 reselections=3 applications=7 instances=3 \
      \combinations=3 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=5"),
    ("a choice after the existing descent spine", 3, "today",
     Baseline, Unchanged,
     "visits=94 differences=0 selections=0 reselections=0 applications=0 instances=0 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=12"),
    ("a choice after the existing descent spine", 6, "MKp",
     Baseline, Unchanged,
     "visits=399 differences=6 selections=15 reselections=6 applications=7 instances=6 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=21"),
    ("a choice after the existing descent spine", 6, "M+MKp",
     Baseline, Unchanged,
     "visits=197 differences=0 selections=15 reselections=6 applications=13 instances=6 \
      \combinations=6 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=11"),
    ("a choice after the existing descent spine", 6, "today",
     Baseline, Unchanged,
     "visits=190 differences=0 selections=0 reselections=0 applications=0 instances=0 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=24"),
    ("a choice after the existing descent tree", 2, "MKp",
     Baseline, Unchanged,
     "visits=138 differences=3 selections=12 reselections=3 applications=7 instances=2 \
      \combinations=1 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=5"),
    ("a choice after the existing descent tree", 2, "M+MKp",
     Baseline, Unchanged,
     "visits=92 differences=0 selections=12 reselections=3 applications=10 instances=2 \
      \combinations=4 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=4"),
    ("a choice after the existing descent tree", 2, "today",
     Baseline, Unchanged,
     "visits=106 differences=0 selections=0 reselections=0 applications=0 instances=0 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=12"),
    ("a choice after the existing descent tree", 3, "MKp",
     Baseline, Unchanged,
     "visits=434 differences=7 selections=24 reselections=7 applications=15 instances=5 \
      \combinations=2 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=17"),
    ("a choice after the existing descent tree", 3, "M+MKp",
     Baseline, Unchanged,
     "visits=214 differences=0 selections=24 reselections=7 applications=22 instances=5 \
      \combinations=9 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=10"),
    ("a choice after the existing descent tree", 3, "today",
     Baseline, Unchanged,
     "visits=250 differences=0 selections=0 reselections=0 applications=0 instances=0 \
      \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=28")];
  fun point (workload, n, members: member list) =
    let
      val base = the (find_first (fn m => #name m = "baseline") members);
      val base_result = the (#1 (run false (#ctxt base) (#goal base)));
      fun one (m: member) =
        if #name m = "baseline" then ()
        else
          let
            val name = workload ^ " " ^ string_of_int n ^ " " ^ #name m;
            val (result, second, counts_expected) =
              (case find_first (fn (w, k, mem, _, _, _) => w = workload andalso k = n andalso
                  mem = #name m) expected of
                SOME (_, _, _, r, s, cs) => (r, s, cs)
              | NONE => error ("no expected values for " ^ name));
            val flag = not (String.isPrefix "today" (#name m));
            val (res, steps, counts) =
              Extended_Cong_Test.capture name (fn () => run flag (#ctxt m) (#goal m));
            val u = (case res of SOME u => u | NONE => error (name ^ ": the step limit"));
            val steps_ok = not flag orelse #2 (run false (#ctxt m) (#goal m)) = steps;
            val ok_result =
              (case result of
                Baseline => norm (inner u) aconv norm (inner base_result)
              | Differs s => text (#ctxt m) u = s);
            val second_ok =
              (case second of
                Not_Checked => true
              | Unchanged =>
                  (case #1 (run flag (#ctxt m) u) of
                    SOME u' => norm u' aconv norm u
                  | NONE => false));
          in
            Extended_Cong_Test.check (name ^ ": the result") ok_result (fn () =>
              "got " ^ text (#ctxt m) u ^ "; the baseline " ^ text (#ctxt m) base_result);
            Extended_Cong_Test.check (name ^ ": a second call") second_ok
              (K "a second call changes the result");
            Extended_Cong_Test.check (name ^ ": the steps without the debug comparison")
              steps_ok (K "the debug comparison changes the steps counted");
            Extended_Cong_Test.check_text (name ^ ": the counters") counts_expected
              (counters counts)
          end;
    in List.app one members end;
in
  val _ =
    workloads ctxt0 ([3, 6], [2, 3]) |> List.app (fn (w, sizes, members) =>
      List.app (fn n => point (w, n, members n)) sizes);
end
\<close>


section \<open>The arrival forms: one node, its arguments in two forms\<close>

text \<open>In each pair the two results differ, as the design says for these shapes; a second call
  on the result of the unsimplified form completes the rewriting where the weakened mark was
  given.\<close>

ML \<open>
local
  open Nested_Test;
  val ctxt0 = \<^context>;
  fun ctx bs = Extended_Cong_Test.include_bundles bs ctxt0;
  (*one side: the node t gives e; a second call gives second (NONE: unchanged); the counters*)
  fun side name ctxt t e second counts_expected =
    let
      val (res, _, counts) = Extended_Cong_Test.capture name (fn () => run true ctxt t);
      val u = (case res of SOME u => u | NONE => error (name ^ ": the step limit"));
      val (res2, _, _) = run true ctxt u;
      val second_got =
        (case res2 of SOME u' => if norm u' aconv norm u then NONE else SOME u' | NONE => SOME u);
    in
      Extended_Cong_Test.check_text (name ^ ": the result") (text ctxt e) (text ctxt u);
      Extended_Cong_Test.check_text (name ^ ": a second call")
        (case second of NONE => "unchanged" | SOME s => text ctxt s)
        (case second_got of NONE => "unchanged" | SOME s => text ctxt s);
      Extended_Cong_Test.check_text (name ^ ": the counters") counts_expected (counters counts);
      u
    end;
  fun pair name bundles (tA, eA, sA, cA) (tB, eB, sB, cB) =
    let
      val ctxt = ctx bundles;
      val uA = side (name ^ ", arguments unsimplified") ctxt tA eA sA cA;
      val uB = side (name ^ ", arguments simplified") ctxt tB eB sB cB;
    in
      Extended_Cong_Test.check (name ^ ": the two results differ") (not (uA aconv uB))
        (K "equal")
    end;
in

val _ = pair "the existing descent, then a rule that freezes x" ["arrival_NK"]
  (\<^term>\<open>eqs kK (mults (fst (kK, hH)) (atm 991) (atm 993)) z\<close>,
   \<^term>\<open>eqs kK (mults kK (atm 992) (atm 994)) z\<close>, NONE,
   "visits=135 differences=0 selections=5 reselections=1 applications=2 instances=2 \
   \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=1")
  (\<^term>\<open>eqs kK (mults kK (atm 991) (atm 993)) z\<close>,
   \<^term>\<open>eqs kK (mults kK (atm 991) (atm 994)) z\<close>, NONE,
   "visits=56 differences=0 selections=4 reselections=0 applications=2 instances=2 \
   \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=1");

val _ = pair "an argument walked early because a read argument's rewriting names its new value"
  ["arrival_cj2"]
  (\<^term>\<open>eqs kK (cj2 (atm 961) (atm 963)) z\<close>, \<^term>\<open>eqs kK (cj2 (atm 962) (atm 964)) z\<close>, NONE,
   "visits=101 differences=0 selections=5 reselections=1 applications=3 instances=2 \
   \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=1")
  (\<^term>\<open>eqs kK (cj2 (atm 962) (atm 963)) z\<close>, \<^term>\<open>eqs kK (cj2 (atm 962) (atm 963)) z\<close>, NONE,
   "visits=32 differences=0 selections=4 reselections=0 applications=2 instances=0 \
   \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=1");

val _ = pair "x walked under pa of its arrived value" ["arrival_own_old"]
  (\<^term>\<open>eqs kK (mults kK (atm 51) (atm 59)) z\<close>, \<^term>\<open>eqs kK (mults kK (atm 52) (atm 59)) z\<close>,
   SOME \<^term>\<open>eqs kK (mults kK (atm 55) (atm 59)) z\<close>,
   "visits=74 differences=0 selections=4 reselections=0 applications=2 instances=2 \
   \combinations=0 restarts=0 refused_starts=0 weakened_marks=1 simp_calls=2")
  (\<^term>\<open>eqs kK (mults kK (atm 52) (atm 59)) z\<close>, \<^term>\<open>eqs kK (mults kK (atm 55) (atm 59)) z\<close>,
   NONE,
   "visits=75 differences=0 selections=4 reselections=0 applications=2 instances=2 \
   \combinations=0 restarts=0 refused_starts=0 weakened_marks=1 simp_calls=2");

val _ = pair "the cycle rule, y changes after x was walked under pa y" ["arrival_cyc"]
  (\<^term>\<open>eqs kK (cyc (atm 917) (atm 915)) z\<close>, \<^term>\<open>eqs kK (cyc (atm 917) (atm 916)) z\<close>,
   SOME \<^term>\<open>eqs kK (cyc (atm 918) (atm 916)) z\<close>,
   "visits=105 differences=0 selections=4 reselections=0 applications=2 instances=2 \
   \combinations=0 restarts=0 refused_starts=0 weakened_marks=1 simp_calls=2")
  (\<^term>\<open>eqs kK (cyc (atm 917) (atm 916)) z\<close>, \<^term>\<open>eqs kK (cyc (atm 918) (atm 916)) z\<close>, NONE,
   "visits=106 differences=0 selections=4 reselections=0 applications=3 instances=2 \
   \combinations=0 restarts=1 refused_starts=0 weakened_marks=0 simp_calls=2");

val _ = pair "cjx_X, x walked under hq of y's arrived value" ["cjx_X_rules"]
  (\<^term>\<open>ru kK (cjx (atm 951) (atm 953)) z\<close>, \<^term>\<open>ru kK (cjx (atm 951) (atm 954)) z\<close>,
   SOME \<^term>\<open>ru kK (cjx (atm 952) (atm 954)) z\<close>,
   "visits=105 differences=0 selections=4 reselections=0 applications=2 instances=2 \
   \combinations=0 restarts=0 refused_starts=0 weakened_marks=1 simp_calls=2")
  (\<^term>\<open>ru kK (cjx (atm 951) (atm 954)) z\<close>, \<^term>\<open>ru kK (cjx (atm 952) (atm 954)) z\<close>, NONE,
   "visits=106 differences=0 selections=5 reselections=1 applications=2 instances=2 \
   \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=2");

val _ = pair "a refused start at a repeated term" ["arrival_pc2"]
  (\<^term>\<open>ru kK (pc2 (atm 931) (atm 933) (atm 935)) z\<close>,
   \<^term>\<open>ru kK (pc2 (atm 931) (atm 934) (atm 935)) z\<close>, NONE,
   "visits=126 differences=1 selections=6 reselections=2 applications=3 instances=3 \
   \combinations=0 restarts=0 refused_starts=1 weakened_marks=1 simp_calls=1")
  (\<^term>\<open>ru kK (pc2 (atm 932) (atm 933) (atm 935)) z\<close>,
   \<^term>\<open>ru kK (pc2 (atm 932) (atm 934) (atm 935)) z\<close>, NONE,
   "visits=126 differences=1 selections=6 reselections=2 applications=3 instances=3 \
   \combinations=0 restarts=0 refused_starts=1 weakened_marks=1 simp_calls=1");

val _ = pair "a later rule walks a read argument at another relation" ["arrival_h5"]
  (\<^term>\<open>ru kK (h5 (fst (kK, hH)) (atm 81)) z\<close>, \<^term>\<open>ru kK (h5 kK (atm 82)) z\<close>, NONE,
   "visits=59 differences=1 selections=6 reselections=2 applications=3 instances=2 \
   \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=1")
  (\<^term>\<open>ru kK (h5 kK (atm 81)) z\<close>, \<^term>\<open>ru kK (h5 kK (atm 83)) z\<close>, NONE,
   "visits=43 differences=0 selections=5 reselections=1 applications=2 instances=2 \
   \combinations=0 restarts=0 refused_starts=0 weakened_marks=0 simp_calls=1");

end
\<close>

end
