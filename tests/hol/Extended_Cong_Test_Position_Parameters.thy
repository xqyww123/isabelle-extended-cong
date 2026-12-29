(* The variables of a rule's relation that its left side lacks, where the relation of the position
   does not match but one entailment rule leads into it: that entailment rule determines them, for
   rewrite rules and extended congruence rules.  Several instances of one rule, their order and the
   choice among them; what is not used; relations taken as they are written; entailments between
   relations whose parameters are not in normal form; a subterm moved between positions of two
   relations; the limits that the README lists.  par k on the right side of a rule shows the value
   determined for k.  Most relations are the full relation and most heads constant functions, so
   that every lemma has a one-line proof; the definitions are not simp rules.  Any failing check
   fails the build. *)

theory Extended_Cong_Test_Position_Parameters
  imports Extended_Cong_Test_Examples Extended_Cong_Test_Selection Extended_Cong_Test_Marks
    Extended_Cong_Test_Entailment_Base
begin

section \<open>Two sides of a threshold\<close>

text \<open>\<open>same k\<close>: on one side of \<open>Suc k\<close>; \<open>down k\<close>: the same, and not greater.  The left side of
  \<open>step\<close> does not show \<open>k\<close>.\<close>

definition same :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where "same k x y \<longleftrightarrow> ((x \<le> Suc k) = (y \<le> Suc k))"
definition down :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where "down k x y \<longleftrightarrow> y \<le> x \<and> same k x y"

lemma down_preorder [simplifier_relation]: "partial_preordering (down k)"
  by unfold_locales (auto simp: down_def same_def intro: order_trans)

lemma same_equiv [simplifier_relation]: "equivp (same k)"
  by (auto intro!: equivpI reflpI sympI transpI simp: same_def)

lemma weaken [cong entailment]: "down k x y \<Longrightarrow> same k x y"
  by (simp add: down_def)

lemma step: "down k (Suc 0) 0"
  by (simp add: down_def same_def)

lemma fixed: "same k (Suc 0) 0"
  by (simp add: step [where k = k])

lemma composed: "same k (Suc 0) 0"
  by (simp add: weaken [OF step])

lemma inferred: "same k (Suc 0) 0"
  by (simp add: step)


section \<open>Vocabulary\<close>

text \<open>\<open>dn\<close>, \<open>sm\<close>, \<open>co\<close>, \<open>dn2\<close> have numbers for parameters; \<open>rd\<close>, \<open>cv\<close> a list, as reduction and
  conversion have a context; \<open>rds\<close> a set.\<close>

definition dn :: "nat \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where "dn k x y \<longleftrightarrow> True"
definition sm :: "nat \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where "sm k x y \<longleftrightarrow> True"
definition co :: "nat \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where "co k x y \<longleftrightarrow> True"
definition dn2 :: "nat \<Rightarrow> nat \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where "dn2 k j x y \<longleftrightarrow> True"
definition rd :: "'a list \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where "rd G x y \<longleftrightarrow> True"
definition cv :: "'a list \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where "cv G x y \<longleftrightarrow> True"
definition rds :: "'a set \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where "rds S x y \<longleftrightarrow> True"

lemma equivps: "equivp (dn k)" "equivp (sm k)" "equivp (co k)" "equivp (dn2 k j)" "equivp (rd G)"
  "equivp (cv G)" "equivp (rds S)"
  by (simp_all add: equivp_def fun_eq_iff dn_def sm_def co_def dn2_def rd_def cv_def rds_def)

text \<open>\<open>ok i\<close>: conditions told apart by \<open>i\<close>.  One is provable where \<open>ok_I\<close> for this \<open>i\<close> is a simp
  rule, or where it is assumed.\<close>

definition ok :: "nat \<Rightarrow> 'a \<Rightarrow> bool" where "ok i x \<longleftrightarrow> True"
definition par :: "'a \<Rightarrow> int" where "par x = 0"
definition fp :: "nat \<Rightarrow> nat" where "fp k = k"
definition qf :: "int \<Rightarrow> int" where "qf x = 0"
definition qg :: "int \<Rightarrow> int \<Rightarrow> int" where "qg x y = 0"
definition qj :: "nat \<Rightarrow> int" where "qj j = 0"
definition ql :: "int \<Rightarrow> int \<Rightarrow> int" where "ql A x = 0"
definition qn :: "int \<Rightarrow> int" where "qn x = 0"
definition qa :: "nat \<Rightarrow> nat \<Rightarrow> int \<Rightarrow> int" where "qa k j x = x"
definition qu :: "nat \<Rightarrow> int \<Rightarrow> int" where "qu k x = 0"
definition qd :: "nat \<Rightarrow> int \<Rightarrow> int" where "qd k x = 0"
definition qs :: "int \<Rightarrow> int" where "qs x = 0"
definition qt :: "int \<Rightarrow> int" where "qt x = 0"

lemma ok_I: "ok i x"
  by (simp add: ok_def)

text \<open>Rewrite rules.  \<open>dn_par_if\<close> has a condition on the parameter, \<open>dn_par_pP\<close> one without it, and
  \<open>dn_nest\<close>, \<open>dn_nest_qd\<close>, \<open>dn_nest_qu\<close> one that the same rule rewrites again.\<close>

lemma dn_par: "dn k (atm 1001) (par k)"
  and dn_par_if: "ok 4 k \<Longrightarrow> dn k (atm 1001) (par k)"
  and dn_par_pP: "pP (atm 1002) \<Longrightarrow> dn k (atm 1001) (par k)"
  and dn_nest: "sm 5 (qs x) (atm 1003) \<Longrightarrow> dn k (qs (qt x)) (atm 1003)"
  and dn_nest_qd: "sm 5 (qd 5 (qs x)) (atm 1003) \<Longrightarrow> dn k (qs (qt x)) (atm 1003)"
  and dn_nest_qu: "sm 5 (qu 6 (qs x)) (atm 1003) \<Longrightarrow> dn k (qs (qt x)) (atm 1003)"
  and dn_suc: "dn (Suc k) (atm 1001) (par k)"
  and sm_suc: "sm (Suc k) (atm 1001) (par k)"
  and sm_par: "sm k (atm 1004) (par k)"
  and sm_next: "ok 7 k \<Longrightarrow> sm k (atm 1001) (atm 1005)"
  and dn2_one: "dn2 k 1 (atm 1001) (par k)"
  and dn2_suc: "dn2 k (Suc 0) (atm 1001) (par k)"
  and dn2_qj: "dn2 k j (qj j) (par k)"
  and rd_par: "rd xs (atm 1001) (par xs)"
  and rd_nil: "rd ([] :: 'a list) (atm 1001) (atm 1006)"
  and rds_par: "rds S (atm 1001) (par S)"
  by (simp_all add: dn_def sm_def dn2_def rd_def rds_def)

lemma eqs_par: "eqs G (atm 1001) (par G)"
  and eqs_fst: "eqs (fst (kK, hH)) (atm 1001) (atm 1006)"
  and eqs_hS3: "eqs hS3 (atm 1001) (atm 1006)"
  and eqs_hS4: "eqs hS4 (atm 1001) (atm 1006)"
  and eqs_hS4_qf: "eqs hS4 (qf (atm 1002)) (atm 1006)"
  and apx_step: "apx (atm 1007) (atm 1008)"
  by (simp_all add: eqs_def apx_def atm_def par_def qf_def)

text \<open>Entailment rules.  In \<open>dj_sm_if\<close> the conclusion relation does not show \<open>j\<close>.\<close>

lemma dn_sm: "dn k x y \<Longrightarrow> sm k x y"
  and dn_sm_if: "ok 2 k \<Longrightarrow> dn k x y \<Longrightarrow> sm k x y"
  and dS_sm: "dn (Suc k) x y \<Longrightarrow> sm k x y"
  and dS_sm_if: "ok 3 k \<Longrightarrow> dn (Suc k) x y \<Longrightarrow> sm k x y"
  and dj_sm_if: "ok 6 (j, k) \<Longrightarrow> dn j x y \<Longrightarrow> sm k x y"
  and dn_fp: "dn k x y \<Longrightarrow> sm (fp k) x y"
  and dS_dn: "dn (Suc k) x y \<Longrightarrow> dn k x y"
  and dn_co: "dn k x y \<Longrightarrow> co k x y"
  and sm_co: "sm k x y \<Longrightarrow> co k x y"
  and dn2_one_sm: "dn2 k 1 x y \<Longrightarrow> sm k x y"
  and dn2_suc_sm: "dn2 k (Suc k) x y \<Longrightarrow> sm k x y"
  and rd_cv: "rd xs x y \<Longrightarrow> cv xs x y"
  and rds_cv: "rds (set xs) x y \<Longrightarrow> cv xs x y"
  and rds_cv_if: "ok 2 xs \<Longrightarrow> rds (set xs) x y \<Longrightarrow> cv xs x y"
  and eqs_sub: "subgrp H G \<Longrightarrow> eqs H x y \<Longrightarrow> eqs G x y"
  by (simp_all add: dn_def sm_def co_def cv_def eqs_def)

text \<open>Congruence rules.  \<open>qn_sm\<close> computes the parameter of its argument, and \<open>qn_sm_Suc\<close> writes it
  as the simplifier leaves it; \<open>qa_sm\<close> assumes an equation for the parameter.\<close>

lemma qf_dn: "dn k x x' \<Longrightarrow> dn k (qf x) (qf x')"
  and qf_dn_if: "ok 4 k \<Longrightarrow> dn k x x' \<Longrightarrow> dn k (qf x) (qf x')"
  and qf_rd: "rd xs x x' \<Longrightarrow> rd xs (qf x) (qf x')"
  and qf_rd_nil: "rd ([] :: 'a list) x x' \<Longrightarrow> rd ([] :: 'a list) (qf x) (qf x')"
  and qf_eqs: "eqs G x x' \<Longrightarrow> eqs G (qf x) (qf x')"
  and qf_apx: "apx x x' \<Longrightarrow> apx (qf x) (qf x')"
  and qg_dn: "dn k x x' \<Longrightarrow> dn k y y' \<Longrightarrow> dn k (qg x y) (qg x' y')"
  and qg_cv: "cv as x x' \<Longrightarrow> cv as y y' \<Longrightarrow> cv as (qg x y) (qg x' y')"
  and qg_apx: "apx x x' \<Longrightarrow> apx y y' \<Longrightarrow> apx (qg x y) (qg x' y')"
  and qg_ru1: "ru1 G x x' \<Longrightarrow> ru1 G (qg x y) (qg x' y)"
  and qg_ru2: "ru2 kK y y' \<Longrightarrow> ru2 kK (qg x y) (qg x y')"
  and ql_cv: "cv as a a' \<Longrightarrow> cv (a # as) x x' \<Longrightarrow> cv as (ql a x) (ql a' x')"
  and qn_sm: "sm (k + 1) x x' \<Longrightarrow> sm k (qn x) (qn x')"
  and qn_sm_Suc: "sm (Suc k) x x' \<Longrightarrow> sm k (qn x) (qn x')"
  and qa_sm: "(fp k = j \<Longrightarrow> sm (fp k) x x') \<Longrightarrow> sm (fp k) (qa k j x) (qa k j x')"
  and qu_sm: "k = k' \<Longrightarrow> sm k x x' \<Longrightarrow> qu k x = qu k' x'"
  and qd_dn: "k = k' \<Longrightarrow> dn k x x' \<Longrightarrow> qd k x = qd k' x'"
  by (simp_all add: dn_def sm_def rd_def cv_def qf_def qg_def qu_def qd_def eqs_def apx_def ru1_def
    ru2_def)

lemma ps_s_any: "cp y \<Longrightarrow> ru1 G y y' \<Longrightarrow> ru1 G (ps (atm 730) y) (ps (atm 730) y')"
  and pe_r_any: "eqs G x x' \<Longrightarrow> eqs G (pe x y) (pe x' y)"
  and pe_apx: "apx x x' \<Longrightarrow> eqs kK y y' \<Longrightarrow> apx (pe x y) (pe x' y')"
  by (simp_all add: ps_def pe_def ru1_def eqs_def apx_def)

text \<open>The left side shares a type variable with the relation, whose parameter it lacks.\<close>

lemma rd_par_elem: "rd (xs :: 'a list) (par (a :: 'a)) (atm 1006)"
  and qg_rd_elem: "rd (xs :: 'a list) y y' \<Longrightarrow> rd xs (qg (par (a :: 'a)) y) (qg (par a) y')"
  by (simp_all add: rd_def)

lemma if_ru: "b = b' \<Longrightarrow> (b' \<Longrightarrow> ru G x x') \<Longrightarrow> (\<not> b' \<Longrightarrow> ru G y y') \<Longrightarrow>
    ru G (if b then x else y) (if b' then x' else y')"
  and if_ru1: "b = b' \<Longrightarrow> (b' \<Longrightarrow> ru1 G x x') \<Longrightarrow> (\<not> b' \<Longrightarrow> ru1 G y y') \<Longrightarrow>
    ru1 G (if b then x else y) (if b' then x' else y')"
  and if_apx: "b = b' \<Longrightarrow> (b' \<Longrightarrow> apx x x') \<Longrightarrow> (\<not> b' \<Longrightarrow> apx y y') \<Longrightarrow>
    apx (if b then x else y) (if b' then x' else y')"
  by (auto simp: ru_def ru1_def apx_def)

lemma khs_back: "(hS3 = hS2 \<Longrightarrow> apx x x') \<Longrightarrow> apx (khs x) (khs x')"
  by (simp add: khs_def hS3_def)

text \<open>Steps of \<open>\<equiv>\<close> that move an argument.\<close>

lemma qa_step: "qa k j x = x"
  and qu_qd: "qu k x = qd k x"
  and qd_qu: "qd k x = qu k x"
  and qu_Suc: "qu (Suc k) x = qu k x"
  and qu_6: "qu 6 x = qu 5 x"
  by (simp_all add: qa_def qu_def qd_def)

declare equivps [simplifier_relation]

ML \<open>
structure Position_Parameters =
struct

open Extended_Cong_Test;

(*the attribute written as text on the theorems, in this order*)
fun declared text ths ctxt = fold (fn th => fn ctxt' => declare_in ctxt' text th) ths ctxt;
val entailments = declared "cong entailment";
fun congs R = declared ("cong " ^ quote R);

val assume_props = Extended_Cong_Test_HOL.assume_props;

(*simp leaves t as it is*)
fun unchanged name ctxt t conditions = probe name ctxt t (SOME t) conditions;

(*the same results with every one of the contexts*)
fun probes name ctxts t expect conditions =
  ctxts |> List.app (fn (what, ctxt) => probe (name ^ ": " ^ what) ctxt t (SOME expect) conditions);

end
\<close>


section \<open>One instance\<close>

ML \<open>
local
  open Position_Parameters;
  val ctxt0 = \<^context>;
  val at_n = \<^term>\<open>sm n (atm 1001) z\<close>;
  val at_n' = \<^term>\<open>sm n (par n) z\<close>;
  val qf_n = \<^term>\<open>sm n (qf (atm 1001)) z\<close>;
  val qf_n' = \<^term>\<open>sm n (qf (par n)) z\<close>;
in

(*one rule under binders whose congruence rule extends the parameter*)
val _ = probe "a rule used at three depths, each with the parameter of its position"
  (ctxt0 |> entailments @{thms rd_cv} |> congs "cv G" @{thms qg_cv ql_cv}
    |> add_simps @{thms rd_par})
  \<^term>\<open>cv (G :: int list) (qg (atm 1001) (ql A (qg (atm 1001) (ql B (atm 1001))))) z\<close>
  (SOME \<^term>\<open>cv (G :: int list) (qg (par G) (ql A (qg (par (A # G)) (ql B (par (B # A # G)))))) z\<close>) [];

(*the instance of qg_dn puts the arguments at dn n, where a rule of sm is not used*)
val _ = probe "a congruence rule: its arguments simplified at the relation of the instance"
  (ctxt0 |> entailments @{thms dn_sm} |> congs "dn k" @{thms qg_dn}
    |> add_simps @{thms dn_par sm_par})
  \<^term>\<open>sm n (qg (atm 1001) (atm 1004)) z\<close> (SOME \<^term>\<open>sm n (qg (par n) (atm 1004)) z\<close>) [];

(*a condition of the entailment rule*)
val _ =
  let
    val ctxt1 = entailments @{thms dn_sm_if} ctxt0;
    val proved = add_simps @{thms ok_I [where i = 2]};
    val rules =
      [("the rule", add_simps @{thms dn_par}),
       ("the rule with where", add_simps @{thms dn_par [where k = n]})];
    val cong_rules =
      [("the rule", congs "dn k" @{thms qf_dn}),
       ("the rule with where", congs "dn k" @{thms qf_dn [where k = n]})];
    fun all f = map (apsnd (fn g => f (g ctxt1)));
    val with_step = add_simps @{thms dn_par};
  in
    probes "a rewrite rule, the condition of the entailment rule provable"
      (all proved rules) at_n at_n' [];
    probes "a rewrite rule, the condition of the entailment rule not provable"
      (all I rules) at_n at_n [];
    probes "a congruence rule, the condition of the entailment rule provable"
      (all (proved o with_step) cong_rules) qf_n qf_n' [];
    probes "a congruence rule, the condition of the entailment rule not provable"
      (all with_step cong_rules) qf_n qf_n []
  end;

(*a type variable that occurs in the parameter only*)
val _ =
  let
    val ctxt =
      ctxt0 |> entailments @{thms rd_cv} |> congs "rd G" @{thms qf_rd} |> add_simps @{thms rd_par};
  in
    probe "a parameter whose type has a type variable, at a list of numbers" ctxt
      \<^term>\<open>cv (xs :: nat list) (atm 1001) z\<close> (SOME \<^term>\<open>cv (xs :: nat list) (par xs) z\<close>) [];
    probe "a parameter whose type has a type variable, at a list over a free type variable" ctxt
      \<^term>\<open>cv (xs :: 'b list) (atm 1001) z\<close> (SOME \<^term>\<open>cv (xs :: 'b list) (par xs) z\<close>) [];
    probe "a congruence rule with such a parameter" ctxt
      \<^term>\<open>cv (xs :: nat list) (qf (atm 1001)) z\<close>
      (SOME \<^term>\<open>cv (xs :: nat list) (qf (par xs)) z\<close>) []
  end;

(*the parameter [] has a type variable that the left side lacks, and no variable*)
val _ =
  let
    val ctxt = ctxt0 |> entailments @{thms rd_cv} |> add_simps @{thms rd_nil};
  in
    probe "a parameter that lacks only a type variable, at the rule's relation" ctxt
      \<^term>\<open>rd ([] :: nat list) (atm 1001) z\<close> (SOME \<^term>\<open>rd ([] :: nat list) (atm 1006) z\<close>) [];
    probe "a parameter that lacks only a type variable, through the entailment rule" ctxt
      \<^term>\<open>cv ([] :: nat list) (atm 1001) z\<close> (SOME \<^term>\<open>cv ([] :: nat list) (atm 1006) z\<close>) [];
    probe "a parameter that lacks only a type variable, with a congruence rule"
      (ctxt |> congs "rd []" @{thms qf_rd_nil}) \<^term>\<open>cv ([] :: nat list) (qf (atm 1001)) z\<close>
      (SOME \<^term>\<open>cv ([] :: nat list) (qf (atm 1006)) z\<close>) []
  end;

end
\<close>


section \<open>Several instances of a rewrite rule\<close>

ML \<open>
local
  open Position_Parameters;
  val ctxt0 = \<^context>;
  val t = \<^term>\<open>sm n (atm 1001) z\<close>;
  val at_n = SOME \<^term>\<open>sm n (par n) z\<close>;
  val at_Suc = SOME \<^term>\<open>sm n (par (Suc n)) z\<close>;
  fun with_par ents = ctxt0 |> entailments ents |> add_simps @{thms dn_par};
  fun with_par_if ents props =
    ctxt0 |> entailments ents |> add_simps @{thms dn_par_if} |> assume_props props;
  val ok_n = \<^term>\<open>ok 4 (n :: nat)\<close>;
  val ok_Suc = \<^term>\<open>ok 4 (Suc n)\<close>;
in

(*the order of the instances*)
val _ = probe "an entailment rule without conditions before a later one with a condition"
  (with_par @{thms dn_sm dS_sm_if} |> add_simps @{thms ok_I [where i = 3]}) t at_n [];
val _ = probe "an entailment rule without conditions before an earlier one with a condition"
  (with_par @{thms dS_sm_if dn_sm} |> add_simps @{thms ok_I [where i = 3]}) t at_n [];
val _ = probe "the later declared entailment rule first: dS_sm" (with_par @{thms dn_sm dS_sm}) t
  at_Suc [];
val _ = probe "the later declared entailment rule first: dn_sm" (with_par @{thms dS_sm dn_sm}) t
  at_n [];

(*the first instance fails*)
val _ = probe "the entailment condition of the first instance fails: the second, dn n"
  (with_par @{thms dn_sm_if dS_sm_if} |> add_simps @{thms ok_I [where i = 2]}) t at_n [];
val _ = probe "the entailment condition of the first instance fails: the second, dn (Suc n)"
  (with_par @{thms dS_sm_if dn_sm_if} |> add_simps @{thms ok_I [where i = 3]}) t at_Suc [];
val _ = probe "the rule's condition holds for the second instance only: dn n"
  (with_par_if @{thms dn_sm dS_sm} [ok_n]) t at_n [];
val _ = probe "the rule's condition holds for the second instance only: dn (Suc n)"
  (with_par_if @{thms dS_sm dn_sm} [ok_Suc]) t at_Suc [];

(*no instance rewrites; the next rule has a condition too, so that the simplifier tries the two in
  either order*)
val _ =
  let
    fun next_rule ents rules =
      ctxt0 |> entailments ents |> add_simps rules |> add_simps @{thms ok_I [where i = 7]};
    val e = \<^term>\<open>sm n (atm 1005) z\<close>;
  in
    probes "the rule's condition fails for both instances: the next rule"
      [("declared after it", next_rule @{thms dn_sm dS_sm} @{thms dn_par_if sm_next}),
       ("declared before it", next_rule @{thms dn_sm dS_sm} @{thms sm_next dn_par_if})] t e [];
    probes "the entailment conditions of both instances fail: the next rule"
      [("declared after it", next_rule @{thms dn_sm_if dS_sm_if} @{thms dn_par_if sm_next}),
       ("declared before it", next_rule @{thms dn_sm_if dS_sm_if} @{thms sm_next dn_par_if})] t e []
  end;

(*one call of the simplifier for t, one for the condition*)
val _ = unchanged "a condition that fails, the same for both instances: simplified once"
  (ctxt0 |> entailments @{thms dn_sm dS_sm} |> add_simps @{thms dn_par_pP}) t
  [eq_to "simp_calls" 2];
val _ = unchanged "a condition that fails: no entailment is proved for an instance left out"
  (ctxt0 |> entailments @{thms dS_sm_if dn_sm} |> add_simps @{thms dn_par_pP}) t
  [eq_to "simp_calls" 2, eq_to "condition_proofs" 0];

(*the condition of dn_nest is the same problem one level lower; the innermost is not provable*)
val _ =
  let
    val ctxt = ctxt0 |> entailments @{thms dn_sm dS_sm} |> add_simps @{thms dn_nest};
    fun nested d = \<^term>\<open>sm n\<close> $ (\<^term>\<open>qs\<close> $ funpow d (fn u => \<^term>\<open>qt\<close> $ u) \<^term>\<open>y :: int\<close>)
      $ \<^term>\<open>z :: int\<close>;
    fun calls d = counter (#3 (rewrite ctxt (nested d))) "simp_calls";
    val (c2, c4, c8) = (calls 2, calls 4, calls 8);
  in
    unchanged "nested conditions, each the same for both instances" ctxt (nested 4) [];
    check "nested conditions: at every level the same number of calls more"
      (c4 > c2 andalso c8 - c4 = 2 * (c4 - c2))
      (fn () => "calls at 2, 4 and 8 levels: " ^ ints [c2, c4, c8])
  end;

end
\<close>


section \<open>What is not used\<close>

ML \<open>
local
  open Position_Parameters;
  val ctxt0 = \<^context>;
  val t = \<^term>\<open>sm n (atm 1001) z\<close>;
  val no_question = [eq_to "normal_forms" 0, eq_to "engine_questions" 0];
  val k = Var (("k", 0), \<^Type>\<open>nat\<close>);
in

(*the relation of the position determines the parameter itself: no other instance*)
val _ =
  let
    val ctxt = ctxt0 |> entailments @{thms dS_dn};
    val with_if = add_simps @{thms dn_par_if};
    val t = \<^term>\<open>dn n (atm 1001) z\<close>;
  in
    unchanged "the position's own relation matches, the rule's condition fails: no other instance"
      (ctxt |> with_if |> assume_props [\<^term>\<open>ok 4 (Suc n)\<close>]) t [];
    probe "the position's own relation matches, the rule's condition holds"
      (ctxt |> with_if |> assume_props [\<^term>\<open>ok 4 (n :: nat)\<close>]) t (SOME \<^term>\<open>dn n (par n) z\<close>) [];
    probe "the position's own relation matches, another parameter given by where"
      (ctxt |> add_simps @{thms dn_par_if [where k = "Suc n"]} |> assume_props [\<^term>\<open>ok 4 (Suc n)\<close>])
      t (SOME \<^term>\<open>dn n (par (Suc n)) z\<close>) []
  end;

(*the premise relation of dj_sm_if keeps j*)
val _ =
  let
    val ctxt = ctxt0 |> entailments @{thms dj_sm_if} |> add_simps @{thms ok_I [where i = 6]};
  in
    unchanged "the premise relation has a variable that the conclusion relation lacks: not used"
      (ctxt |> add_simps @{thms dn_par}) t [];
    probe "a premise relation with such a variable, the parameter given by where"
      (ctxt |> add_simps @{thms dn_par [where k = m]}) t (SOME \<^term>\<open>sm n (par (m :: nat)) z\<close>) []
  end;

(*schematic variables of the term*)
val _ = probe "a schematic parameter of the position is a value"
  (ctxt0 |> entailments @{thms dn_sm} |> add_simps @{thms dn_par})
  (\<^term>\<open>sm\<close> $ k $ \<^term>\<open>atm 1001\<close> $ \<^term>\<open>z :: int\<close>)
  (SOME (\<^term>\<open>sm\<close> $ k $ (\<^term>\<open>par :: nat \<Rightarrow> int\<close> $ k) $ \<^term>\<open>z :: int\<close>)) [];
(*the match of the relations sets the type variable of the term to itself*)
val _ = probe "a schematic type variable of the term, in the left sides and in the relation"
  (ctxt0 |> congs "rd G" @{thms qg_rd_elem} |> add_simps @{thms rd_par_elem})
  (Logic.varify_global \<^term>\<open>rd (ys :: 'b list) (qg (par (y :: 'b)) (par y)) z\<close>)
  (SOME (Logic.varify_global \<^term>\<open>rd (ys :: 'b list) (qg (par (y :: 'b)) (atm 1006)) z\<close>)) [];
val _ =
  let
    val ctxt = ctxt0 |> entailments @{thms dn2_one_sm} |> add_simps @{thms dn2_qj};
    fun at_qj j = \<^term>\<open>sm n\<close> $ (\<^term>\<open>qj\<close> $ j) $ \<^term>\<open>z :: int\<close>;
  in
    probe "a second parameter, fixed by the left side to the value it needs" ctxt
      (at_qj \<^term>\<open>Suc 0\<close>) (SOME \<^term>\<open>sm n (par n) z\<close>) [];
    unchanged "a second parameter, fixed by the left side to a schematic variable of the term" ctxt
      (at_qj k) []
  end;

(*relations that do not entail the position's*)
val _ = unchanged "no entailment rule declared" (ctxt0 |> add_simps @{thms dn_par}) t no_question;
val _ = unchanged "a rule of an unrelated relation"
  (ctxt0 |> entailments @{thms dn_sm} |> add_simps @{thms eqs_par}) t no_question;
val _ = unchanged "a rule of the weaker relation at a position of the stronger one"
  (ctxt0 |> entailments @{thms dn_sm} |> add_simps @{thms sm_par}) \<^term>\<open>dn n (atm 1004) z\<close>
  no_question;

(*one entailment rule, not a path of two*)
val _ =
  let
    val ctxt = ctxt0 |> entailments @{thms dn_sm sm_co};
    val t = \<^term>\<open>co n (atm 1001) z\<close>;
    val e = SOME \<^term>\<open>co n (par n) z\<close>;
  in
    unchanged "two entailment rules in sequence: not used" (ctxt |> add_simps @{thms dn_par}) t [];
    probe "two entailment rules in sequence, and the direct one"
      (ctxt |> entailments @{thms dn_co} |> add_simps @{thms dn_par}) t e [];
    probe "two entailment rules in sequence, the parameter given by where"
      (ctxt |> add_simps @{thms dn_par [where k = n]}) t e []
  end;

end
\<close>


section \<open>Relations as they are written\<close>

ML \<open>
local
  open Position_Parameters;
  val ctxt0 = \<^context>;
  val t = \<^term>\<open>sm n (atm 1001) z\<close>;
  val at_n = SOME \<^term>\<open>sm n (par n) z\<close>;
in

(*qn_sm puts its argument at sm (n + 1)*)
val _ =
  let
    val ctxt = ctxt0 |> entailments @{thms dn_sm} |> congs "sm k" @{thms qn_sm};
    val t = \<^term>\<open>sm n (qn (atm 1001)) z\<close>;
  in
    probe "a position whose relation is not in normal form" (ctxt |> add_simps @{thms dn_par}) t
      (SOME \<^term>\<open>sm n (qn (par (Suc n))) z\<close>) [eq_to "normal_forms" 0];
    unchanged "a rule of dn (Suc k) at a position of sm (n + 1)"
      (ctxt |> add_simps @{thms dn_suc}) t [];
    unchanged "a rule of sm (Suc k) at a position of sm (n + 1)"
      (ctxt |> add_simps @{thms sm_suc}) t []
  end;
val _ =
  let val ctxt = ctxt0 |> entailments @{thms dn_sm} |> congs "sm k" @{thms qn_sm_Suc} in
    probes "a position of sm (Suc n), from the congruence rule that writes it so"
      [("a rule of dn (Suc k)", ctxt |> add_simps @{thms dn_suc}),
       ("a rule of sm (Suc k)", ctxt |> add_simps @{thms sm_suc})]
      \<^term>\<open>sm n (qn (atm 1001)) z\<close> \<^term>\<open>sm n (qn (par n)) z\<close> []
  end;

(*the relation that the entailment rule gives is dn (Suc 3)*)
val _ = unchanged "a rule of dn 4 at a position of sm 3, entailed by dn (Suc 3)"
  (ctxt0 |> entailments @{thms dS_sm} |> add_simps @{thms dn_par [where k = 4]})
  \<^term>\<open>sm 3 (atm 1001) z\<close> [];

(*the entailment rule is stored with Suc 0 for 1*)
val _ =
  let
    val ctxt = ctxt0 |> entailments @{thms dn2_one_sm};
  in
    unchanged "a parameter of the rule written as the simplifier does not leave it"
      (ctxt |> add_simps @{thms dn2_one}) t [];
    probe "a parameter written as the simplifier does not leave it, the other given by where"
      (ctxt |> add_simps @{thms dn2_one [where k = n]}) t at_n [];
    probe "a parameter of the rule written as the simplifier leaves it"
      (ctxt |> add_simps @{thms dn2_suc}) t at_n [];
    probe "a parameter written as the simplifier leaves it, the other given by where"
      (ctxt |> add_simps @{thms dn2_suc [where k = n]}) t at_n []
  end;

(*the position sm (n + 1) gives dn2 (n + 1) (Suc (n + 1))*)
val _ =
  let
    val ctxt = ctxt0 |> entailments @{thms dn2_suc_sm} |> congs "sm k" @{thms qn_sm};
    val t = \<^term>\<open>sm n (qn (qj (Suc (Suc n)))) z\<close>;
  in
    probe "a parameter that the left side fixes, written as at the position"
      (ctxt |> add_simps @{thms dn2_qj}) \<^term>\<open>sm n (qj (Suc n)) z\<close> at_n [];
    unchanged "a parameter that the left side fixes, written differently than at the position"
      (ctxt |> add_simps @{thms dn2_qj}) t [];
    probe "a parameter that the left side fixes, written differently, the other given by where"
      (ctxt |> add_simps @{thms dn2_qj [where k = "Suc n"]}) t
      (SOME \<^term>\<open>sm n (qn (par (Suc n))) z\<close>) []
  end;

end
\<close>


section \<open>Instances that are not in normal form\<close>

ML \<open>
local
  open Position_Parameters;
  val ctxt0 = \<^context>;
  val at_n = ("at sm n", \<^term>\<open>sm n (atm 1001) z\<close>, \<^term>\<open>sm n (par (Suc n)) z\<close>);
  val at_3 = ("at sm 3", \<^term>\<open>sm 3 (atm 1001) z\<close>, \<^term>\<open>sm 3 (par (4 :: nat)) z\<close>);
  val qf_n = ("at sm n", \<^term>\<open>sm n (qf (atm 1001)) z\<close>, \<^term>\<open>sm n (qf (par (Suc n))) z\<close>);
  val qf_3 = ("at sm 3", \<^term>\<open>sm 3 (qf (atm 1001)) z\<close>, \<^term>\<open>sm 3 (qf (par (4 :: nat))) z\<close>);
  val holds_3 = add_simps @{thms ok_I [where i = 3]};
  val holds_6 = add_simps @{thms ok_I [where i = 6]};
  val with_par = add_simps @{thms dn_par};

  (*with the entailment rule; with one that has a condition, provable and not*)
  fun variants name plain conditional holds rest cases =
    cases |> List.app (fn (place, t, e) =>
     (probes (name ^ ", " ^ place)
        [("no condition", ctxt0 |> entailments plain |> rest),
         ("its condition provable", ctxt0 |> entailments conditional |> holds |> rest)] t e [];
      unchanged (name ^ ", " ^ place ^ ": its condition not provable")
        (ctxt0 |> entailments conditional |> rest) t []));
in

val _ = variants "a rewrite rule through dn (Suc k)" @{thms dS_sm} @{thms dS_sm_if} holds_3 with_par
  [at_n, at_3];
val _ = variants "a congruence rule through dn (Suc k)" @{thms dS_sm} @{thms dS_sm_if} holds_3
  (congs "dn k" @{thms qf_dn} #> with_par) [qf_n, qf_3];
val _ = variants "the parameter Suc 3 given by where" @{thms dS_sm} @{thms dS_sm_if} holds_3
  (add_simps @{thms dn_par [where k = "Suc 3"]}) [at_3];
val _ = variants "the set of a list" @{thms rds_cv} @{thms rds_cv_if}
  (add_simps @{thms ok_I [where i = 2]}) (congs "cv G" @{thms ql_cv} #> add_simps @{thms rds_par})
  [("no binder",
    \<^term>\<open>cv (G :: int list) (atm 1001) z\<close>, \<^term>\<open>cv (G :: int list) (par (set G)) z\<close>),
   ("one binder", \<^term>\<open>cv (G :: int list) (ql A (atm 1001)) z\<close>,
    \<^term>\<open>cv (G :: int list) (ql A (par (insert A (set G)))) z\<close>),
   ("two binders", \<^term>\<open>cv (G :: int list) (ql A (ql B (atm 1001))) z\<close>,
    \<^term>\<open>cv (G :: int list) (ql A (ql B (par (insert B (insert A (set G)))))) z\<close>)];

(*two conditional entailment rules lead from the instance to the position; at sm 3, dj_sm_if leads
  there from the normal form dn 4 too, with a third condition*)
val _ =
  [("dS_sm_if first", @{thms dS_sm_if dj_sm_if}), ("dj_sm_if first", @{thms dj_sm_if dS_sm_if})]
  |> List.app (fn (order, ents) =>
    let val ctxt = ctxt0 |> entailments ents |> with_par in
      [(at_n, 2), (at_3, 3)] |> List.app (fn ((place, t, e), proofs) =>
        let val name = "two conditional entailment rules, " ^ order ^ ", " ^ place in
          probes name
            [("the condition of dS_sm_if provable", holds_3 ctxt),
             ("the condition of dj_sm_if provable", holds_6 ctxt)] t e [];
          unchanged (name ^ ": neither provable") ctxt t [eq_to "condition_proofs" proofs]
        end)
    end);

(*from dn (Suc (n + 1)) to sm (n + 1)*)
val _ = probe "two relations not in normal form, a condition provable: no normal form is made"
  (ctxt0 |> entailments @{thms dS_sm_if} |> congs "sm k" @{thms qn_sm} |> holds_3 |> with_par)
  \<^term>\<open>sm n (qn (atm 1001)) z\<close> (SOME \<^term>\<open>sm n (qn (par (Suc (Suc n)))) z\<close>)
  [eq_to "normal_forms" 0];

val _ = probe "two writings of one relation with one normal form: no condition is proved"
  (ctxt0 |> entailments @{thms eqs_sub} |> add_simps @{thms eqs_fst})
  \<^term>\<open>eqs kK (atm 1001) z\<close> (SOME \<^term>\<open>eqs kK (atm 1006) z\<close>) [eq_to "condition_proofs" 0];

(*a condition that asks about nx G, whose normal form is G: each level asks about both*)
val _ =
  let
    val ctxt =
      ctxt0 |> include_bundles ["b_wr", "b_hk2", "b_step"] |> entailments @{thms grow_ent}
      |> add_simps @{thms nx_def};
  in
    [2, 4, 8] |> List.app (fn n =>
      unchanged ("conditions that grow, simp_depth_limit " ^ string_of_int n)
        (Config.put Raw_Simplifier.simp_depth_limit n ctxt) \<^term>\<open>wr G0 (hk2 G0 a1)\<close>
        [at_most "condition_proofs" (n * n)])
  end;

end
\<close>


section \<open>Assumptions about a parameter\<close>

ML \<open>
local
  open Position_Parameters;
  val ctxt0 = \<^context>;
in

(*khs_back assumes hS3 = hS2 in its argument: only there eqs hS3 has the normal form eqs hS2, which
  entails apx*)
val _ =
  let
    val ctxt = ctxt0 |> congs "apx" @{thms khs_back qg_apx} |> add_simps @{thms eqs_hS3};
    val moving = add_simps @{thms khs_step};
  in
    probe "an entailment that rests on an assumption, then the same question without it" ctxt
      \<^term>\<open>apx (qg (khs (atm 1001)) (atm 1001)) z\<close>
      (SOME \<^term>\<open>apx (qg (khs (atm 1006)) (atm 1001)) z\<close>) [];
    probe "a question without an assumption, then the entailment that rests on it" ctxt
      \<^term>\<open>apx (qg (atm 1001) (khs (atm 1001))) z\<close>
      (SOME \<^term>\<open>apx (qg (atm 1001) (khs (atm 1006))) z\<close>) [];
    probe "an entailment that rests on an assumption, the result moved out of it" (moving ctxt)
      \<^term>\<open>apx (qg (khs (atm 1001)) (atm 1001)) z\<close>
      (SOME \<^term>\<open>apx (qg (atm 1006) (atm 1001)) z\<close>) []
  end;

(*khs_rule assumes hS2 = hS3 in its argument: only there eqs hS4 has the normal form eqs hS3, which
  does not entail apx*)
val _ =
  let
    val ctxt =
      ctxt0 |> congs "apx" @{thms khs_rule qf_apx}
      |> add_simps @{thms hS4_def eqs_hS4 eqs_hS4_qf};
    val moving = add_simps @{thms khs_step};
    val again = [at_least "differences" 1];
  in
    unchanged "a rule that an assumption keeps from the position" ctxt
      \<^term>\<open>apx (khs (atm 1001)) z\<close> [];
    probe "a rule that an assumption keeps from the position, the subterm moved out of it"
      (moving ctxt) \<^term>\<open>apx (khs (atm 1001)) z\<close> (SOME \<^term>\<open>apx (atm 1006) z\<close>) again;
    probe "the same with a subterm that a congruence rule has handled"
      (moving ctxt) \<^term>\<open>apx (khs (qf (atm 1002))) z\<close> (SOME \<^term>\<open>apx (atm 1006) z\<close>) again
  end;

(*qa_sm assumes fp n = m: the normal form of sm (fp n) is then sm m, which no entailment rule
  concludes*)
val _ =
  let
    val ctxt =
      ctxt0 |> entailments @{thms dn_fp} |> congs "sm k" @{thms qa_sm} |> add_simps @{thms dn_par};
    val t = \<^term>\<open>sm (fp n) (qa n m (atm 1001)) z\<close>;
  in
    probe "a position whose parameter an assumption rewrites" ctxt t
      (SOME \<^term>\<open>sm (fp n) (qa n m (par n)) z\<close>) [];
    probe "a position whose parameter an assumption rewrites, the subterm moved out of it"
      (ctxt |> add_simps @{thms qa_step}) t (SOME \<^term>\<open>sm (fp n) (par n) z\<close>) []
  end;

end
\<close>


section \<open>A subterm moved between positions of two relations\<close>

text \<open>The argument of \<open>qu n\<close> is at \<open>sm n\<close>, that of \<open>qd n\<close> at \<open>dn n\<close>.  The rule for the argument has
  the condition \<open>ok 4 k\<close>, or one without \<open>k\<close>.  Each attempt to prove it is one call of the
  simplifier; the call for the term is one more.\<close>

ML \<open>
local
  open Position_Parameters;
  val ctxt0 = \<^context>;
  fun moving_with rules ents steps =
    ctxt0 |> entailments ents |> congs "sm k" @{thms qu_sm} |> congs "dn k" @{thms qd_dn}
    |> add_simps steps |> add_simps rules;
  val moving = moving_with @{thms dn_par_if};
  val u = \<^term>\<open>qu n (atm 1001)\<close>;
  val d = \<^term>\<open>qd n (atm 1001)\<close>;
in

val _ = unchanged "not moved, at sm n: tried once" (moving @{thms dn_sm} []) u
  [eq_to "simp_calls" 2];
val _ = probe "from sm n to dn n: the instance tried at sm n is not tried again"
  (moving @{thms dn_sm} @{thms qu_qd}) u (SOME d) [eq_to "simp_calls" 2];
val _ = probe "from dn n to sm n: the instance tried at dn n is not tried again"
  (moving @{thms dn_sm} @{thms qd_qu}) d (SOME u) [eq_to "simp_calls" 2];
val _ = probe "from dn n to sm n, where the rule has one more instance: that one is tried"
  (moving @{thms dn_sm dS_sm} @{thms qd_qu}) d (SOME u) [eq_to "simp_calls" 3];
val _ = probe "from dn n to sm n, the condition provable for the additional instance"
  (moving @{thms dn_sm dS_sm} @{thms qd_qu} |> assume_props [\<^term>\<open>ok 4 (Suc n)\<close>]) d
  (SOME \<^term>\<open>qu n (par (Suc n))\<close>) [];

(*a condition without k that failed is not tried again for another instance*)
val _ = probes "from dn n to sm n, another instance with the same condition: it is not tried again"
  [("dS_sm last", moving_with @{thms dn_par_pP} @{thms dn_sm dS_sm} @{thms qd_qu}),
   ("dn_sm last", moving_with @{thms dn_par_pP} @{thms dS_sm dn_sm} @{thms qd_qu})] d u
  [eq_to "simp_calls" 2];
val _ = probe "from sm (Suc n) to sm n, the same condition: it is not tried again"
  (moving_with @{thms dn_par_pP} @{thms dn_sm} @{thms qu_Suc}) \<^term>\<open>qu (Suc n) (atm 1001)\<close>
  (SOME u) [eq_to "simp_calls" 2];
val _ =
  [("from dn 5 to sm 5", moving_with @{thms dn_nest_qd} @{thms dn_sm dS_sm} @{thms qd_qu}),
   ("from sm 6 to sm 5", moving_with @{thms dn_nest_qu} @{thms dn_sm} @{thms qu_6})]
  |> List.app (fn (what, ctxt) =>
    let
      fun nested d = \<^term>\<open>sm n\<close> $
        (\<^term>\<open>qs\<close> $ funpow d (fn u => \<^term>\<open>qt\<close> $ u) \<^term>\<open>y :: int\<close>) $ \<^term>\<open>z :: int\<close>;
      fun calls d = counter (#3 (rewrite ctxt (nested d))) "simp_calls";
      val (c2, c4, c8) = (calls 2, calls 4, calls 8);
    in
      check ("nested conditions, each moved " ^ what ^ ": at every level the same number of calls more")
        (c4 > c2 andalso c8 - c4 = 2 * (c4 - c2))
        (fn () => "calls at 2, 4 and 8 levels: " ^ ints [c2, c4, c8])
    end);

end
\<close>


section \<open>The choice among instances of congruence rules\<close>

ML \<open>
local
  open Position_Parameters;
  val ctxt0 = \<^context>;
in

(*two instances of one rule*)
val _ =
  let
    val t = \<^term>\<open>sm n (qf (atm 1001)) z\<close>;
    val at_n = \<^term>\<open>sm n (qf (par n)) z\<close>;
    val at_Suc = \<^term>\<open>sm n (qf (par (Suc n))) z\<close>;
    fun ctxt ents rules =
      ctxt0 |> entailments ents |> congs "dn k" rules |> add_simps @{thms dn_par};
  in
    probe "the first instance not usable: the second, dn n"
      (ctxt @{thms dn_sm dS_sm} @{thms qf_dn_if} |> assume_props [\<^term>\<open>ok 4 (n :: nat)\<close>]) t
      (SOME at_n) [];
    probe "the first instance not usable: the second, dn (Suc n)"
      (ctxt @{thms dS_sm dn_sm} @{thms qf_dn_if} |> assume_props [\<^term>\<open>ok 4 (Suc n)\<close>]) t
      (SOME at_Suc) [];
    probes "the relation of one instance entails that of the other: the entailed one"
      [("dn (Suc n) first", ctxt @{thms dS_dn dn_sm dS_sm} @{thms qf_dn}),
       ("dn n first", ctxt @{thms dS_dn dS_sm dn_sm} @{thms qf_dn})] t at_n []
  end;

(*eqs_gS2_apx is declared before eqs_hS2_apx*)
val _ =
  let
    val ctxt = ctxt0 |> congs "eqs G" @{thms qf_eqs} |> add_simps @{thms eqs_par apx_step};
    val again =
      declared "cong entailment del" @{thms eqs_gS2_apx} #> entailments @{thms eqs_gS2_apx};
    val t = \<^term>\<open>apx (qf (atm 1001)) z\<close>;
    val t' = \<^term>\<open>apx (qf (atm 1007)) z\<close>;
  in
    probe "two usable instances: that of the later entailment rule" ctxt t
      (SOME \<^term>\<open>apx (qf (par hS2)) z\<close>) [];
    probe "the earlier entailment rule deleted and declared again: its instance" (again ctxt) t
      (SOME \<^term>\<open>apx (qf (par gS2)) z\<close>) [];
    unchanged "the instances alone: the argument is not at apx" ctxt t' [];
    probes "a rule that concludes the relation of the position beside the instances"
      [("declared after them", ctxt |> congs "apx" @{thms qf_apx}),
       ("declared before them",
         ctxt0 |> congs "apx" @{thms qf_apx} |> congs "eqs G" @{thms qf_eqs}
         |> add_simps @{thms apx_step})] t' \<^term>\<open>apx (qf (atm 1008)) z\<close> []
  end;

(*ps_s of Extended_Cong_Test_Selection for every G, beside ps_g and ps_gf: the results of that
  theory*)
val _ =
  let
    val s = congs "ru1 G" @{thms ps_s_any};
    val g = congs "ru kK" @{thms ps_g};
    val gf = congs "ru kK" @{thms ps_gf};
    fun ctxt rules = ctxt0 |> rules |> add_simps @{thms ps_a ps_b};
    val orders = [("s, g", ctxt (s #> g)), ("g, s", ctxt (g #> s))];
  in
    probes "at ru: g, the condition of s not proved" orders
      \<^term>\<open>ru kK (ps (atm 730) (atm 731)) z\<close> \<^term>\<open>ru kK (ps (atm 733) (atm 731)) z\<close>
      [eq_to "condition_proofs" 0];
    probes "at ru1: s" orders
      \<^term>\<open>ru1 kK (ps (atm 730) (atm 731)) z\<close> \<^term>\<open>ru1 kK (ps (atm 730) (atm 732)) z\<close> [];
    probe "s, gf at ru: the condition of gf fails, s" (ctxt (s #> gf))
      \<^term>\<open>ru kK (ps (atm 730) (atm 731)) z\<close>
      (SOME \<^term>\<open>ru kK (ps (atm 730) (atm 732)) z\<close>) []
  end;

(*ps_a is a rule of ru, so the branches are at ru kK*)
val _ =
  let
    val if_ru = congs "ru G" @{thms if_ru};
    val if_ru1 = congs "ru1 G" @{thms if_ru1};
    fun ctxt rules = ctxt0 |> rules |> add_simps @{thms ps_a ps_b};
  in
    probes "the rule of If for two relations: the branches at the relation of the position"
      [("that of ru1 first", ctxt (if_ru1 #> if_ru)), ("that of ru first", ctxt (if_ru #> if_ru1))]
      \<^term>\<open>ru kK (if c then atm 730 else atm 731) z\<close>
      \<^term>\<open>ru kK (if c then atm 733 else atm 732) z\<close> []
  end;

(*neither of ru1 kK and ru2 kK entails the other*)
val _ =
  let
    val r1 = congs "ru1 G" @{thms qg_ru1};
    val r2 = congs "ru2 kK" @{thms qg_ru2};
    fun ctxt rules = ctxt0 |> rules |> add_simps @{thms q4a8_1 q4a8_2};
    val t = \<^term>\<open>ru kK (qg (atm 81) (atm 81)) z\<close>;
  in
    probe "an instance, then a rule of an unrelated relation: the rule" (ctxt (r1 #> r2)) t
      (SOME \<^term>\<open>ru kK (qg (atm 81) (atm 83)) z\<close>) [];
    probe "a rule of an unrelated relation, then an instance: the instance" (ctxt (r2 #> r1)) t
      (SOME \<^term>\<open>ru kK (qg (atm 82) (atm 81)) z\<close>) []
  end;

end
\<close>


section \<open>An instance of a congruence rule takes the node\<close>

ML \<open>
local
  open Position_Parameters;
  val ctxt0 = \<^context>;
  val with_par = add_simps @{thms eqs_par};
in

(*the condition is frozen at apx too, and would be simplified by the ordinary rule of If*)
val _ =
  let
    val t = \<^term>\<open>apx (if 0 < (1::nat) then atm 1001 else c) z\<close>;
    val ctxt = ctxt0 |> congs "eqs G" @{thms if_eqs_frozen} |> with_par;
  in
    probes "If, the condition frozen by the instance"
      [("the rule", ctxt),
       ("the rule with where",
         ctxt0 |> congs "eqs G" @{thms if_eqs_frozen [where G = hS2]} |> with_par)] t
      \<^term>\<open>apx (if 0 < (1::nat) then par hS2 else c) z\<close> [];
    probe "If, the condition frozen by the instance, and a rule that concludes apx"
      (ctxt |> congs "apx" @{thms if_apx}) t (SOME \<^term>\<open>apx (par hS2) z\<close>) []
  end;

(*pe_e concludes \<equiv> and rewrites the second argument*)
val _ =
  let
    val t = \<^term>\<open>apx (pe (atm 1001) (atm 735)) z\<close>;
    fun ctxt rules =
      ctxt0 |> congs "eqs G" rules |> congs "eqs kK" @{thms pe_e}
      |> add_simps @{thms pe_b eqs_par};
  in
    probes "an instance beside a rule concluding \<equiv>: the instance"
      [("the rule", ctxt @{thms pe_r_any}),
       ("the rule with where", ctxt @{thms pe_r_any [where G = hS2]})] t
      \<^term>\<open>apx (pe (par hS2) (atm 735)) z\<close> [];
    probe "an instance beside a rule concluding \<equiv>, and a rule that concludes apx"
      (ctxt @{thms pe_r_any} |> congs "apx" @{thms pe_apx}) t
      (SOME \<^term>\<open>apx (pe (par hS2) (atm 737)) z\<close>) []
  end;

(*the first instance puts the branches at eqs hS2, where the product puts the recursive call at the
  same relation*)
val _ =
  let
    val ctxt = ctxt0 |> include_bundles ["running", "if_rule"] |> add_simps @{thms pw.simps};
    val t = \<^term>\<open>apx (pw hS2 x m) z\<close>;
    val (res, _, _) = run_conv Simplifier.rewrite 200 ctxt t;
  in
    check "a recursive definition at apx with the rule of If at eqs: unfolded without end"
      (is_none res) (fn () => result_text ctxt res);
    gen_probe {conv = Simplifier.rewrite, idempotent = false}
      "a recursive definition at apx, the rule of If at eqs deleted: unfolded once"
      (ctxt |> declared "cong del \"eqs G\"" @{thms if_eqs}) t
      (SOME \<^term>\<open>apx (if m = 0 then ones hS2 else mults hS2 x (pw hS2 x (m - 1))) z\<close>) NONE []
  end;

end
\<close>


section \<open>Relations that no path can connect\<close>

ML \<open>
local
  open Position_Parameters;
  val ctxt0 = \<^context>;
  val chain = ctxt0 |> entailments @{thms dn_sm sm_co};
  fun may_entail name ctxt (R, S) expected =
    let val got = Cong_Entailment.may_entail ctxt (Extended_Cong_Test_HOL.relation R)
      (Extended_Cong_Test_HOL.relation S)
    in check_text name (Value.print_bool expected) (Value.print_bool got) end;
in

val _ = may_entail "two shapes, no rule" ctxt0 (\<^term>\<open>dn n\<close>, \<^term>\<open>sm n\<close>) false;
val _ = may_entail "two shapes connected by one rule" chain (\<^term>\<open>dn n\<close>, \<^term>\<open>sm n\<close>) true;
val _ = may_entail "two shapes connected by a chain of two rules, other parameters" chain
  (\<^term>\<open>dn n\<close>, \<^term>\<open>co m\<close>) true;
val _ = may_entail "two shapes against the direction of the rules" chain
  (\<^term>\<open>co n\<close>, \<^term>\<open>dn n\<close>) false;
val _ = may_entail "one shape, other parameters, no rule" ctxt0 (\<^term>\<open>dn n\<close>, \<^term>\<open>dn m\<close>) true;
val _ = may_entail "a rule declared and deleted again"
  (chain |> declared "cong entailment del" @{thms dn_sm}) (\<^term>\<open>dn n\<close>, \<^term>\<open>sm n\<close>) false;

end
\<close>

end
