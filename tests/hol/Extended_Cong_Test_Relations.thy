(* The vocabulary shared by the tests on HOL: atoms, structures, predicates, the relations and
   their registration, entailments and own congruence rules, and the heads used by several test
   theories.  Every atom is 0 and most heads are constant functions; every relation is a
   congruence modulo a small number, so that every rule has a one-line proof.  The results of the
   tests depend on the shapes of terms and rules only. *)

theory Extended_Cong_Test_Relations
  imports Extended_Cong_Test_Base
begin

section \<open>Atoms, structures, predicates\<close>

definition atm :: "nat \<Rightarrow> int" where "atm i = 0"
definition bat :: "nat \<Rightarrow> bool" where "bat i = True"

text \<open>A structure: the parameter of a relation, as a group is the parameter of
  \<open>=\<^bsub>G\<^esub>\<close>.  \<open>mmon\<close> is a condition on it that an item of the slot accepts.\<close>

datatype mstr = MStr nat

definition mmon :: "mstr \<Rightarrow> bool" where "mmon G \<longleftrightarrow> G \<noteq> MStr 0"

definition kK :: mstr where "kK = MStr 12"
definition hH :: mstr where "hH = MStr 3"
definition gS2 :: mstr where "gS2 = MStr 5"
definition hS2 :: mstr where "hS2 = MStr 7"

lemma mmon_kK [simp]: "mmon kK"
  by (simp add: mmon_def kK_def)

text \<open>Predicates that are true but that the simplifier cannot prove without a fact or a
  hypothesis (their definitions are not simp rules).\<close>

definition pP :: "int \<Rightarrow> bool" where "pP x \<longleftrightarrow> True"
definition qQ :: "int \<Rightarrow> bool" where "qQ x \<longleftrightarrow> True"
definition hp :: "int \<Rightarrow> bool" where "hp x \<longleftrightarrow> True"
definition hq :: "int \<Rightarrow> bool" where "hq x \<longleftrightarrow> True"
definition okp :: "int \<Rightarrow> bool" where "okp x \<longleftrightarrow> True"
definition pa :: "int \<Rightarrow> bool" where "pa x \<longleftrightarrow> True"
definition sS :: "int set" where "sS = UNIV"
definition carr :: "mstr \<Rightarrow> int set" where "carr G = UNIV"
definition subgrp :: "mstr \<Rightarrow> mstr \<Rightarrow> bool" where "subgrp H G \<longleftrightarrow> True"

lemma okp_all: "okp x"
  by (simp add: okp_def)

text \<open>A condition that the simplifier proves everywhere, and one that it proves nowhere.\<close>

definition cp :: "int \<Rightarrow> bool" where "cp x \<longleftrightarrow> True"
definition cf :: "int \<Rightarrow> bool" where "cf x \<longleftrightarrow> x = 7"

lemma cp_all [simp]: "cp x"
  by (simp add: cp_def)


section \<open>Chains of steps whose length is in the term\<close>

text \<open>The argument \<open>Su\<^sup>k Zu\<close> counts the steps left; the datatype is the tests' own, so
  that no simp rule of HOL rewrites the counter.\<close>

datatype un = Zu | Su un

definition ca :: "un \<Rightarrow> int" where "ca n = 0"
definition cb :: "un \<Rightarrow> int" where "cb n = 0"
definition c1 :: "un \<Rightarrow> int" where "c1 n = 0"
definition c2 :: "un \<Rightarrow> int" where "c2 n = 0"
definition cq :: "nat \<Rightarrow> un \<Rightarrow> int" where "cq i n = 0"

lemma ca_eq: "ca (Su n) = cb n" and c1_eq: "c1 (Su n) = c2 n"
  by (simp_all add: ca_def cb_def c1_def c2_def)


section \<open>Relations\<close>

text \<open>\<open>ru1\<close>, \<open>ru2\<close>, \<open>ru3\<close> are congruences modulo 4, 6 and 10; each entails \<open>ru\<close>
  (modulo 2), and no two of the first three entail each other.  \<open>eqs\<close> is the
  structure-indexed equality of a concept (\<open>=\<^bsub>G\<^esub>\<close>); \<open>apx\<close> a relation that
  \<open>eqs gS2\<close> and \<open>eqs hS2\<close> entail.  The structure parameter is ignored by the semantics.\<close>

definition ru1 :: "mstr \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where "ru1 G x y \<longleftrightarrow> x mod 4 = y mod 4"
definition ru2 :: "mstr \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where "ru2 G x y \<longleftrightarrow> x mod 6 = y mod 6"
definition ru3 :: "mstr \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where "ru3 G x y \<longleftrightarrow> x mod 10 = y mod 10"
definition ru :: "mstr \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where "ru G x y \<longleftrightarrow> x mod 2 = y mod 2"
definition eqs :: "mstr \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where "eqs G x y \<longleftrightarrow> x mod 4 = y mod 4"
definition apx :: "int \<Rightarrow> int \<Rightarrow> bool" where "apx x y \<longleftrightarrow> x mod 2 = y mod 2"

lemma mod_dvd_cancel:
  fixes a b k m :: int
  assumes "a mod m = b mod m" and "k dvd m"
  shows "a mod k = b mod k"
proof -
  have "a mod m mod k = b mod m mod k" using assms(1) by simp
  then show ?thesis using assms(2) by (simp add: mod_mod_cancel)
qed

lemma ru1_refl: "ru1 G x x" and ru2_refl: "ru2 G x x" and ru3_refl: "ru3 G x x"
  and ru_refl: "ru G x x" and eqs_refl: "eqs G x x" and apx_refl: "apx x x"
  by (simp_all add: ru1_def ru2_def ru3_def ru_def eqs_def apx_def)

lemma ru1_trans [trans]: "ru1 G x y \<Longrightarrow> ru1 G y z \<Longrightarrow> ru1 G x z"
  and ru2_trans [trans]: "ru2 G x y \<Longrightarrow> ru2 G y z \<Longrightarrow> ru2 G x z"
  and ru3_trans [trans]: "ru3 G x y \<Longrightarrow> ru3 G y z \<Longrightarrow> ru3 G x z"
  and ru_trans [trans]: "ru G x y \<Longrightarrow> ru G y z \<Longrightarrow> ru G x z"
  and eqs_trans [trans]: "eqs G x y \<Longrightarrow> eqs G y z \<Longrightarrow> eqs G x z"
  and apx_trans [trans]: "apx x y \<Longrightarrow> apx y z \<Longrightarrow> apx x z"
  by (simp_all add: ru1_def ru2_def ru3_def ru_def eqs_def apx_def)

lemma ru1_ru: "ru1 G x y \<Longrightarrow> ru G x y"
  unfolding ru1_def ru_def by (erule mod_dvd_cancel) simp

lemma ru2_ru: "ru2 G x y \<Longrightarrow> ru G x y"
  unfolding ru2_def ru_def by (erule mod_dvd_cancel) simp

lemma ru3_ru: "ru3 G x y \<Longrightarrow> ru G x y"
  unfolding ru3_def ru_def by (erule mod_dvd_cancel) simp

lemma eqs_hS2_gS2: "subgrp hS2 gS2 \<Longrightarrow> eqs hS2 x y \<Longrightarrow> eqs gS2 x y"
  by (simp add: eqs_def)

lemma eqs_gS2_apx: "eqs gS2 x y \<Longrightarrow> apx x y" and eqs_hS2_apx: "eqs hS2 x y \<Longrightarrow> apx x y"
  unfolding eqs_def apx_def by (erule mod_dvd_cancel, simp)+

text \<open>Each relation's own congruence rule: a goal \<open>R G t z\<close> puts \<open>t\<close> at the position
  \<open>R G\<close>.\<close>

lemma ru1_cong: "G = G' \<Longrightarrow> ru1 G x x' \<Longrightarrow> ru1 G y y' \<Longrightarrow> ru1 G x y = ru1 G' x' y'"
  and ru2_cong: "G = G' \<Longrightarrow> ru2 G x x' \<Longrightarrow> ru2 G y y' \<Longrightarrow> ru2 G x y = ru2 G' x' y'"
  and ru3_cong: "G = G' \<Longrightarrow> ru3 G x x' \<Longrightarrow> ru3 G y y' \<Longrightarrow> ru3 G x y = ru3 G' x' y'"
  and ru_cong: "G = G' \<Longrightarrow> ru G x x' \<Longrightarrow> ru G y y' \<Longrightarrow> ru G x y = ru G' x' y'"
  and eqs_cong: "G = G' \<Longrightarrow> eqs G x x' \<Longrightarrow> eqs G y y' \<Longrightarrow> eqs G x y = eqs G' x' y'"
  and apx_cong: "apx x x' \<Longrightarrow> apx y y' \<Longrightarrow> apx x y = apx x' y'"
  by (simp_all add: ru1_def ru2_def ru3_def ru_def eqs_def apx_def)


section \<open>The slot: the condition mmon\<close>

text \<open>An item that accepts \<^term>\<open>mmon G\<close> and gives no solver: such a condition goes to the
  prover, which proves \<^term>\<open>mmon kK\<close> by the simp rule \<open>mmon_kK\<close>.\<close>

setup \<open>
  Simplifier.map_theory_simpset
    (Raw_Simplifier.add_condition_solver ("Extended_Cong_Test_Relations.mmon",
      {priority = 0,
       accepts = fn _ => fn t =>
        (case t of
          \<^Const_>\<open>Trueprop for \<open>\<^Const_>\<open>mmon for _\<close>\<close>\<close> => true
        | \<^Const_>\<open>mmon for _\<close> => true
        | _ => false),
       solve = NONE}))
\<close>


section \<open>Registration, entailments, own congruence rules\<close>

declare ru1_refl [cong "ru1 G"] ru2_refl [cong "ru2 G"] ru3_refl [cong "ru3 G"]
  ru_refl [cong "ru G"] eqs_refl [cong "eqs G"] apx_refl [cong "apx"]

declare ru1_ru [cong entailment] ru2_ru [cong entailment] ru3_ru [cong entailment]
  eqs_hS2_gS2 [cong entailment] eqs_gS2_apx [cong entailment] eqs_hS2_apx [cong entailment]

declare ru1_cong [cong "ru1 G"] ru2_cong [cong "ru2 G"] ru3_cong [cong "ru3 G"]
  ru_cong [cong "ru G"] eqs_cong [cong "eqs G"] apx_cong [cong "apx"]


section \<open>Heads used by several test theories\<close>

text \<open>A concept-shaped product: M, its copies for the structure \<^term>\<open>kK\<close> (\<open>M_K\<close>; \<open>M_K'\<close>,
  which gives the second factor a hypothesis about the first one's new value; \<open>N_K\<close>, which
  freezes the first factor), and the unit rule.\<close>

definition mults :: "mstr \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int" where "mults G x y = x * y"
definition ones :: "mstr \<Rightarrow> int" where "ones G = 1"

lemma mults_M: "G = G' \<Longrightarrow> eqs G x x' \<Longrightarrow> eqs G y y' \<Longrightarrow> eqs G (mults G x y) (mults G' x' y')"
  unfolding eqs_def mults_def by (rule mod_mult_cong)

lemma mults_MK: "eqs kK x x' \<Longrightarrow> eqs kK y y' \<Longrightarrow> eqs kK (mults kK x y) (mults kK x' y')"
  unfolding eqs_def mults_def by (rule mod_mult_cong)

lemma mults_MKp:
  "eqs kK x x' \<Longrightarrow> (x' \<in> carr kK \<Longrightarrow> eqs kK y y') \<Longrightarrow> eqs kK (mults kK x y) (mults kK x' y')"
  unfolding eqs_def mults_def carr_def by (rule mod_mult_cong) simp_all

lemma mults_NK: "(x \<in> carr kK \<Longrightarrow> eqs kK y y') \<Longrightarrow> eqs kK (mults kK x y) (mults kK x y')"
  unfolding eqs_def mults_def carr_def by (rule mod_mult_cong) simp_all

lemma mults_unit: "eqs G (mults G x (ones G)) x"
  by (simp add: eqs_def mults_def ones_def)

lemma mults_unit_eq: "mults G x (ones G) = x"
  by (simp add: mults_def ones_def)

text \<open>A rewrite of the first factor, and one of the second that needs the first's new value.\<close>

lemma q4a5_a: "eqs kK (atm 51) (atm 52)"
  and q4a5_b: "pa (atm 52) \<Longrightarrow> eqs kK (atm 53) (atm 54)"
  by (simp_all add: atm_def eqs_def)

text \<open>An argument given two relations: \<open>atm 81\<close> has a rewrite at \<open>ru1 kK\<close> and another at
  \<open>ru2 kK\<close>.\<close>

lemma q4a8_1: "ru1 kK (atm 81) (atm 82)" and q4a8_2: "ru2 kK (atm 81) (atm 83)"
  by (simp_all add: atm_def ru1_def ru2_def)

text \<open>A head with two arguments for rules shaped like \<open>conj_cong\<close>; a rule whose hypotheses
  read each argument's old and new value, and the same with a condition that reads \<open>x\<close>.\<close>

definition cjx :: "int \<Rightarrow> int \<Rightarrow> int" where "cjx x y = 0"

lemma cjx_A: "ru G x x' \<Longrightarrow> (hp x' \<Longrightarrow> ru G y y') \<Longrightarrow> ru G (cjx x y) (cjx x' y')"
  and cjx_B: "ru G y y' \<Longrightarrow> (hq y' \<Longrightarrow> ru G x x') \<Longrightarrow> ru G (cjx x y) (cjx x' y')"
  and cjx_SC: "(hq y \<Longrightarrow> ru G x x') \<Longrightarrow> (hp x' \<Longrightarrow> ru G y y') \<Longrightarrow> ru G (cjx x y) (cjx x' y')"
  and cjx_SCp:
    "okp x \<Longrightarrow> (hq y \<Longrightarrow> ru G x x') \<Longrightarrow> (hp x' \<Longrightarrow> ru G y y') \<Longrightarrow> ru G (cjx x y) (cjx x' y')"
  by (simp_all add: cjx_def ru_def)

end
