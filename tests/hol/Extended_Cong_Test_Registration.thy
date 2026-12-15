(* A pattern that overlaps a registered one: inside a locale, the instance eqs H of the registered
   eqs ?G is registered again, without an error, and the simplifier works with it there.
   Statements declared [simp] before their relation is registered become its rules at the
   registration, also in a locale and its interpretation.  HOL's [simplifier_relation] on a fact
   equivp R or partial_preordering R: the rules derived and declared, no warning where it is
   written, a congruence rule declared before it used, the text on another fact, an
   interpretation that turns the relation into =.  [simplifier_relation "R"]: the relation of
   the fact is R with values for its variables, also after rule_format, where it is a lambda
   term, and in an interpretation, one whose rewrites fold the relation into a constant too; the
   text where it is not.
   Any failing check fails the build. *)

theory Extended_Cong_Test_Registration
  imports Extended_Cong_Test_Relations
begin

locale overlap = fixes H :: mstr
begin

lemma eqs_refl_H: "eqs H x x"
  by (rule eqs_refl)

ML \<open>
local
  open Extended_Cong_Test;
in
  val _ =
    check_text "the overlapping pattern eqs H registered in the locale: no error" "(no error)"
      (error_text (fn () => declare_in \<^context> "cong \"eqs H\"" @{thm eqs_refl_H}));
end
\<close>

declare eqs_refl_H [cong "eqs H"]

ML \<open>
local
  open Extended_Cong_Test;
  val ctxt =
    declare_in \<^context> "cong \"eqs G\"" @{thm mults_M} |> Simplifier.add_simps @{thms mults_unit};
in
  val _ =
    check "a statement of eqs H is read" (is_some (Cong_Entailment.read_statement ctxt
      \<^prop>\<open>eqs H a b\<close>)) (K "not read");
  val _ = probe "rewriting at eqs H in the locale" ctxt
    \<^term>\<open>eqs H (mults H a (ones H)) z\<close> (SOME \<^term>\<open>eqs H a z\<close>) [];
end
\<close>

end

text \<open>Statements declared [simp] before their relation is registered: the registration gives
  their rules of the relation, as a declaration after it would.  \<open>bf_bq\<close> is a whole statement,
  \<open>bh_bq\<close> a part of a conjunction, \<open>bk_bq\<close> deleted before the registration.\<close>

definition bq :: "mstr \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where "bq G x y \<longleftrightarrow> x mod 4 = y mod 4"
definition bf :: "int \<Rightarrow> int" where "bf x = x + 4"
definition bh :: "int \<Rightarrow> int" where "bh x = x + 4"
definition bk :: "int \<Rightarrow> int" where "bk x = x + 4"

lemma bf_bq [simp]: "bq G (bf x) x"
  and bh_bq [simp]: "bq G (bh x) x \<and> okp x"
  and bk_bq [simp]: "bq G (bk x) x"
  by (simp_all add: bq_def bf_def bh_def bk_def okp_def)

declare bk_bq [simp del]

lemma bq_refl: "bq G x x"
  and bq_trans [trans]: "bq G x y \<Longrightarrow> bq G y z \<Longrightarrow> bq G x z"
  and bq_cong: "G = G' \<Longrightarrow> bq G x x' \<Longrightarrow> bq G y y' \<Longrightarrow> bq G x y = bq G' x' y'"
  by (simp_all add: bq_def)

declare bq_refl [cong "bq G"] bq_cong [cong "bq G"]

ML \<open>
local
  open Extended_Cong_Test;
  val ctxt = \<^context>;
in
  val _ = probe "a statement declared [simp] before the registration rewrites by bq" ctxt
    \<^term>\<open>bq kK (bf (atm 5)) (atm 2)\<close> (SOME \<^term>\<open>bq kK (atm 5) (atm 2)\<close>) [];
  val _ = probe "so does a part of a conjunction" ctxt
    \<^term>\<open>bq kK (bh (atm 5)) (atm 2)\<close> (SOME \<^term>\<open>bq kK (atm 5) (atm 2)\<close>) [];
  val _ = probe "a statement deleted before the registration does not" ctxt
    \<^term>\<open>bq kK (bk (atm 5)) (atm 2)\<close> (SOME \<^term>\<open>bq kK (bk (atm 5)) (atm 2)\<close>) [];
  val _ = probe "simp del after the registration removes the rule"
    (Simplifier.del_simp @{thm bf_bq} ctxt)
    \<^term>\<open>bq kK (bf (atm 5)) (atm 2)\<close> (SOME \<^term>\<open>bq kK (bf (atm 5)) (atm 2)\<close>) [];
  fun bf_rules ctxt' =
    #relation_simps (Raw_Simplifier.dest_extended (Simplifier.simpset_of ctxt'))
    |> filter (fn (_, th) =>
        Term.exists_Const (fn (c, _) => c = \<^const_name>\<open>bf\<close>) (Thm.prop_of th))
    |> length;
  val _ = check_text "declared again after the registration: still one rule" "1"
    (string_of_int (bf_rules (Simplifier.add_simp @{thm bf_bq} ctxt)));
end
\<close>

text \<open>In a locale: the statement declared [simp] before the registration; an interpretation
  replays both in this order.\<close>

definition br :: "mstr \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where "br G x y \<longleftrightarrow> x mod 4 = y mod 4"

locale bl = fixes H :: mstr
begin

lemma bf_br [simp]: "br H (bf x) x"
  by (simp add: br_def bf_def)

lemma br_refl: "br H x x"
  and br_trans [trans]: "br H x y \<Longrightarrow> br H y z \<Longrightarrow> br H x z"
  and br_cong: "br H x x' \<Longrightarrow> br H y y' \<Longrightarrow> br H x y = br H x' y'"
  by (simp_all add: br_def)

declare br_refl [cong "br H"] br_cong [cong "br H"]

ML \<open>
  Extended_Cong_Test.probe "in the locale: a statement declared [simp] before the registration"
    \<^context> \<^term>\<open>br H (bf (atm 5)) (atm 2)\<close> (SOME \<^term>\<open>br H (atm 5) (atm 2)\<close>) []
\<close>

end

interpretation bl kK .

ML \<open>
  Extended_Cong_Test.probe "the interpretation replays the statement and the registration"
    \<^context> \<^term>\<open>br kK (bf (atm 5)) (atm 2)\<close> (SOME \<^term>\<open>br kK (atm 5) (atm 2)\<close>) []
\<close>

section \<open>Registering by a predicate: [simplifier_relation]\<close>

text \<open>\<open>mq p\<close> is an equivalence where \<open>0 < p\<close>; its congruence rule for \<open>+\<close> is declared before
  the relation is registered.  \<open>pq\<close> is a preorder.\<close>

definition mq :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where "mq p x y \<longleftrightarrow> x mod p = y mod p"
definition pq :: "int \<Rightarrow> int \<Rightarrow> bool" where "pq x y \<longleftrightarrow> x \<le> y"

lemma plus_mq: "mq p x x' \<Longrightarrow> mq p y y' \<Longrightarrow> mq p (x + y) (x' + y')"
  unfolding mq_def by (rule mod_add_cong)

lemma mq_equivp: "0 < p \<Longrightarrow> equivp (mq p)"
  by (auto intro!: equivpI reflpI sympI transpI simp: mq_def)

lemma pq_preorder: "partial_preordering pq"
  by unfold_locales (auto simp: pq_def)

lemma pq_reflp: "reflp pq"
  by (auto intro: reflpI simp: pq_def)

definition mt :: "int \<Rightarrow> int \<Rightarrow> bool" where "mt x y \<longleftrightarrow> x mod 3 = y mod 3"
definition pt :: "int \<Rightarrow> int \<Rightarrow> bool" where "pt x y \<longleftrightarrow> y \<le> x"

lemma mt_equivp: "equivp mt"
  by (auto intro!: equivpI reflpI sympI transpI simp: mt_def)

lemma pt_preorder: "partial_preordering pt"
  by unfold_locales (auto simp: pt_def)

lemma mq_56: "mq 5 (atm 5) (atm 6)"
  by (simp add: mq_def atm_def)

declare plus_mq [cong "mq p"]
declare mq_equivp [simplifier_relation] pq_preorder [simplifier_relation]

text \<open>With the relation written: \<open>mr p\<close> from a statement with \<open>\<forall>\<close> and \<open>\<longrightarrow>\<close>; \<open>mu 5\<close>, an
  instance of the relation written; \<open>\<lambda>x y. mc x y p\<close>, a lambda term.\<close>

definition mr :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where "mr p x y \<longleftrightarrow> x mod p = y mod p"
definition mu :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where "mu p x y \<longleftrightarrow> x mod p = y mod p"
definition mc :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where "mc x y p \<longleftrightarrow> x mod p = y mod p"

lemma mr_equivp: "\<forall>p. 0 < p \<longrightarrow> equivp (mr p)"
  by (auto intro!: equivpI reflpI sympI transpI simp: mr_def)

lemma mu5_equivp: "equivp (mu 5)"
  by (auto intro!: equivpI reflpI sympI transpI simp: mu_def)

lemma mc_equivp: "0 < p \<Longrightarrow> equivp (\<lambda>x y. mc x y p)"
  by (auto intro!: equivpI reflpI sympI transpI simp: mc_def)

declare mr_equivp [rule_format, simplifier_relation "mr p"]

ML \<open>
local
  open Extended_Cong_Test;
  val ctxt = \<^context>;
in

val _ = check_rule "equivp: the transitivity rule, with the condition" ctxt
  (transitivity_of ctxt "mq 5 a b")
  (SOME "0 < (5::int) \<Longrightarrow> mq 5 x y \<Longrightarrow> mq 5 y z \<Longrightarrow> mq 5 x z");
val _ = check_rule "equivp: the symmetry rule, with the condition" ctxt
  (symmetry_of ctxt "mq 5 a b") (SOME "mq 5 x y \<Longrightarrow> 0 < (5::int) \<Longrightarrow> mq 5 y x");
(*as stored in the simpset: = as \<equiv>*)
val _ = check_rule "equivp: the relation's own congruence rule, with p = p'" ctxt
  (try hd (extended_congs ctxt \<^const_name>\<open>mq\<close>))
  (SOME "0 < p \<Longrightarrow> p \<equiv> p' \<Longrightarrow> mq p x x' \<Longrightarrow> mq p y y' \<Longrightarrow> mq p x y \<equiv> mq p' x' y'");
val _ = check_rule "partial_preordering: the transitivity rule" ctxt
  (transitivity_of ctxt "pq a b") (SOME "pq x y \<Longrightarrow> pq y z \<Longrightarrow> pq x z");
val _ = check_rule "partial_preordering: no symmetry rule" ctxt (symmetry_of ctxt "pq a b") NONE;
val _ =
  probe "the congruence rule declared before the registration is used"
    (add_simps @{thms mq_56} ctxt) \<^term>\<open>mq 5 (atm 3 + atm 5) z\<close>
    (SOME \<^term>\<open>mq 5 (atm 3 + atm 6) z\<close>) [];
(*relations new here: the transitivity rule comes with the registration, nothing to warn of*)
val _ = check_outcome "an equivalence registered where it is written: no warning"
  (fn () => declare_in ctxt "simplifier_relation" @{thm mt_equivp}) "(no error)";
val _ = check_outcome "a preorder registered where it is written: no warning"
  (fn () => declare_in ctxt "simplifier_relation" @{thm pt_preorder}) "(no error)";
val _ = check_outcome "another fact: the text" (fn () => declare_in ctxt "simplifier_relation"
  @{thm pq_reflp})
  "ERROR: [simplifier_relation] needs a fact that concludes \"equivp R\" or \
  \\"partial_preordering R\":\nreflp pq";

(*with the relation written: the relation of the fact is it, with values for its variables*)
val _ = check_rule "[rule_format, simplifier_relation \"mr p\"]: mr registered" ctxt
  (transitivity_of ctxt "mr 5 a b")
  (SOME "0 < (5::int) \<Longrightarrow> mr 5 x y \<Longrightarrow> mr 5 y z \<Longrightarrow> mr 5 x z");
val _ = check_rule "[simplifier_relation \"mt\"]: mt registered" ctxt
  (transitivity_of (declare_in ctxt "simplifier_relation \"mt\"" @{thm mt_equivp}) "mt a b")
  (SOME "mt x y \<Longrightarrow> mt y z \<Longrightarrow> mt x z");
val _ = check_rule "[simplifier_relation \"mu p\"] on a fact of mu 5: mu 5 registered" ctxt
  (transitivity_of (declare_in ctxt "simplifier_relation \"mu p\"" @{thm mu5_equivp}) "mu 5 a b")
  (SOME "mu 5 x y \<Longrightarrow> mu 5 y z \<Longrightarrow> mu 5 x z");
val _ = check_outcome "the relation written as a lambda term"
  (fn () => declare_in ctxt "simplifier_relation \"\<lambda>x y. mt x y\"" @{thm mt_equivp})
  "(no error)";
val _ = check_outcome "a preorder with its relation written"
  (fn () => declare_in ctxt "simplifier_relation \"pt\"" @{thm pt_preorder}) "(no error)";
val _ = check_outcome "a fact more general than the relation written: the text"
  (fn () => declare_in ctxt "simplifier_relation \"mq 5\"" @{thm mq_equivp})
  "ERROR: This fact is about the relation \"mq p\", not about the relation \"mq 5\":\n\
  \0 < p \<Longrightarrow> equivp (mq p)";
val _ = check_outcome "another relation: the text"
  (fn () => declare_in ctxt "simplifier_relation \"mt\"" @{thm pt_preorder})
  "ERROR: This fact is about the relation pt, not about the relation mt:\n\
  \partial_preordering pt";
val _ = check_outcome "another relation, written as a lambda term: the text"
  (fn () => declare_in ctxt "simplifier_relation \"\<lambda>x y. mt y x\"" @{thm mt_equivp})
  "ERROR: This fact is about the relation mt, not about the relation \"\<lambda>x y. mt y x\":\n\
  \equivp mt";
val _ = check_outcome "a variable of the same name on the two sides: one name"
  (fn () => declare_in ctxt "simplifier_relation \"mq (p + 1)\"" @{thm mq_equivp})
  "ERROR: This fact is about the relation \"mq p\", not about the relation \"mq (p + 1)\":\n\
  \0 < p \<Longrightarrow> equivp (mq p)";
val _ = check_outcome "a relation of propositions written: the text"
  (fn () => declare_in ctxt "simplifier_relation \"\<lambda>x y. (y \<equiv> x)\"" @{thm mt_equivp})
  "ERROR: This fact is about the relation mt, not about the relation \"\<lambda>x y. (y \<equiv> x)\":\n\
  \equivp mt";

(*a fact whose relation is a lambda term*)
val _ = check_rule "[simplifier_relation \"\<lambda>x y. mc x y m\"]: registered" ctxt
  (transitivity_of
    (declare_in ctxt "simplifier_relation \"\<lambda>x y. mc x y m\"" @{thm mc_equivp}) "mc a b 5")
  (SOME "0 < (5::int) \<Longrightarrow> mc x y 5 \<Longrightarrow> mc y z 5 \<Longrightarrow> mc x z 5");
val _ = check_outcome "a fact whose relation is a lambda term, another one written: the text"
  (fn () => declare_in ctxt "simplifier_relation \"\<lambda>x y. mc x y 3\"" @{thm mc_equivp})
  "ERROR: This fact is about the relation \"\<lambda>x y. mc x y p\", not about the relation \
  \\"\<lambda>x y. mc x y 3\":\n0 < p \<Longrightarrow> equivp (\<lambda>x y. mc x y p)";

end
\<close>

text \<open>A locale's relation, declared by \<open>[simplifier_relation]\<close>, and an interpretation that turns
  it into \<open>=\<close>: the copy registers nothing and gives no error.\<close>

locale eqv = fixes e :: "int \<Rightarrow> int \<Rightarrow> bool" assumes e_equivp: "equivp e"
begin

declare e_equivp [simplifier_relation]

ML \<open>
  Extended_Cong_Test.check_rule "in the locale: e registered, its transitivity rule" \<^context>
    (Extended_Cong_Test.transitivity_of \<^context> "e a b") (SOME "e x y \<Longrightarrow> e y z \<Longrightarrow> e x z")
\<close>

end

interpretation eqv "(=)"
  by unfold_locales (rule identity_equivp)

text \<open>With the relation written: the interpretation by \<open>mt\<close> registers \<open>mt\<close>.\<close>

locale eqw = fixes w :: "int \<Rightarrow> int \<Rightarrow> bool" assumes w_equivp: "equivp w"
begin

declare w_equivp [simplifier_relation "w"]

end

interpretation eqw mt
  by unfold_locales (rule mt_equivp)

ML \<open>
  Extended_Cong_Test.check_rule "the interpretation by mt: mt registered" \<^context>
    (Extended_Cong_Test.transitivity_of \<^context> "mt a b") (SOME "mt x y \<Longrightarrow> mt y z \<Longrightarrow> mt x z")
\<close>

text \<open>An interpretation whose \<open>rewrites\<close> folds the relation into the constant \<open>mv\<close>: the copy
  registers \<open>mv\<close>.\<close>

definition mv :: "int \<Rightarrow> int \<Rightarrow> bool" where "mv = (\<lambda>x y. x mod 7 = y mod 7)"

interpretation seven: eqw "\<lambda>x y. (x::int) mod 7 = y mod 7"
  rewrites "(\<lambda>x y. (x::int) mod 7 = y mod 7) = mv"
proof -
  show "eqw (\<lambda>x y. (x::int) mod 7 = y mod 7)"
    by unfold_locales (auto intro!: equivpI reflpI sympI transpI)
  show "(\<lambda>x y. (x::int) mod 7 = y mod 7) = mv"
    by (rule mv_def [symmetric])
qed

ML \<open>
  Extended_Cong_Test.check_rule "the interpretation folded into mv: mv registered" \<^context>
    (Extended_Cong_Test.transitivity_of \<^context> "mv a b") (SOME "mv x y \<Longrightarrow> mv y z \<Longrightarrow> mv x z")
\<close>

end
