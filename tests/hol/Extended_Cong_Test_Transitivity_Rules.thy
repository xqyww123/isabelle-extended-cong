(* The transitivity rule of a relation is found by its shape where the relation is used: the
   premises R x y and R y z in this order at any places, the other premises conditions; the rule
   used has the conditions first.  A condition on a related term is refused, with the rule
   printed as written; the premises in the other order are no transitivity rule.  A later rule
   whose condition mentions a variable outside the relation does not hide an earlier one that
   passes.  A relation without a transitivity rule is registered with a warning and used once one
   is declared; a congruence rule may come before the relation is registered.  The ML functions
   of concept's import, given the relation as [cong "R"] takes it, read such a rule too.  Each
   registration is made in ML, so that a refusal is a result.  Any failing check fails the
   build. *)

theory Extended_Cong_Test_Transitivity_Rules
  imports Extended_Cong_Test_Symmetry_Base
begin

definition ta :: "mstr \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where "ta G x y \<longleftrightarrow> x mod 4 = y mod 4"
definition tb :: "mstr \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where "tb G x y \<longleftrightarrow> x mod 4 = y mod 4"
definition td :: "mstr \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where "td G x y \<longleftrightarrow> x mod 4 = y mod 4"
definition te :: "mstr \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where "te G x y \<longleftrightarrow> x mod 4 = y mod 4"
definition tf :: "mstr \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where "tf G x y \<longleftrightarrow> x mod 4 = y mod 4"
definition tg :: "mstr \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where "tg G x y \<longleftrightarrow> x mod 4 = y mod 4"
definition ti :: "mstr \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where "ti G x y \<longleftrightarrow> x mod 4 = y mod 4"
definition tk :: "mstr \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where "tk G x y \<longleftrightarrow> x mod 4 = y mod 4"

lemma ta_refl: "mmon G \<Longrightarrow> ta G x x" and tb_refl: "mmon G \<Longrightarrow> tb G x x"
  and td_refl: "td G x x" and te_refl: "te G x x" and tf_refl: "tf G x x"
  and tg_refl: "tg G x x" and ti_refl: "ti G x x" and tk_refl: "tk G x x"
  by (simp_all add: ta_def tb_def td_def te_def tf_def tg_def ti_def tk_def)

text \<open>The condition last, as Isabelle's \<open>also\<close> needs it.\<close>

lemma ta_trans [trans]: "ta G x y \<Longrightarrow> ta G y z \<Longrightarrow> mmon G \<Longrightarrow> ta G x z"
  by (simp add: ta_def)

text \<open>The condition between the two premises.\<close>

lemma tb_trans [trans]: "tb G x y \<Longrightarrow> mmon G \<Longrightarrow> tb G y z \<Longrightarrow> tb G x z"
  by (simp add: tb_def)

text \<open>A condition on a related term, written last.\<close>

lemma td_trans [trans]: "td G x y \<Longrightarrow> td G y z \<Longrightarrow> okp x \<Longrightarrow> td G x z"
  by (simp add: td_def)

text \<open>The two premises in the other order: not a transitivity rule of this shape.\<close>

lemma te_trans [trans]: "te G y z \<Longrightarrow> te G x y \<Longrightarrow> te G x z"
  by (simp add: te_def)

text \<open>\<open>tg\<close>: a clean rule, then one whose condition mentions \<open>w\<close>.  \<open>ti\<close>: two rules, neither
  clean.  \<open>tk\<close>: the rule that is not clean first, then the clean one.\<close>

lemma tg_trans [trans]: "tg G x y \<Longrightarrow> tg G y z \<Longrightarrow> tg G x z"
  by (simp add: tg_def)

lemma tg_trans_w [trans]: "tg G x y \<Longrightarrow> tg G y z \<Longrightarrow> pP w \<Longrightarrow> tg G x z"
  by (simp add: tg_def)

lemma ti_trans_v [trans]: "ti G x y \<Longrightarrow> ti G y z \<Longrightarrow> pP v \<Longrightarrow> ti G x z"
  by (simp add: ti_def)

lemma ti_trans_w [trans]: "ti G x y \<Longrightarrow> ti G y z \<Longrightarrow> pP w \<Longrightarrow> ti G x z"
  by (simp add: ti_def)

lemma tk_trans_w [trans]: "tk G x y \<Longrightarrow> tk G y z \<Longrightarrow> pP w \<Longrightarrow> tk G x z"
  by (simp add: tk_def)

lemma tk_trans [trans]: "tk G x y \<Longrightarrow> tk G y z \<Longrightarrow> tk G x z"
  by (simp add: tk_def)

lemma ta_cong:
  "mmon G \<Longrightarrow> G = G' \<Longrightarrow> ta G x x' \<Longrightarrow> ta G y y' \<Longrightarrow> ta G x y = ta G' x' y'"
  by (simp add: ta_def)

lemma ca_ta: "ta kK (ca (Su n)) (cb n)" and cb_ta: "ta kK (cb (Su n)) (ca n)"
  by (simp_all add: ta_def ca_def cb_def)

text \<open>\<open>tf\<close> in the order: its own congruence rule, its reflexivity theorem, its transitivity
  rule.\<close>

lemma tf_trans: "tf G x y \<Longrightarrow> tf G y z \<Longrightarrow> tf G x z"
  and tf_cong: "G = G' \<Longrightarrow> tf G x x' \<Longrightarrow> tf G y y' \<Longrightarrow> tf G x y = tf G' x' y'"
  and ca_tf: "tf kK (ca (Su n)) (cb n)" and cb_tf: "tf kK (cb (Su n)) (ca n)"
  by (simp_all add: tf_def ca_def cb_def)

ML \<open>
local
  open Extended_Cong_Test;
  val ctxt0 = \<^context>;
  fun registers name text th =
    check_text name "(no error)" (error_text (fn () => declare_in ctxt0 text th));
  fun transitivity_is name ctxt s expected =
    check_rule name ctxt0 (transitivity_of ctxt s) expected;
in

val _ = registers "the condition last: registered" "cong \"ta G\"" @{thm ta_refl};
val ctxt_a =
  declare_in (declare_in ctxt0 "cong \"ta G\"" @{thm ta_refl}) "cong \"ta G\"" @{thm ta_cong};
val _ = transitivity_is "the rule used has the conditions first, then the two premises" ctxt_a
  "ta kK a b" (SOME "mmon kK \<Longrightarrow> ta kK x y \<Longrightarrow> ta kK y z \<Longrightarrow> ta kK x z");
val _ = check_rewrite "two steps at one position are joined by this rule" Simplifier.rewrite 2000
  (add_simps @{thms ca_ta cb_ta} ctxt_a) "ta kK (ca (Su (Su Zu))) z" (SOME "ta kK (ca Zu) z");

val _ = registers "the condition between the premises: registered" "cong \"tb G\"" @{thm tb_refl};
val _ = transitivity_is "and the rule used has the same form"
  (declare_in ctxt0 "cong \"tb G\"" @{thm tb_refl}) "tb kK a b"
  (SOME "mmon kK \<Longrightarrow> tb kK x y \<Longrightarrow> tb kK y z \<Longrightarrow> tb kK x z");

val _ = check_text "a condition on a related term: refused, the rule printed as written"
  "A condition of this rule mentions the variable x, which does not occur in the relation \
  \\"td G\"; for efficiency, the simplifier does not allow this:\n\
  \\<lbrakk>td G x y; td G y z; okp x\<rbrakk> \<Longrightarrow> td G x z"
  (error_text (fn () => declare_in ctxt0 "cong \"td G\"" @{thm td_refl}));

val _ = check_outcome "the premises in the other order: no transitivity rule, a warning"
  (fn () => declare_in ctxt0 "cong \"te G\"" @{thm te_refl})
  "(no error)\nWARNING: The simplification cannot work on the relation \"te G\": missing \
  \transitivity rule";

(*tf: its own congruence rule before the relation is registered, then the reflexivity theorem
  without a transitivity rule, then the transitivity rule*)
val _ = check_outcome "a congruence rule of a relation not registered yet: kept, a warning"
  (fn () => declare_in ctxt0 "cong \"tf G\"" @{thm tf_cong})
  "(no error)\nWARNING: The simplification cannot work on the relation \"tf G\": missing \
  \reflexivity theorem";
val ctxt_f1 = #1 (collect (fn () => declare_in ctxt0 "cong \"tf G\"" @{thm tf_cong}));
val _ = check_outcome "no [trans] rule at all: registered, a warning"
  (fn () => declare_in ctxt_f1 "cong \"tf G\"" @{thm tf_refl})
  "(no error)\nWARNING: The simplification cannot work on the relation \"tf G\": missing \
  \transitivity rule";
val ctxt_f2 = #1 (collect (fn () => declare_in ctxt_f1 "cong \"tf G\"" @{thm tf_refl}));
val _ = transitivity_is "registered without a transitivity rule: none where it is used" ctxt_f2
  "tf kK a b" NONE;
val _ = check_rewrite "so the relation is not used" Simplifier.rewrite 2000
  (add_simps @{thms ca_tf cb_tf} ctxt_f2) "tf kK (ca (Su (Su Zu))) z"
  (SOME "tf kK (ca (Su (Su Zu))) z");
val ctxt_f3 = declare_in ctxt_f2 "trans" @{thm tf_trans};
val _ = transitivity_is "the transitivity rule declared afterwards is found" ctxt_f3 "tf kK a b"
  (SOME "tf kK x y \<Longrightarrow> tf kK y z \<Longrightarrow> tf kK x z");
val _ = check_rewrite "and the congruence rule declared first is used" Simplifier.rewrite 2000
  (add_simps @{thms ca_tf cb_tf} ctxt_f3) "tf kK (ca (Su (Su Zu))) z" (SOME "tf kK (ca Zu) z");

(*rules with the condition first, and without conditions, are read as before*)
val _ = transitivity_is "a rule with its condition first" ctxt0 "sb kK a b"
  (SOME "mmon kK \<Longrightarrow> sb kK x y \<Longrightarrow> sb kK y z \<Longrightarrow> sb kK x z");
val _ = transitivity_is "a rule without conditions" ctxt0 "sa kK a b"
  (SOME "sa kK x y \<Longrightarrow> sa kK y z \<Longrightarrow> sa kK x z");

(*conditions with a variable outside the relation*)
val _ = registers "a clean rule, then one with a variable outside: registered" "cong \"tg G\""
  @{thm tg_refl};
val _ = transitivity_is "and the rule used is the clean rule"
  (declare_in ctxt0 "cong \"tg G\"" @{thm tg_refl}) "tg kK a b"
  (SOME "tg kK x y \<Longrightarrow> tg kK y z \<Longrightarrow> tg kK x z");
val _ = check_text "no clean rule: the text with the latest rule"
  "A condition of this rule mentions the variable w, which does not occur in the relation \
  \\"ti G\"; for efficiency, the simplifier does not allow this:\n\
  \\<lbrakk>ti G x y; ti G y z; pP w\<rbrakk> \<Longrightarrow> ti G x z"
  (error_text (fn () => declare_in ctxt0 "cong \"ti G\"" @{thm ti_refl}));
val _ = registers "the rule with a variable outside, then a clean one: registered"
  "cong \"tk G\"" @{thm tk_refl};
val _ = transitivity_is "and the rule used is the clean rule, declared earlier"
  (declare_in ctxt0 "cong \"tk G\"" @{thm tk_refl}) "tk kK a b"
  (SOME "tk kK x y \<Longrightarrow> tk kK y z \<Longrightarrow> tk kK x z");

(*a symmetry rule is no entailment rule: [cong "R"] on it reads it as a congruence rule, as before*)
val _ = check_text "[cong \"sa G\"] on a symmetry rule: refused as a congruence rule"
  "Bad congruence rule: its conclusion must relate f t\<^sub>1 \<dots> t\<^sub>n to f u\<^sub>1 \<dots> u\<^sub>n, where f \
  \is a constant or fixed variable:\nsa G x y \<Longrightarrow> sa G y x"
  (error_text (fn () => declare_in ctxt0 "cong \"sa G\"" @{thm sa_sym}));

end
\<close>

text \<open>The ML functions of concept's import with the relation given as \<open>[cong "R"]\<close> takes it,
  here as \<open>rule_kind\<close> gives it: \<open>tn\<close> is not registered when its rules are added, and is
  registered afterwards.  \<open>tn_plus_kK\<close> is a copy of \<open>tn_plus\<close>.\<close>

definition tn :: "mstr \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where "tn G x y \<longleftrightarrow> x mod 4 = y mod 4"

lemma tn_refl: "tn G x x" and tn_trans: "tn G x y \<Longrightarrow> tn G y z \<Longrightarrow> tn G x z"
  and tn_cong: "G = G' \<Longrightarrow> tn G x x' \<Longrightarrow> tn G y y' \<Longrightarrow> tn G x y = tn G' x' y'"
  and ca_tn: "tn kK (ca (Su n)) (cb n)"
  by (simp_all add: tn_def ca_def cb_def)

lemma tn_plus: "tn G x x' \<Longrightarrow> tn G y y' \<Longrightarrow> tn G (x + y) (x' + y')"
  unfolding tn_def by (rule mod_add_cong)

lemma tn_plus_kK: "tn kK x x' \<Longrightarrow> tn kK y y' \<Longrightarrow> tn kK (x + y) (x' + y')"
  unfolding tn_def by (rule mod_add_cong)

ML \<open>
local
  open Extended_Cong_Test;
  val ctxt0 = \<^context>;
  fun relation_of th =
    (case Simplifier.rule_kind ctxt0 th of
      Simplifier.Extended_Rule (R, _) => R
    | _ => error "not an extended rule");
  val R = relation_of @{thm tn_plus};
  fun add opt_R th ctxt =
    Option.map Context.proof_of (Simplifier.add_extended_cong opt_R th (Context.Proof ctxt));
  fun del opt_R th ctxt =
    Context.proof_of (Simplifier.del_extended_cong opt_R th (Context.Proof ctxt));
  fun register ctxt =
    declare_in (declare_in ctxt "trans" @{thm tn_trans}) "cong \"tn G\"" @{thm tn_refl};
  fun rewrites_to name ctxt expected =
    check_rewrite name Simplifier.rewrite 2000 (add_simps @{thms ca_tn} ctxt)
      "tn kK (ca (Su Zu) + y) z" (SOME expected);
in

val _ = check "not registered, the relation given: the rule is added"
  (is_some (add (SOME R) @{thm tn_plus} ctxt0)) (K "nothing added");
val _ = check "not registered, no relation given: nothing added, as before"
  (is_none (add NONE @{thm tn_plus} ctxt0)) (K "the rule is added");
val _ = check "the relation in the kernel's form: the rule is added"
  (is_some (add (SOME (Simplifier.read_cong_relation ctxt0 "tn G")) @{thm tn_plus} ctxt0))
  (K "nothing added");
val _ = check_outcome "adding gives no warning"
  (fn () => add (SOME R) @{thm tn_plus} ctxt0) "(no error)";

val ctxt1 = the (add (SOME R) @{thm tn_plus} (the (add (SOME R) @{thm tn_cong} ctxt0)));
val ctxt2 = register ctxt1;
val _ = rewrites_to "registered afterwards: the rules added before are used" ctxt2
  "tn kK (cb Zu + y) z";
val _ = rewrites_to "without tn_plus the term stays"
  (register (the (add (SOME R) @{thm tn_cong} ctxt0))) "tn kK (ca (Su Zu) + y) z";
val _ = rewrites_to "deleted before the registration, the relation given: the term stays"
  (register (del (SOME R) @{thm tn_plus} ctxt1)) "tn kK (ca (Su Zu) + y) z";
val _ = rewrites_to "deleted before the registration, no relation given: the rule stays"
  (register (del NONE @{thm tn_plus} ctxt1)) "tn kK (cb Zu + y) z";
val _ = rewrites_to "deleted after the registration, the relation given: the term stays"
  (del (SOME R) @{thm tn_plus} ctxt2) "tn kK (ca (Su Zu) + y) z";

val _ = check "covers, the general rule's relation given, not registered: yes"
  (Simplifier.covers_extended_cong ctxt0 (SOME R) @{thm tn_plus} @{thm tn_plus_kK}) (K "no");
val _ = check "covers, the general rule and the copy swapped: no"
  (not (Simplifier.covers_extended_cong ctxt0 (SOME R) @{thm tn_plus_kK} @{thm tn_plus}))
  (K "yes");
val _ = check "covers, no relation given, not registered: no"
  (not (Simplifier.covers_extended_cong ctxt0 NONE @{thm tn_plus} @{thm tn_plus_kK})) (K "yes");
val _ = check "covers, the copy's relation given: no, since it does not read the general rule"
  (not (Simplifier.covers_extended_cong ctxt0 (SOME (relation_of @{thm tn_plus_kK}))
    @{thm tn_plus} @{thm tn_plus_kK})) (K "yes");
val _ = check "covers, no relation given, registered: yes"
  (Simplifier.covers_extended_cong ctxt2 NONE @{thm tn_plus} @{thm tn_plus_kK}) (K "no");

end
\<close>

end
