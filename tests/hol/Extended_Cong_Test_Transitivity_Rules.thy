(* The transitivity rule of a relation is found by its shape where the relation is used: the
   premises R x y and R y z in this order at any places, the other premises conditions; the rule
   used has the conditions first.  A condition on a related term is refused, with the rule
   printed as written; the premises in the other order are no transitivity rule.  A later rule
   whose condition mentions a variable outside the relation does not hide an earlier one that
   passes.  A relation without a transitivity rule is registered with a warning and used once one
   is declared; a congruence rule may come before the relation is registered.  The ML functions
   of concept's import, given the relation as [cong "R"] takes it, read such a rule too.  A
   premise whose relation is neither registered nor written is read by its shape; it counts where
   a relation is written, "(=)" too, and stock's rules stay with stock otherwise.  A premise
   that relates an unchanged argument to itself is a condition, however its relation is read.
   Each registration is made in ML, so that a refusal is a result.  Any failing check fails the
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

text \<open>A premise whose relation is neither registered nor the one written is read by its shape:
  the argument \<open>t\<close> first, then a new variable \<open>u\<close> unlike \<open>t\<close>; each relation of the rule not
  registered gets a warning.  A declaration that writes a relation, \<open>"(=)"\<close> too, counts such a
  relation; \<open>[cong]\<close>, \<open>cong:\<close> and \<open>NONE\<close> do not, so a rule stock takes stays with stock.
  \<open>tp\<close> is registered, \<open>tq\<close> and \<open>tr\<close> are not.\<close>

definition tp :: "mstr \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where "tp G x y \<longleftrightarrow> x mod 4 = y mod 4"
definition tq :: "int \<Rightarrow> int \<Rightarrow> bool" where "tq x y \<longleftrightarrow> x mod 4 = y mod 4"
definition tr :: "int \<Rightarrow> int \<Rightarrow> bool" where "tr x y \<longleftrightarrow> x mod 4 = y mod 4"
definition m4 :: "int \<Rightarrow> int" where "m4 x = x mod 4"
definition pl :: "int \<Rightarrow> int \<Rightarrow> int" where "pl x y = (x + y) mod 4"
definition ap :: "(int \<Rightarrow> int) \<Rightarrow> int \<Rightarrow> int" where "ap f x = f x"
definition q4 :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool"
  where "q4 a b x y \<longleftrightarrow> a = b \<and> x mod 4 = y mod 4"

lemma tp_refl: "tp G x x" and tp_trans: "tp G x y \<Longrightarrow> tp G y z \<Longrightarrow> tp G x z"
  and tp_cong: "G = G' \<Longrightarrow> tp G x x' \<Longrightarrow> tp G y y' \<Longrightarrow> tp G x y = tp G' x' y'"
  and tq_refl: "tq x x" and tq_trans: "tq x y \<Longrightarrow> tq y z \<Longrightarrow> tq x z"
  and ca_tq: "tq (ca (Su n)) (cb n)"
  by (simp_all add: tp_def tq_def ca_def cb_def)

text \<open>Rules of \<open>tp\<close> whose premises are of \<open>tq\<close>, of \<open>tq\<close> and \<open>tr\<close>, and of \<open>tq\<close> written
  \<open>R u t\<close>.\<close>

lemma tp_tq: "tq x x' \<Longrightarrow> tq y y' \<Longrightarrow> tp G (x + y) (x' + y')"
  unfolding tp_def tq_def by (rule mod_add_cong)

lemma tp_tq_tr: "tq x x' \<Longrightarrow> tr y y' \<Longrightarrow> tp G (x + y) (x' + y')"
  unfolding tp_def tq_def tr_def by (rule mod_add_cong)

lemma tp_conv: "tq x' x \<Longrightarrow> tq y y' \<Longrightarrow> tp G (x + y) (x' + y')"
  unfolding tp_def tq_def by (rule mod_add_cong) simp_all

text \<open>Equality rules: of \<open>tq\<close> alone; of \<open>tp kK\<close> and \<open>tq\<close>; with a condition that relates an
  unchanged argument to itself, by \<open>tq\<close> or by \<open>=\<close>; a condition \<open>q4 y y x x'\<close>, where \<open>y\<close>
  stands twice beside the pair; with two rewritings of one argument, which fails a check.\<close>

lemma tq_m4: "tq x x' \<Longrightarrow> m4 x = m4 x'"
  by (simp add: tq_def m4_def)

lemma tp_tq_pl: "tp kK x x' \<Longrightarrow> tq y y' \<Longrightarrow> pl x y = pl x' y'"
  unfolding tp_def tq_def pl_def by (rule mod_add_cong)

lemma tp_pyy: "tp kK x x' \<Longrightarrow> tq y y \<Longrightarrow> pl x y = pl x' y"
  unfolding tp_def pl_def by (rule mod_add_cong) simp_all

lemma eq_pyy: "x = x' \<Longrightarrow> tq y y \<Longrightarrow> pl x y = pl x' y"
  by simp

lemma tq_pyy: "tq x x' \<Longrightarrow> tq y y \<Longrightarrow> pl x y = pl x' y"
  unfolding tq_def pl_def by (rule mod_add_cong) simp_all

lemma eq_yy: "x = x' \<Longrightarrow> y = y \<Longrightarrow> pl x y = pl x' y"
  by simp

lemma q4_pl: "q4 y y x x' \<Longrightarrow> pl x y = pl x' y"
  unfolding q4_def pl_def by (auto intro: mod_add_cong)

lemma eq_tq_m4: "x = x' \<Longrightarrow> tq x x' \<Longrightarrow> m4 x = m4 x'"
  by simp

text \<open>A respectfulness condition on an unchanged argument.\<close>

lemma tp_resp: "rel_fun (tp G) (tp G) f f \<Longrightarrow> tp G x x' \<Longrightarrow> tp G (ap f x) (ap f x')"
  unfolding ap_def by (erule rel_funD)

ML \<open>
local
  open Extended_Cong_Test;
  val ctxt0 = \<^context>;
  fun quiet f = #1 (collect f);
  fun register_tq ctxt =
    quiet (fn () => declare_in (declare_in ctxt "trans" @{thm tq_trans}) "cong \"tq\"" @{thm tq_refl});
  val ctxt_p =
    quiet (fn () =>
      declare_in (declare_in (declare_in ctxt0 "trans" @{thm tp_trans}) "cong \"tp G\""
        @{thm tp_refl}) "cong \"tp G\"" @{thm tp_cong});
  val ctxt_q = register_tq ctxt_p;
  fun kind_in ctxt th =
    (case Simplifier.rule_kind ctxt th of
      Simplifier.Extended_Rule (R, {unregistered}) =>
        "extended rule of " ^ term_text ctxt R ^ ", not registered: " ^
          commas (map (term_text ctxt) unregistered)
    | Simplifier.Ordinary_Rule => "ordinary rule"
    | Simplifier.Other_Theorem => "other theorem"
    | _ => "another kind");
  val kind = kind_in ctxt_p;
  fun reading_in ctxt opt_R th =
    (case Simplifier.read_cong ctxt opt_R th of
      Simplifier.Ordinary => "Ordinary"
    | Simplifier.Reflexivity _ => "Reflexivity"
    | Simplifier.Extended _ => "Extended"
    | Simplifier.Refused text => "Refused: " ^ plain text);
  val reading = reading_in ctxt_p;
  fun relation s = SOME (Simplifier.read_cong_relation ctxt_p s);
  val m4 = \<^const_name>\<open>m4\<close>;
  val pl = \<^const_name>\<open>pl\<close>;
  val not_registered =
    "WARNING: The simplification cannot work on the relation tq: missing reflexivity theorem";
in

(*a rule of a registered relation whose premises are of a relation not registered*)
val _ = check_outcome "[cong \"tp G\"], the premises' tq not registered: kept, a warning"
  (fn () => declare_in ctxt_p "cong \"tp G\"" @{thm tp_tq}) ("(no error)\n" ^ not_registered);
val ctxt_a = quiet (fn () => declare_in ctxt_p "cong \"tp G\"" @{thm tp_tq});
val _ = check_rewrite "before tq is registered the rule is not used" Simplifier.rewrite 2000
  (add_simps @{thms ca_tq} ctxt_a) "tp kK (ca (Su Zu) + y) z" (SOME "tp kK (ca (Su Zu) + y) z");
val _ = check_rewrite "tq registered afterwards: the rule is used" Simplifier.rewrite 2000
  (add_simps @{thms ca_tq} (register_tq ctxt_a)) "tp kK (ca (Su Zu) + y) z"
  (SOME "tp kK (cb Zu + y) z");
val _ = check_text "read_cong (SOME (tp G)): an extended rule" "Extended"
  (reading (relation "tp G") @{thm tp_tq});
val _ = check_text "read_cong NONE: an extended rule" "Extended" (reading NONE @{thm tp_tq});
val _ = check_outcome "two relations not registered: two warnings"
  (fn () => declare_in ctxt_p "cong \"tp G\"" @{thm tp_tq_tr})
  ("(no error)\n" ^ not_registered ^
    "\nWARNING: The simplification cannot work on the relation tr: missing reflexivity theorem");

(*R u t: a condition, so the rule is refused as before; rule_kind no longer reads the converse*)
val _ = check_outcome "a premise written R u t: refused, x' is not determined"
  (fn () => declare_in ctxt_p "cong \"tp G\"" @{thm tp_conv})
  "ERROR: Bad congruence rule: the argument x' of the right-hand side must be the argument x of \
  \the left-hand side, or the result of a rewriting of x:\n\
  \\<lbrakk>tq x' x; tq y y'\<rbrakk> \<Longrightarrow> tp G (x + y) (x' + y')";
val _ = check_text "rule_kind of a rule with a premise written R u t" "other theorem"
  (kind @{thm tp_conv});

(*an equality rule whose relations are not registered: stock's, unless "(=)" is written*)
val _ = check_text "[cong]: stock's rule, no warning"
  "accepted; ordinary: tq ?x ?x' \<Longrightarrow> m4 ?x \<equiv> m4 ?x' / extended: none / weak: true"
  (try_text ctxt_p "cong" @{thm tq_m4} m4);
val _ = check_outcome "[cong]: no warning" (fn () => declare_in ctxt_p "cong" @{thm tq_m4})
  "(no error)";
val _ = check_text "cong:: stock's rule"
  "accepted; ordinary: tq ?x ?x' \<Longrightarrow> m4 ?x \<equiv> m4 ?x' / extended: none / weak: true"
  (try_modifier ctxt_p "cong:" @{thm tq_m4} m4);
val _ = check_text "read_cong NONE: an ordinary rule" "Ordinary" (reading NONE @{thm tq_m4});
val _ = check_outcome "[cong \"(=)\"]: the relation read by the shape counts"
  (fn () => declare_in ctxt_p "cong \"(=)\"" @{thm tq_m4})
  "ERROR: This congruence rule rewrites by the relation tq: declare it with [cong \"tq\"]:\n\
  \tq x x' \<Longrightarrow> m4 x = m4 x'";
val _ = check_text "read_cong (SOME (=)): refused, as [cong \"(=)\"]"
  "Refused: This congruence rule rewrites by the relation tq: declare it with [cong \"tq\"]:\n\
  \tq x x' \<Longrightarrow> m4 x = m4 x'"
  (reading (relation "(=)") @{thm tq_m4});
val _ = check_rewrite "[cong], then tq registered: stock's rule, not rewriting by tq"
  Simplifier.rewrite 2000
  (add_simps @{thms ca_tq} (register_tq (quiet (fn () => declare_in ctxt_p "cong" @{thm tq_m4}))))
  "m4 (ca (Su Zu)) = w" (SOME "m4 (ca (Su Zu)) = w");
val _ = check_rewrite "[cong \"tq\"], then tq registered: rewriting by tq" Simplifier.rewrite 2000
  (add_simps @{thms ca_tq}
    (register_tq (quiet (fn () => declare_in ctxt_p "cong \"tq\"" @{thm tq_m4}))))
  "m4 (ca (Su Zu)) = w" (SOME "m4 (cb Zu) = w");

(*deleting it: [cong del "(=)"] is the inverse of [cong "(=)"]; once tq is registered, only
  an ordinary rule's deletion would find the rule, and none applies*)
val ctxt_d1 = quiet (fn () => declare_in ctxt_p "cong" @{thm tq_m4});
val ctxt_d2 = register_tq ctxt_d1;
val stock = "accepted; ordinary: tq ?x ?x' \<Longrightarrow> m4 ?x \<equiv> m4 ?x' / extended: none / weak: true";
val _ = check_text "[cong], then [cong del \"(=)\"]: refused"
  "error: This congruence rule rewrites by the relation tq: delete it with [cong del \"tq\"]:\n\
  \tq x x' \<Longrightarrow> m4 x = m4 x'"
  (try_text ctxt_d1 "cong del \"(=)\"" @{thm tq_m4} m4);
val _ = check_text "[cong], then [cong del \"tq\"]: stock's rule stays" stock
  (try_text ctxt_d1 "cong del \"tq\"" @{thm tq_m4} m4);
val _ = check_text "[cong], then [cong del]: removed"
  "accepted; ordinary: none / extended: none / weak: false"
  (try_text ctxt_d1 "cong del" @{thm tq_m4} m4);
val _ = check_text "[cong], tq registered, then [cong del]: refused"
  "error: This congruence rule rewrites by the relation tq: delete it with [cong del \"tq\"]:\n\
  \tq x x' \<Longrightarrow> m4 x = m4 x'"
  (try_text ctxt_d2 "cong del" @{thm tq_m4} m4);
val _ = check_text "[cong], tq registered, then [cong del \"tq\"]: stock's rule stays" stock
  (try_text ctxt_d2 "cong del \"tq\"" @{thm tq_m4} m4);
val _ = check_text "[cong], tq registered, then cong del:: stock's rule stays" stock
  (try_modifier ctxt_d2 "cong del:" @{thm tq_m4} m4);

(*an equality rule that fails a check: stock's, unchecked, unless "(=)" is written*)
val stock2 =
  "accepted; ordinary: \<lbrakk>?x \<equiv> ?x'; tq ?x ?x'\<rbrakk> \<Longrightarrow> m4 ?x \<equiv> m4 ?x' / extended: none / \
  \weak: true";
val _ = check_text "[cong] on a rule with two rewritings of x: stock's rule" stock2
  (try_text ctxt_p "cong" @{thm eq_tq_m4} m4);
val _ = check_outcome "[cong] on it: no warning"
  (fn () => declare_in ctxt_p "cong" @{thm eq_tq_m4}) "(no error)";
val _ = check_text "cong: on it: stock's rule" stock2
  (try_modifier ctxt_p "cong:" @{thm eq_tq_m4} m4);
val _ = check_text "read_cong NONE on it: an ordinary rule" "Ordinary"
  (reading NONE @{thm eq_tq_m4});
val _ = check_outcome "[cong \"(=)\"] on it: the check's text"
  (fn () => declare_in ctxt_p "cong \"(=)\"" @{thm eq_tq_m4})
  "ERROR: Bad congruence rule: the argument x has two rewritings:\n\
  \\<lbrakk>x = x'; tq x x'\<rbrakk> \<Longrightarrow> m4 x = m4 x'";
val _ = check_text "rule_kind of it" "other theorem" (kind @{thm eq_tq_m4});

(*concept E's case: a registered relation and one not registered*)
val _ = check_outcome "[cong \"tp kK\"] on a rule of tp kK and tq: kept, a warning"
  (fn () => declare_in ctxt_p "cong \"tp kK\"" @{thm tp_tq_pl}) ("(no error)\n" ^ not_registered);
val _ = check_outcome "[cong] on it: it rewrites by tp kK"
  (fn () => declare_in ctxt_p "cong" @{thm tp_tq_pl})
  "ERROR: This congruence rule rewrites by the relation \"tp kK\": declare it with \
  \[cong \"tp kK\"]:\n\<lbrakk>tp kK x x'; tq y y'\<rbrakk> \<Longrightarrow> pl x y = pl x' y'";
val _ = check_text "read_cong (SOME (tp kK)) on it: an extended rule" "Extended"
  (reading (relation "tp kK") @{thm tp_tq_pl});
val _ = check_text "read_cong NONE on it: an extended rule" "Extended"
  (reading NONE @{thm tp_tq_pl});
val _ = check_rewrite "tq registered afterwards: the rule is used" Simplifier.rewrite 2000
  (add_simps @{thms ca_tq}
    (register_tq (quiet (fn () => declare_in ctxt_p "cong \"tp kK\"" @{thm tp_tq_pl}))))
  "pl x (ca (Su Zu)) = w" (SOME "pl x (cb Zu) = w");

(*a condition relating an unchanged argument to itself stays a condition: read by the shape*)
val _ = check_outcome "[cong \"tp kK\"] with a condition tq y y: kept, y frozen"
  (fn () => declare_in ctxt_p "cong \"tp kK\"" @{thm tp_pyy})
  "(no error)\nWARNING: This congruence rule does not rewrite the argument y, so the simplifier \
  \leaves y unchanged wherever it uses this rule:\n\
  \\<lbrakk>tp kK x x'; tq y y\<rbrakk> \<Longrightarrow> pl x y = pl x' y";
val _ = check_text "read_cong NONE on it: an extended rule" "Extended"
  (reading NONE @{thm tp_pyy});
val _ = check_text "rule_kind on it" "extended rule of tp kK, not registered: "
  (kind @{thm tp_pyy});
val _ = check_outcome "[cong \"tp G\"] with a respectfulness condition: kept, f frozen"
  (fn () => declare_in ctxt_p "cong \"tp G\"" @{thm tp_resp})
  "(no error)\nWARNING: This congruence rule does not rewrite the argument f, so the simplifier \
  \leaves f unchanged wherever it uses this rule:\n\
  \\<lbrakk>rel_fun (tp G) (tp G) f f; tp G x x'\<rbrakk> \<Longrightarrow> tp G (ap f x) (ap f x')";
val _ = check_text "rule_kind with a respectfulness condition"
  "extended rule of tp ?G, not registered: " (kind @{thm tp_resp});
val _ = check_text "[cong \"(=)\"] on an equality rule with a condition tq y y: stock's"
  "accepted; ordinary: \<lbrakk>?x \<equiv> ?x'; tq ?y ?y\<rbrakk> \<Longrightarrow> pl ?x ?y \<equiv> pl ?x' ?y / \
  \extended: none / weak: true"
  (try_text ctxt_p "cong \"(=)\"" @{thm eq_pyy} pl);

(*such a premise is a condition also where its relation is written or registered (ctxt_q)*)
fun frozen_y rule =
  "WARNING: This congruence rule does not rewrite the argument y, so the simplifier leaves y \
  \unchanged wherever it uses this rule:\n" ^ rule;
fun by_tq rule =
  "This congruence rule rewrites by the relation tq: declare it with [cong \"tq\"]:\n" ^ rule;
fun no_tq rule =
  "ERROR: Neither the conclusion nor a rewriting of this rule is a statement of the relation \
  \tq:\n" ^ rule;
val tq_pyy = "\<lbrakk>tq x x'; tq y y\<rbrakk> \<Longrightarrow> pl x y = pl x' y";
val tp_pyy = "\<lbrakk>tp kK x x'; tq y y\<rbrakk> \<Longrightarrow> pl x y = pl x' y";
val eq_pyy = "\<lbrakk>x = x'; tq y y\<rbrakk> \<Longrightarrow> pl x y = pl x' y";
val stock_pyy =
  "accepted; ordinary: \<lbrakk>?x \<equiv> ?x'; tq ?y ?y\<rbrakk> \<Longrightarrow> pl ?x ?y \<equiv> pl ?x' ?y / \
  \extended: none / weak: true";
val _ = check_outcome "[cong \"tq\"] with a condition tq y y: kept, y frozen"
  (fn () => declare_in ctxt_p "cong \"tq\"" @{thm tq_pyy})
  ("(no error)\n" ^ frozen_y tq_pyy ^ "\n" ^ not_registered);
val _ = check_outcome "[cong \"tq\"] on it, tq registered: kept, y frozen"
  (fn () => declare_in ctxt_q "cong \"tq\"" @{thm tq_pyy}) ("(no error)\n" ^ frozen_y tq_pyy);
val _ = check_outcome "[cong \"(=)\"] on it: it rewrites by tq"
  (fn () => declare_in ctxt_p "cong \"(=)\"" @{thm tq_pyy}) ("ERROR: " ^ by_tq tq_pyy);
val _ = check_outcome "[cong \"(=)\"] on it, tq registered: it rewrites by tq"
  (fn () => declare_in ctxt_q "cong \"(=)\"" @{thm tq_pyy}) ("ERROR: " ^ by_tq tq_pyy);
val _ = check_text "[cong] on it: stock's rule"
  "accepted; ordinary: \<lbrakk>tq ?x ?x'; tq ?y ?y\<rbrakk> \<Longrightarrow> pl ?x ?y \<equiv> pl ?x' ?y / extended: none / \
  \weak: true"
  (try_text ctxt_p "cong" @{thm tq_pyy} pl);
val _ = check_text "[cong] on it, tq registered: it rewrites by tq" ("error: " ^ by_tq tq_pyy)
  (try_text ctxt_q "cong" @{thm tq_pyy} pl);
val _ = check_text "read_cong (SOME tq) on it: an extended rule" "Extended"
  (reading (relation "tq") @{thm tq_pyy});
val _ = check_text "read_cong (SOME tq) on it, tq registered: an extended rule" "Extended"
  (reading_in ctxt_q (relation "tq") @{thm tq_pyy});
val _ = check_text "read_cong NONE on it: an ordinary rule" "Ordinary"
  (reading NONE @{thm tq_pyy});
val _ = check_text "read_cong NONE on it, tq registered: an extended rule" "Extended"
  (reading_in ctxt_q NONE @{thm tq_pyy});
val _ = check_text "rule_kind on it" "extended rule of tq, not registered: tq"
  (kind @{thm tq_pyy});
val _ = check_text "rule_kind on it, tq registered" "extended rule of tq, not registered: "
  (kind_in ctxt_q @{thm tq_pyy});
val ctxt_b = add_simps @{thms ca_tq} (quiet (fn () => declare_in ctxt_q "cong \"tq\"" @{thm tq_pyy}));
val ctxt_c =
  add_simps @{thms ca_tq} (register_tq (quiet (fn () => declare_in ctxt_p "cong \"tq\"" @{thm tq_pyy})));
val _ = check_rewrite "tq registered before the rule: x rewritten, the condition tq y y proved"
  Simplifier.rewrite 2000 ctxt_b "pl (ca (Su Zu)) y = w" (SOME "pl (cb Zu) y = w");
val _ = check_rewrite "tq registered before the rule: y frozen"
  Simplifier.rewrite 2000 ctxt_b "pl x (ca (Su Zu)) = w" (SOME "pl x (ca (Su Zu)) = w");
val _ = check_rewrite "tq registered after the rule: x rewritten, the condition tq y y proved"
  Simplifier.rewrite 2000 ctxt_c "pl (ca (Su Zu)) y = w" (SOME "pl (cb Zu) y = w");
val _ = check_rewrite "tq registered after the rule: y frozen"
  Simplifier.rewrite 2000 ctxt_c "pl x (ca (Su Zu)) = w" (SOME "pl x (ca (Su Zu)) = w");
val _ = check_outcome "[cong \"tp kK\"] with a condition tq y y, tq registered: kept, y frozen"
  (fn () => declare_in ctxt_q "cong \"tp kK\"" @{thm tp_pyy}) ("(no error)\n" ^ frozen_y tp_pyy);
val _ = check_outcome "[cong \"tq\"] on it: tq is the relation of no rewriting"
  (fn () => declare_in ctxt_p "cong \"tq\"" @{thm tp_pyy}) (no_tq tp_pyy);
val _ = check_outcome "[cong \"tq\"] on it, tq registered: tq is the relation of no rewriting"
  (fn () => declare_in ctxt_q "cong \"tq\"" @{thm tp_pyy}) (no_tq tp_pyy);
val _ = check_text "rule_kind on it, tq registered" "extended rule of tp kK, not registered: "
  (kind_in ctxt_q @{thm tp_pyy});
val _ = check_text "read_cong NONE on it, tq registered: an extended rule" "Extended"
  (reading_in ctxt_q NONE @{thm tp_pyy});
val _ = check_text "[cong \"(=)\"] on the equality rule with a condition tq y y, tq registered"
  stock_pyy (try_text ctxt_q "cong \"(=)\"" @{thm eq_pyy} pl);
val _ = check_text "[cong] on it, tq registered: stock's rule" stock_pyy
  (try_text ctxt_q "cong" @{thm eq_pyy} pl);
val _ = check_text "cong: on it, tq registered: stock's rule" stock_pyy
  (try_modifier ctxt_q "cong:" @{thm eq_pyy} pl);
val _ = check_outcome "[cong \"tq\"] on it, tq registered: tq is the relation of no rewriting"
  (fn () => declare_in ctxt_q "cong \"tq\"" @{thm eq_pyy}) (no_tq eq_pyy);
val _ = check_text "rule_kind on it, tq registered" "ordinary rule" (kind_in ctxt_q @{thm eq_pyy});
val _ = check_text "[cong] with a condition y = y: stock's rule"
  "accepted; ordinary: \<lbrakk>?x \<equiv> ?x'; ?y \<equiv> ?y\<rbrakk> \<Longrightarrow> pl ?x ?y \<equiv> pl ?x' ?y / extended: none / \
  \weak: true"
  (try_text ctxt_p "cong" @{thm eq_yy} pl);
val _ = check_text "rule_kind with a condition y = y" "ordinary rule" (kind @{thm eq_yy});

(*y twice beside the pair (x, x'): read by the shape*)
val _ = check_text "rule_kind with q4 y y x x'"
  "extended rule of q4 ?y ?y, not registered: q4 ?y ?y" (kind @{thm q4_pl});
val _ = check_text "[cong] with q4 y y x x': stock's rule"
  "accepted; ordinary: q4 ?y ?y ?x ?x' \<Longrightarrow> pl ?x ?y \<equiv> pl ?x' ?y / extended: none / \
  \weak: true"
  (try_text ctxt_p "cong" @{thm q4_pl} pl);
val _ = check_outcome "[cong \"(=)\"] with q4 y y x x': it rewrites by q4 y y"
  (fn () => declare_in ctxt_p "cong \"(=)\"" @{thm q4_pl})
  "ERROR: This congruence rule rewrites by the relation \"q4 y y\": declare it with \
  \[cong \"q4 y y\"]:\nq4 y y x x' \<Longrightarrow> pl x y = pl x' y";

end
\<close>

end
