(* The texts of wrong declarations on Pure alone, word for word; each declaration made as
   "declare" makes it.  Any failing check fails the build. *)

theory Extended_Cong_Test_Pure_Texts
  imports Extended_Cong_Test_Pure_Relations
begin

consts h1 :: "i \<Rightarrow> i" h2 :: "i \<Rightarrow> i \<Rightarrow> i"

axiomatization rnt :: "i \<Rightarrow> i \<Rightarrow> prop" and rnr :: "i \<Rightarrow> i \<Rightarrow> prop" where
  rnt_refl: "PROP rnt x x" and
  ok1: "PROP eqr x x' \<Longrightarrow> PROP eqr (h1 x) (h1 x')" and
  ok_frozen: "PROP eqr x x' \<Longrightarrow> PROP eqr (h2 x y) (h2 x' y)" and
  unregistered: "PROP rnr x x' \<Longrightarrow> PROP rnr (h1 x) (h1 x')" and
  bad_undetermined: "PROP rs H x x' \<Longrightarrow> PROP eqr (h1 x) (h1 x')" and
  bad_shape: "PROP eqr x x' \<Longrightarrow> PROP eqr (h1 x) x'" and
  bad_two: "PROP eqr x x' \<Longrightarrow> PROP rw x x' \<Longrightarrow> PROP eqr (h1 x) (h1 x')" and
  ordc: "x \<equiv> x' \<Longrightarrow> h1 x \<equiv> h1 x'" and
  unregistered_eq: "PROP rnr x x' \<Longrightarrow> PROP rnr y y' \<Longrightarrow> (PROP rnr x y \<equiv> PROP rnr x' y')" and
  other_parameter: "PROP rs G x x' \<Longrightarrow> PROP rs G (h1 x) (h1 x')"

lemma rvar_refl: assumes "\<And>x. PROP R x x" shows "PROP R x x" by (rule assms)

ML \<open>
local
  open Extended_Cong_Test;
  val thy = \<^theory>;
  fun t name text ths expected = check_outcome name (fn () => declare thy text ths) expected;
in

val _ = t "a correct rule: nothing" "cong \"eqr\"" @{thms ok1} "(no error)";

val _ = t "no transitivity rule: registered, a warning" "cong \"rnt\"" @{thms rnt_refl}
  "(no error)\nWARNING: The simplification cannot work on the relation rnt: missing transitivity rule";

val _ = t "the head a variable of undetermined type" "cong \"R\"" @{thms rvar_refl}
  "ERROR: Bad relation R: its head must be a constant or fixed variable";

(*in Pure the parentheses are needed: \<equiv> binds less than \<lambda>*)
val _ = t "the converse of \<equiv>" "cong \"\<lambda>x y. (y \<equiv> x)\""
  [Drule.reflexive_thm]
  "ERROR: Bad relation \"\<lambda>x y. (y \<equiv> x)\": the converse of an equality cannot be registered";

val _ = t "a relation not registered yet: kept, a warning" "cong \"rnr\"" @{thms unregistered}
  "(no error)\nWARNING: The simplification cannot work on the relation rnr: missing reflexivity theorem";

val _ = t "the argument against the conclusion" "cong \"rw\"" @{thms ok1}
  "ERROR: The conclusion is not a statement of the relation rw:\n\
  \eqr x x' \<Longrightarrow> eqr (h1 x) (h1 x')";

(*the same relation with another parameter: the conclusion's relation named*)
val _ = t "the argument against the conclusion, another parameter" "cong \"rs gK\""
  @{thms other_parameter}
  "ERROR: This rule is about the relation \"rs G\", not about the relation \"rs gK\":\n\
  \rs G x x' \<Longrightarrow> rs G (h1 x) (h1 x')";

val _ = t "a variable no match determines" "cong \"eqr\"" @{thms bad_undetermined}
  "ERROR: Bad congruence rule: the variable H occurs neither on the left-hand side nor in the \
  \relation of the conclusion, so the simplifier cannot instantiate it:\n\
  \rs H x x' \<Longrightarrow> eqr (h1 x) (h1 x')";

val _ = t "[cong] on a rule of another relation" "cong" @{thms ok1}
  "ERROR: This congruence rule concludes a statement of the relation eqr: declare it with \
  \[cong \"eqr\"]:\neqr x x' \<Longrightarrow> eqr (h1 x) (h1 x')";

val _ = t "the conclusion's shape" "cong \"eqr\"" @{thms bad_shape}
  "ERROR: Bad congruence rule: its conclusion must relate f t\<^sub>1 \<dots> t\<^sub>n to \
  \f u\<^sub>1 \<dots> u\<^sub>n, where f is a constant or fixed variable:\n\
  \eqr x x' \<Longrightarrow> eqr (h1 x) x'";

val _ = t "two rewritings of an argument" "cong \"eqr\"" @{thms bad_two}
  "ERROR: Bad congruence rule: the argument x has two rewritings:\n\
  \\<lbrakk>eqr x x'; rw x x'\<rbrakk> \<Longrightarrow> eqr (h1 x) (h1 x')";

val _ = t "[cong del] on a rule of another relation" "cong del" @{thms ok1}
  "ERROR: This congruence rule concludes a statement of the relation eqr: delete it with \
  \[cong del \"eqr\"]:\neqr x x' \<Longrightarrow> eqr (h1 x) (h1 x')";

val _ = t "[cong] on a reflexivity theorem" "cong" @{thms eqr_refl}
  "ERROR: This is a reflexivity theorem: register its relation with [cong \"eqr\"]:\n\
  \eqr x x";

val _ = t "[cong] on a reflexivity theorem of a relation not registered" "cong" @{thms rnt_refl}
  "ERROR: This is a reflexivity theorem: register its relation with [cong \"rnt\"]:\n\
  \rnt x x";

val _ = t "[cong del] on a reflexivity theorem" "cong del" @{thms eqr_refl}
  "ERROR: A registered relation cannot be removed:\neqr x x";

val _ = t "(warning) an argument not rewritten" "cong \"eqr\"" @{thms ok_frozen}
  "(no error)\nWARNING: This congruence rule does not rewrite the argument y, so the \
  \simplifier leaves y unchanged wherever it uses this rule:\n\
  \eqr x x' \<Longrightarrow> eqr (h2 x y) (h2 x' y)";

(*an extended rule whose conclusion is \<equiv> names the relation of a rewriting*)
val _ = t "[cong] on an extended rule concluding \<equiv>" "cong" @{thms rs_cong}
  "ERROR: This congruence rule rewrites by the relation \"rs G\": declare it with \
  \[cong \"rs G\"]:\n\<lbrakk>G \<equiv> G'; rs G x x'; rs G y y'\<rbrakk> \<Longrightarrow> rs G x y \<equiv> rs G' x' y'";

val _ = t "[cong del] on an extended rule concluding \<equiv>" "cong del" @{thms rs_cong}
  "ERROR: This congruence rule rewrites by the relation \"rs G\": delete it with \
  \[cong del \"rs G\"]:\n\<lbrakk>G \<equiv> G'; rs G x x'; rs G y y'\<rbrakk> \<Longrightarrow> rs G x y \<equiv> rs G' x' y'";

val _ = t "\<equiv> written on an extended rule concluding \<equiv>" "cong \"\<lambda>x y. (x \<equiv> y)\""
  @{thms eqr_cong}
  "ERROR: This congruence rule rewrites by the relation eqr: declare it with [cong \"eqr\"]:\n\
  \\<lbrakk>eqr x x'; eqr y y'\<rbrakk> \<Longrightarrow> eqr x y \<equiv> eqr x' y'";

val _ = t "a relation of no rewriting" "cong \"rw\"" @{thms eqr_cong}
  "ERROR: Neither the conclusion nor a rewriting of this rule is a statement of the relation \
  \rw:\n\<lbrakk>eqr x x'; eqr y y'\<rbrakk> \<Longrightarrow> eqr x y \<equiv> eqr x' y'";

val _ = t "a relation on an ordinary rule concluding \<equiv>" "cong \"eqr\"" @{thms ordc}
  "ERROR: Neither the conclusion nor a rewriting of this rule is a statement of the relation \
  \eqr:\nx \<equiv> x' \<Longrightarrow> h1 x \<equiv> h1 x'";

val _ = t "the relation of a rewriting: nothing" "cong \"rs G\"" @{thms rs_cong} "(no error)";

val _ = t "a relation not registered yet, the conclusion \<equiv>: kept, a warning" "cong \"rnr\""
  @{thms unregistered_eq}
  "(no error)\nWARNING: The simplification cannot work on the relation rnr: missing reflexivity theorem";

end
\<close>

end
