(* The texts of wrong declarations not checked on Pure alone, word for word: a relation whose
   related terms are not arguments of its head; a condition of a reflexivity theorem on a related
   term; the result of a rewriting in a condition, in the relation of a rewriting, elsewhere; an
   argument of the right-hand side that is neither the old one nor a result; a relation that
   mentions a bound variable of its rewriting; hypotheses that mention later, own or undetermined
   values; two arguments not rewritten.  Each declaration made as "declare" makes it.  Any
   failing check fails the build. *)

theory Extended_Cong_Test_Texts
  imports Extended_Cong_Test_Relations
begin

definition pp :: "int \<times> int \<Rightarrow> bool" where "pp p \<longleftrightarrow> True"
definition rz :: "mstr \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where "rz G x y \<longleftrightarrow> True"
definition h :: "int \<Rightarrow> int" where "h x = 0"
definition h2 :: "int \<Rightarrow> int \<Rightarrow> int" where "h2 x y = 0"
definition h3 :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int" where "h3 x y w = 0"
definition hf :: "(int \<Rightarrow> int) \<Rightarrow> int" where "hf u = 0"
definition gz :: "int \<Rightarrow> mstr" where "gz y = kK"

lemma pp_refl: "pp (x, x)"
  and rz_refl: "okp x \<Longrightarrow> rz G x x"
  and rz_trans [trans]: "rz G x y \<Longrightarrow> rz G y z \<Longrightarrow> rz G x z"
  by (simp_all add: pp_def rz_def okp_def)

lemma bad_condition: "pP x' \<Longrightarrow> ru G x x' \<Longrightarrow> ru G (h x) (h x')"
  and bad_relation: "ru G y y' \<Longrightarrow> ru (gz y') x x' \<Longrightarrow> ru G (h2 x y) (h2 x' y')"
  and bad_elsewhere: "ru G x x' \<Longrightarrow> ru G (h2 x x') (h2 x' x')"
  and bad_right: "ru G x x' \<Longrightarrow> ru G (h2 x y) (h2 x' z)"
  and bad_bound: "(\<And>z. ru (gz z) (u z) (u' z)) \<Longrightarrow> ru G (hf u) (hf u')"
  and bad_later: "(hp y' \<Longrightarrow> ru G x x') \<Longrightarrow> ru G y y' \<Longrightarrow> ru G (h2 x y) (h2 x' y')"
  and bad_itself: "(hp x' \<Longrightarrow> ru G x x') \<Longrightarrow> ru G (h x) (h x')"
  and bad_nothing: "(hp w \<Longrightarrow> ru G x x') \<Longrightarrow> ru G (h x) (h x')"
  and two_frozen: "ru G x x' \<Longrightarrow> ru G (h3 x y w) (h3 x' y w)"
  by (simp_all add: h_def h2_def h3_def hf_def ru_def)

ML \<open>
local
  open Extended_Cong_Test;
  val thy = \<^theory>;
  fun t name text ths expected = check_outcome name (fn () => declare thy text ths) expected;
in

val _ = t "the related terms not arguments of the head" "cong \"\<lambda>x y. pp (x, y)\""
  @{thms pp_refl}
  "ERROR: Bad relation \"\<lambda>x y. pp (x, y)\": x and y must be arguments of its head pp, each \
  \occurring nowhere else";

val _ = t "a condition of the reflexivity theorem on a related term" "cong \"rz G\"" @{thms rz_refl}
  "ERROR: A condition of this rule mentions the variable x, which does not occur in the relation \
  \\"rz G\"; for efficiency, the simplifier does not allow this:\nokp x \<Longrightarrow> rz G x x";

val _ = t "the result of a rewriting in a condition" "cong \"ru G\"" @{thms bad_condition}
  "ERROR: Bad congruence rule: the simplifier proves the condition \"pP x'\" before any \
  \rewriting, but x' is the result of a rewriting:\n\
  \\<lbrakk>pP x'; ru G x x'\<rbrakk> \<Longrightarrow> ru G (h x) (h x')";

val _ = t "the result of a rewriting in the relation of a rewriting" "cong \"ru G\""
  @{thms bad_relation}
  "ERROR: Bad congruence rule: the simplifier needs the relation of the rewriting \
  \\"ru (gz y') x x'\" before any rewriting, but y' is the result of a rewriting:\n\
  \\<lbrakk>ru G y y'; ru (gz y') x x'\<rbrakk> \<Longrightarrow> ru G (h2 x y) (h2 x' y')";

val _ = t "the result of a rewriting elsewhere" "cong \"ru G\"" @{thms bad_elsewhere}
  "ERROR: Bad congruence rule: x', the result of the rewriting \"ru G x x'\", can occur only in \
  \that rewriting, at its place on the right-hand side and in hypotheses of later rewritings:\n\
  \ru G x x' \<Longrightarrow> ru G (h2 x x') (h2 x' x')";

val _ = t "an argument of the right-hand side neither old nor a result" "cong \"ru G\""
  @{thms bad_right}
  "ERROR: Bad congruence rule: the argument z of the right-hand side must be the argument y of \
  \the left-hand side, or the result of a rewriting of y:\n\
  \ru G x x' \<Longrightarrow> ru G (h2 x y) (h2 x' z)";

val _ = t "the relation of a rewriting mentions its bound variable" "cong \"ru G\""
  @{thms bad_bound}
  "ERROR: Bad congruence rule: the relation of the rewriting \"\<And>z. ru (gz z) (u z) (u' z)\" \
  \mentions z, which is bound in this rewriting:\n\
  \(\<And>z. ru (gz z) (u z) (u' z)) \<Longrightarrow> ru G (hf u) (hf u')";

val _ = t "a hypothesis mentions the result of a later rewriting" "cong \"ru G\""
  @{thms bad_later}
  "ERROR: Bad congruence rule: a hypothesis of the rewriting \"hp y' \<Longrightarrow> ru G x x'\" mentions \
  \y', which is determined only by a later rewriting:\n\
  \\<lbrakk>hp y' \<Longrightarrow> ru G x x'; ru G y y'\<rbrakk> \<Longrightarrow> ru G (h2 x y) (h2 x' y')";

val _ = t "a hypothesis mentions the result of its own rewriting" "cong \"ru G\""
  @{thms bad_itself}
  "ERROR: Bad congruence rule: a hypothesis of the rewriting \"hp x' \<Longrightarrow> ru G x x'\" mentions \
  \x', which is determined only by this rewriting itself:\n\
  \(hp x' \<Longrightarrow> ru G x x') \<Longrightarrow> ru G (h x) (h x')";

val _ = t "a hypothesis mentions a variable nothing determines" "cong \"ru G\""
  @{thms bad_nothing}
  "ERROR: Bad congruence rule: a hypothesis of the rewriting \"hp w \<Longrightarrow> ru G x x'\" mentions \
  \w, which occurs neither on the left-hand side nor as the result of a rewriting, so the \
  \simplifier cannot instantiate it:\n\
  \(hp w \<Longrightarrow> ru G x x') \<Longrightarrow> ru G (h x) (h x')";

val _ = t "(warning) two arguments not rewritten" "cong \"ru G\"" @{thms two_frozen}
  "(no error)\nWARNING: This congruence rule does not rewrite the arguments y, w, so the \
  \simplifier leaves them unchanged wherever it uses this rule:\n\
  \ru G x x' \<Longrightarrow> ru G (h3 x y w) (h3 x' y w)";

end
\<close>

end
