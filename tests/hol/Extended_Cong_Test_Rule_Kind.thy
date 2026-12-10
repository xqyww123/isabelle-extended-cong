(* The kind of a reasoning rule (Simplifier.rule_kind), for the declaration that fits it. *)

theory Extended_Cong_Test_Rule_Kind
  imports Extended_Cong_Test_Symmetry_Base
begin

text \<open>\<open>tu\<close> and \<open>tv\<close> are not registered; \<open>sa\<close> and \<open>ru1\<close> are, \<open>ru1\<close> with an entailment
  into \<open>ru\<close>.\<close>

definition tu :: "mstr \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where "tu G x y \<longleftrightarrow> x mod 4 = y mod 4"
definition tv :: "int \<Rightarrow> mstr \<Rightarrow> int \<Rightarrow> bool" where "tv x G y \<longleftrightarrow> x mod 4 = y mod 4"
definition fo :: "int \<Rightarrow> int" where "fo x = x"
definition fb :: "int \<Rightarrow> int" where "fb x = x"

lemma tu_trans: "tu G x y \<Longrightarrow> tu G y z \<Longrightarrow> tu G x z"
  and tu_trans_last: "tu G x y \<Longrightarrow> tu G y z \<Longrightarrow> mmon G \<Longrightarrow> tu G x z"
  and tu_trans_first: "mmon G \<Longrightarrow> tu G x y \<Longrightarrow> tu G y z \<Longrightarrow> tu G x z"
  and tu_sym: "tu G x y \<Longrightarrow> tu G y x"
  and tu_sym_cond: "mmon G \<Longrightarrow> tu G x y \<Longrightarrow> tu G y x"
  and tu_refl: "tu G x x"
  and tu_refl_cond: "mmon G \<Longrightarrow> tu G x x"
  and tu_inside: "tu G (fo x) x"
  by (simp_all add: tu_def fo_def)

lemma tv_refl: "tv x G x"
  by (simp add: tv_def)

lemma gen_sym: "symp r \<Longrightarrow> r x y \<Longrightarrow> r y x"
  by (rule sympD)

lemma fo_cong: "x = x' \<Longrightarrow> fo x = fo x'"
  by simp

lemma fo_fb: "fo x = fb x"
  by (simp add: fo_def fb_def)

lemma fo_ru1: "ru1 G x x' \<Longrightarrow> ru1 G (fo x) (fo x')"
  by (simp add: fo_def)

text \<open>Equations whose two sides have one head: \<open>fp_swap\<close> and \<open>fp_inner\<close> change an argument
  without a premise; \<open>fp_late\<close> is a congruence rule whose hypothesis names the result of a
  later premise.\<close>

definition fp :: "int \<Rightarrow> int \<Rightarrow> int" where "fp x y = 0"

lemma fp_swap: "fp x y = fp y x"
  and fp_inner: "x = x' \<Longrightarrow> fp x y = fp x' (fo y)"
  and fp_late: "(hq y' \<Longrightarrow> x = x') \<Longrightarrow> y = y' \<Longrightarrow> fp x y = fp x' y'"
  by (simp_all add: fp_def)

ML \<open>
local
  open Extended_Cong_Test;
  val ctxt = \<^context>;
  fun relation s =
    Term.map_aterms (fn Free (x, T) => Var ((x, 0), T) | t => t) (Syntax.read_term ctxt s);
  fun text (Simplifier.Reflexivity_Rule R) = "reflexivity theorem of " ^ term_text ctxt R
    | text (Simplifier.Extended_Rule R) = "extended rule of " ^ term_text ctxt R
    | text Simplifier.Transitivity_Rule = "transitivity rule"
    | text Simplifier.Symmetry_Rule = "symmetry rule"
    | text Simplifier.Entailment_Rule = "entailment rule"
    | text Simplifier.Ordinary_Rule = "ordinary congruence rule"
    | text Simplifier.Other_Theorem = "other theorem";
  fun same (Simplifier.Reflexivity_Rule R, Simplifier.Reflexivity_Rule S) =
        norm_vars R aconv norm_vars S
    | same (Simplifier.Extended_Rule R, Simplifier.Extended_Rule S) =
        norm_vars R aconv norm_vars S
    | same (k, l) = text k = text l;
  fun kind_is name th expected =
    let val got = capture name (fn () => Simplifier.rule_kind ctxt th) in
      check name (same (got, expected))
        (fn () => "expected: " ^ text expected ^ "\n  got:      " ^ text got)
    end;
in

val _ = kind_is "a transitivity rule of a relation not registered" @{thm tu_trans}
  Simplifier.Transitivity_Rule;
val _ = kind_is "the condition last" @{thm tu_trans_last} Simplifier.Transitivity_Rule;
val _ = kind_is "the condition first" @{thm tu_trans_first} Simplifier.Transitivity_Rule;
val _ = kind_is "a transitivity rule of a registered relation" @{thm sa_trans}
  Simplifier.Transitivity_Rule;
val _ = kind_is "HOL's transitivity of =" @{thm trans} Simplifier.Transitivity_Rule;

val _ = kind_is "a symmetry rule of a relation not registered" @{thm tu_sym}
  Simplifier.Symmetry_Rule;
val _ = kind_is "with a condition first" @{thm tu_sym_cond} Simplifier.Symmetry_Rule;
val _ = kind_is "a symmetry rule of a registered relation, which also reads as an entailment"
  @{thm sa_sym} Simplifier.Symmetry_Rule;
val _ = kind_is "a general symmetry rule, the relation a variable" @{thm gen_sym}
  Simplifier.Symmetry_Rule;
val _ = kind_is "HOL's symmetry of =" @{thm sym} Simplifier.Symmetry_Rule;

val _ = kind_is "a reflexivity theorem of a relation not registered" @{thm tu_refl}
  (Simplifier.Reflexivity_Rule (relation "tu G"));
val _ = kind_is "with a condition" @{thm tu_refl_cond}
  (Simplifier.Reflexivity_Rule (relation "tu G"));
val _ = kind_is "the related terms not the last arguments" @{thm tv_refl}
  (Simplifier.Reflexivity_Rule (relation "\<lambda>x y. tv x G y"));
val _ = kind_is "a reflexivity theorem of a registered relation" @{thm sa_refl}
  (Simplifier.Reflexivity_Rule (relation "sa G"));
val _ = kind_is "the variable also inside an argument" @{thm tu_inside}
  Simplifier.Other_Theorem;
val _ = kind_is "HOL's reflexivity of =" @{thm refl} Simplifier.Other_Theorem;

val _ = kind_is "an extended rule concluding an equality: the relation of its first rewriting"
  @{thm ru1_cong} (Simplifier.Extended_Rule (relation "ru1 G"));
val _ = kind_is "an extended rule concluding a relation" @{thm fo_ru1}
  (Simplifier.Extended_Rule (relation "ru1 G"));

val _ = kind_is "an entailment between registered relations" @{thm ru1_ru}
  Simplifier.Entailment_Rule;

val _ = kind_is "an ordinary congruence rule" @{thm fo_cong} Simplifier.Ordinary_Rule;
val _ = kind_is "HOL's if_cong" @{thm if_cong} Simplifier.Ordinary_Rule;
val _ = kind_is "an equation between two heads" @{thm fo_fb} Simplifier.Other_Theorem;
val _ = kind_is "HOL's if_weak_cong, an argument not rewritten" @{thm if_weak_cong}
  Simplifier.Ordinary_Rule;
val _ = kind_is "HOL's map_cong, a rewriting with a bound variable and a hypothesis"
  @{thm map_cong} Simplifier.Ordinary_Rule;
val _ = kind_is "HOL's conj_cong, a hypothesis about the result of an earlier rewriting"
  @{thm conj_cong} Simplifier.Ordinary_Rule;
val _ = kind_is "HOL's add.commute: one head, the arguments swapped" @{thm add.commute}
  Simplifier.Other_Theorem;
val _ = kind_is "one head, the arguments swapped" @{thm fp_swap} Simplifier.Other_Theorem;
val _ = kind_is "one head, an argument changed without a premise" @{thm fp_inner}
  Simplifier.Other_Theorem;
val _ = kind_is "a hypothesis about the result of a later rewriting" @{thm fp_late}
  Simplifier.Other_Theorem;
val _ = kind_is "a fact" @{thm okp_all} Simplifier.Other_Theorem;

end
\<close>

end
