(* The kind of a reasoning rule (Simplifier.rule_kind), for the declaration that fits it, read
   by the shape whether its relations are registered or not, with what the declaration lacks:
   a transitivity rule for a reflexivity theorem, the registration of an extended rule's
   relations or of an entailment's conclusion; the relation, printed, read back as [cong "R"]
   reads it (Simplifier.read_cong_relation).  Any failing check fails the build. *)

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

text \<open>Rules read by their shape, registered or not: \<open>tw\<close> has a transitivity rule and is not
  registered; rules of \<open>tu\<close>, not registered, and of \<open>ru1\<close>, registered; a monotonicity
  lemma; \<open>tr3\<close> relates three arguments of one type; in \<open>tm x y n\<close>, not registered, any two
  of the three may be the related terms.\<close>

definition tw :: "mstr \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where "tw G x y \<longleftrightarrow> x mod 4 = y mod 4"
definition tr3 :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where "tr3 x y z \<longleftrightarrow> True"
definition fz :: "mstr \<Rightarrow> int \<Rightarrow> int" where "fz G x = 0"
definition tm :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where "tm x y n \<longleftrightarrow> x mod 4 = y mod 4"

lemma tw_refl: "tw G x x" and tw_trans [trans]: "tw G x y \<Longrightarrow> tw G y z \<Longrightarrow> tw G x z"
  by (simp_all add: tw_def)

lemma fo_tu: "tu G x x' \<Longrightarrow> tu G (fo x) (fo x')"
  and fo_tu_ru1: "tu G x x' \<Longrightarrow> ru1 G (fo x) (fo x')"
  and fz_tu_eq: "tu G x x' \<Longrightarrow> fz G x = fz G x'"
  and fo_mono: "x \<le> y \<Longrightarrow> fo x \<le> fo y"
  and fo_tr3: "tr3 x x' x'' \<Longrightarrow> tr3 (fo x) (fo x') (fo x'')"
  and tu_ru1: "tu G x y \<Longrightarrow> ru1 G x y"
  and ru1_tu: "ru1 G x y \<Longrightarrow> tu G x y"
  and tm_twice: "tm x y (n + n) \<Longrightarrow> tm x y n"
  by (simp_all add: tu_def ru1_def fo_def tr3_def fz_def tm_def)

ML \<open>
local
  open Extended_Cong_Test;
  val ctxt = \<^context>;
  fun relation s =
    Term.map_aterms (fn Free (x, T) => Var ((x, 0), T) | t => t) (Syntax.read_term ctxt s);
  (*a relation as printed, its schematic variables renamed in order*)
  fun rel R = term_text ctxt (norm_vars R);
  fun text (Simplifier.Transitivity_Rule R) = "transitivity rule of " ^ rel R
    | text (Simplifier.Symmetry_Rule R) = "symmetry rule of " ^ rel R
    | text (Simplifier.Reflexivity_Rule (R, {transitivity})) =
        "reflexivity theorem of " ^ rel R ^
          (if transitivity then "" else ", without a transitivity rule")
    | text (Simplifier.Extended_Rule (R, {unregistered})) =
        "extended rule of " ^ rel R ^
          (if null unregistered then "" else ", not registered: " ^ commas (map rel unregistered))
    | text (Simplifier.Entailment_Rule (R, {registered})) =
        "entailment rule into " ^ rel R ^ (if registered then "" else ", not registered")
    | text Simplifier.Ordinary_Rule = "ordinary congruence rule"
    | text Simplifier.Other_Theorem = "other theorem";
  fun kind_is name th expected =
    check_text name (text expected) (text (capture name (fn () => Simplifier.rule_kind ctxt th)));
  fun refl s transitivity = Simplifier.Reflexivity_Rule (relation s, {transitivity = transitivity});
  fun ext s ss = Simplifier.Extended_Rule (relation s, {unregistered = map relation ss});
in

val _ = kind_is "a transitivity rule of a relation not registered" @{thm tu_trans}
  (Simplifier.Transitivity_Rule (relation "tu G"));
val _ = kind_is "the condition last" @{thm tu_trans_last}
  (Simplifier.Transitivity_Rule (relation "tu G"));
val _ = kind_is "the condition first" @{thm tu_trans_first}
  (Simplifier.Transitivity_Rule (relation "tu G"));
val _ = kind_is "a transitivity rule of a registered relation" @{thm sa_trans}
  (Simplifier.Transitivity_Rule (relation "sa G"));
val _ = kind_is "HOL's transitivity of =" @{thm trans}
  (Simplifier.Transitivity_Rule (relation "(=)"));

val _ = kind_is "a symmetry rule of a relation not registered" @{thm tu_sym}
  (Simplifier.Symmetry_Rule (relation "tu G"));
val _ = kind_is "with a condition first" @{thm tu_sym_cond}
  (Simplifier.Symmetry_Rule (relation "tu G"));
val _ = kind_is "a symmetry rule of a registered relation, which also reads as an entailment"
  @{thm sa_sym} (Simplifier.Symmetry_Rule (relation "sa G"));
val _ = kind_is "a general symmetry rule, the relation a variable" @{thm gen_sym}
  (Simplifier.Symmetry_Rule (relation "r"));
val _ = kind_is "HOL's symmetry of =" @{thm sym} (Simplifier.Symmetry_Rule (relation "(=)"));

val _ = kind_is "a reflexivity theorem of a relation not registered, without [trans]"
  @{thm tu_refl} (refl "tu G" false);
val _ = kind_is "with a condition" @{thm tu_refl_cond} (refl "tu G" false);
val _ = kind_is "the related terms not the last arguments" @{thm tv_refl}
  (refl "\<lambda>x y. tv x G y" false);
val _ = kind_is "a relation not registered, with its transitivity rule" @{thm tw_refl}
  (refl "tw G" true);
val _ = kind_is "a reflexivity theorem of a registered relation" @{thm sa_refl}
  (refl "sa G" true);
val _ = kind_is "the variable also inside an argument" @{thm tu_inside}
  Simplifier.Other_Theorem;
val _ = kind_is "HOL's reflexivity of =" @{thm refl} Simplifier.Other_Theorem;

val _ = kind_is "an extended rule concluding an equality: the relation of its first rewriting"
  @{thm ru1_cong} (ext "ru1 G" []);
val _ = kind_is "an extended rule concluding a relation" @{thm fo_ru1} (ext "ru1 G" []);
val _ = kind_is "by the shape: a relation not registered" @{thm fo_tu} (ext "tu G" ["tu G"]);
val _ = kind_is "by the shape: the conclusion's relation registered, a rewriting's not"
  @{thm fo_tu_ru1} (ext "ru1 G" ["tu G"]);
val _ = kind_is "by the shape: an equality, its rewriting's relation not registered"
  @{thm fz_tu_eq} (ext "tu G" ["tu G"]);
val _ = kind_is "by the shape: a monotonicity lemma, a rule of \<le>" @{thm fo_mono}
  (ext "(\<le>)" ["(\<le>)"]);
val _ = kind_is "three related arguments of one type: no reading" @{thm fo_tr3}
  Simplifier.Other_Theorem;

val _ = kind_is "an entailment between registered relations" @{thm ru1_ru}
  (Simplifier.Entailment_Rule (relation "ru G", {registered = true}));
val _ = kind_is "an entailment from a relation not registered" @{thm tu_ru1}
  (Simplifier.Entailment_Rule (relation "ru1 G", {registered = true}));
val _ = kind_is "by the shape: an entailment into a relation not registered" @{thm ru1_tu}
  (Simplifier.Entailment_Rule (relation "tu G", {registered = false}));
val _ = kind_is "by the shape: the related terms those that are arguments in the premise too"
  @{thm tm_twice} (Simplifier.Entailment_Rule (relation "\<lambda>x y. tm x y n", {registered = false}));

val _ = kind_is "an ordinary congruence rule" @{thm fo_cong} Simplifier.Ordinary_Rule;
val _ = kind_is "HOL's if_cong" @{thm if_cong} Simplifier.Ordinary_Rule;
val _ = kind_is "an equation between two heads" @{thm fo_fb} Simplifier.Other_Theorem;
val _ = kind_is "HOL's if_weak_cong, an argument not rewritten" @{thm if_weak_cong}
  Simplifier.Ordinary_Rule;
val _ = kind_is "HOL's map_cong, a rewriting with a bound variable and a hypothesis"
  @{thm map_cong} Simplifier.Ordinary_Rule;
val _ = kind_is "HOL's conj_cong, a hypothesis about the result of an earlier rewriting"
  @{thm conj_cong} Simplifier.Ordinary_Rule;
val _ = kind_is "HOL's ball_cong_simp: its hypothesis written with =simp=>, read as a condition"
  @{thm ball_cong_simp} Simplifier.Other_Theorem;
val _ = kind_is "HOL's ball_cong: the same rule with \<Longrightarrow>" @{thm ball_cong}
  Simplifier.Ordinary_Rule;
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

text \<open>The relation of a reading, printed with its schematic variables and read back as the
  attribute reads \<open>[cong "R"]\<close>: with it, the attribute's reading of the theorem accepts the
  theorem; with another relation it refuses it; a text that does not read is an error.\<close>

ML \<open>
local
  open Extended_Cong_Test;
  val ctxt = \<^context>;
  fun reading Simplifier.Ordinary = "ordinary congruence rule"
    | reading (Simplifier.Reflexivity _) = "reflexivity theorem"
    | reading (Simplifier.Extended _) = "extended rule"
    | reading (Simplifier.Refused _) = "refused";
  (*the relation to write in [cong "R"], as printed*)
  fun printed th =
    (case Simplifier.rule_kind ctxt th of
      Simplifier.Reflexivity_Rule (R, _) => term_text ctxt R
    | Simplifier.Extended_Rule (R, _) => term_text ctxt R
    | _ => error "no relation to write in [cong \"R\"]");
  fun read_back name text th expected =
    check_text name expected
      (capture name (fn () =>
        reading (Simplifier.read_cong ctxt (SOME (Simplifier.read_cong_relation ctxt text)) th)));
  fun round_trip name th expected = read_back name (capture name (fn () => printed th)) th expected;
  fun error_kind text =
    (case Exn.capture_body (fn () => Simplifier.read_cong_relation ctxt text) of
      Exn.Exn (ERROR _) => "ERROR"
    | Exn.Exn exn => "EXCEPTION " ^ Runtime.exn_message exn
    | Exn.Res _ => "(no error)");
in

val _ = round_trip "read back: an extended rule concluding an equality" @{thm ru1_cong}
  "extended rule";
val _ = round_trip "read back: an extended rule concluding a relation" @{thm fo_ru1}
  "extended rule";
val _ = round_trip "read back: a reflexivity theorem of a registered relation" @{thm sa_refl}
  "reflexivity theorem";
val _ = round_trip "read back: a relation written as an abstraction" @{thm tv_refl}
  "reflexivity theorem";
val _ = read_back "another registered relation" "ru2 G" @{thm ru1_cong} "refused";
val _ = read_back "the equality, on an ordinary congruence rule" "(=)" @{thm fo_cong}
  "ordinary congruence rule";
val _ =
  check "a schematic variable reads as a free one"
    (Simplifier.read_cong_relation ctxt "ru1 ?G" aconv Simplifier.read_cong_relation ctxt "ru1 G")
    (fn () => "different relations");
val _ = check_text "a text that does not parse" "ERROR" (error_kind "ru1 (");
val _ = check_text "a term that is no relation" "ERROR" (error_kind "ru1 G 1");

end
\<close>

end
