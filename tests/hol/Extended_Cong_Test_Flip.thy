(* simp flip: on rules of relations: the two rules turned round and the two directions of
   rewriting; a symmetry rule with conditions, also on the related terms; a turned rule that is no
   rewrite rule; a permutative rule; theorems split by mksimps; the text for a relation without a
   symmetry rule, for a part of a theorem, through the modifier, in a context that is not visible;
   the exception of ML; equations as without the feature; flipped twice.  A relation of functions:
   the turned rules are beta-normal; a statement equal to the symmetry rule's premise only up to
   beta.  Rules that one of their own conditions gives already.  Any failing check fails the
   build. *)

theory Extended_Cong_Test_Flip
  imports Extended_Cong_Test_Symmetry_Base Extended_Cong_Test_Flip_Equations
begin

lemma "sa kK (cb n) z = sa kK (ca (Su n)) z"
  by (simp flip: ca_sa)

ML \<open>
local
  open Extended_Cong_Test;
  val ctxt0 = \<^context>;
  val cs =
    [\<^const_name>\<open>ca\<close>, \<^const_name>\<open>cb\<close>, \<^const_name>\<open>c1\<close>, \<^const_name>\<open>c2\<close>,
     \<^const_name>\<open>cq\<close>, \<^const_name>\<open>pls\<close>];
  val v = schematic ctxt0;
  val both = Extended_Cong_Test_HOL.both;
  val eq_True = Extended_Cong_Test_HOL.eq_True;
  fun rewrites name ctxt input expected =
    check_rewrite name Simplifier.rewrite 2000 ctxt input expected;
  fun unchanged name ctxt input = rewrites name ctxt input (SOME input);
  (*th added, then flipped*)
  fun flipped th = flip th (add_simps [th] ctxt0);
  fun rewrite_text ctxt input =
    #1 (run_conv Simplifier.rewrite 2000 ctxt (Syntax.read_prop ctxt0 input));
in

val c = flipped @{thm ca_sa};
val _ = check_rules "the rules after simp flip: ca_sa" c cs (both (v "sa kK (cb n) (ca (Su n))"));
val _ = rewrites "the new direction rewrites" c "sa kK (cb n) z" (SOME "sa kK (ca (Su n)) z");
val _ = unchanged "the old direction does not" c "sa kK (ca (Su n)) z";
val _ = check_rules "flipped without having been added: the same rules"
  (flip @{thm ca_sa} ctxt0) cs (both (v "sa kK (cb n) (ca (Su n))"));

val c = flipped @{thm ca_sb};
val _ = check_rules "a condition of the symmetry rule is a condition of both rules" c cs
  (both (v "mmon kK \<Longrightarrow> sb kK (cb n) (ca (Su n))"));
val _ = rewrites "and the rule rewrites, mmon kK being provable" c
  "sb kK (cb n) z" (SOME "sb kK (ca (Su n)) z");

val c = flipped @{thm ca_sd};
val _ = check_rules "conditions on the related terms are conditions of both rules" c cs
  (both (v "okp (ca (Su n)) \<Longrightarrow> okp (cb n) \<Longrightarrow> sd kK (cb n) (ca (Su n))"));
val _ = unchanged "not provable: no rewriting" c "sd kK (cb n) z";
val _ = rewrites "provable (okp_all a simp rule): the rule rewrites"
  (add_simps [@{thm okp_all}] c) "sd kK (cb n) z" (SOME "sd kK (ca (Su n)) z");

val c = flipped @{thm ex_sa};
val _ = check_rules "the new right side has an extra variable: only the rule \<equiv> True" c cs
  [("simps", eq_True (v "sa kK (ca n) (cq i (Su n))"))];
val _ = unchanged "so nothing rewrites" c "sa kK (ca n) z";

val c = add_simps [@{thm okp_all}] (flipped @{thm ex_sd});
val _ = check_rules "the same under conditions on the related terms: a relation rule" c cs
  (both (v "okp (cq i (Su n)) \<Longrightarrow> okp (ca n) \<Longrightarrow> sd kK (ca n) (cq i (Su n))"));
val _ =
  let val res = rewrite_text c "sd kK (ca n) z" in
    check "and its result has a schematic variable"
      (case res of SOME t => Term.exists_subterm is_Var t | NONE => false)
      (fn () => "got: " ^ result_text ctxt0 res)
  end;

val c = flipped @{thm pls_sa};
val _ = check_rules "a permutative statement flipped" c cs (both (v "sa kK (pls y x) (pls x y)"));
val _ =
  let
    val r1 = rewrite_text c "sa kK (pls (ca Zu) (cb Zu)) z";
    val r2 = rewrite_text c "sa kK (pls (cb Zu) (ca Zu)) z";
  in
    check "ordered rewriting: both orders have one normal form, no loop"
      (case (r1, r2) of (SOME t, SOME u) => t aconv u | _ => false)
      (fn () => "got: " ^ result_text ctxt0 r1 ^ " and " ^ result_text ctxt0 r2)
  end;

val c = flipped @{thm cj_sa};
val _ = check_rules "a conjunction of two statements: four rules, nothing else" c cs
  (both (v "sa kK (cb n) (ca (Su n))") @ both (v "sa kK (c2 n) (c1 (Su n))"));
val _ = rewrites "the second part rewrites in the new direction" c
  "sa kK (c2 n) z" (SOME "sa kK (c1 (Su n)) z");

val c = flipped @{thm mixed_sa};
val _ = check_rules "a statement beside an equation" c cs
  (("simps", v "c2 n \<equiv> c1 (Su n)") :: both (v "sa kK (cb n) (ca (Su n))"));

val _ = check_rules "a universally quantified statement" (flipped @{thm al_sa}) cs
  (both (v "sa kK (cb n) (ca (Su n))"));
val _ = check_rules "an object implication" (flipped @{thm im_sa}) cs
  (both (v "pP x \<Longrightarrow> sa kK (cb n) (ca (Su n))"));
val _ = check_rules "a meta implication" (flipped @{thm mi_sa}) cs
  (both (v "pP x \<Longrightarrow> sa kK (cb n) (ca (Su n))"));

val _ = check_text "the text for a relation without a symmetry rule"
  (no_symmetry_text ^ "sh kK (ca (Su n)) (cb n)") (error_text (fn () => flipped @{thm ca_sh}));
val _ = check_text "for a part of a conjunction: that part is attached"
  (no_symmetry_text ^ "sh kK (c1 (Su n)) (c2 n)") (error_text (fn () => flipped @{thm cj_sa_sh}));
val _ = check_text "through the modifier flip:"
  (no_symmetry_text ^ "sh kK (ca (Su n)) (cb n)")
  (error_text (fn () => attribute_on (modifier ctxt0 "flip:") @{thm ca_sh} ctxt0));
val _ = check_rules "the modifier flip: on a relation with a symmetry rule"
  (attribute_on (modifier ctxt0 "flip:") @{thm ca_sa} (add_simps [@{thm ca_sa}] ctxt0)) cs
  (both (v "sa kK (cb n) (ca (Su n))"));

val _ =
  let
    val outcome =
      (Raw_Simplifier.flip_simp @{thm ca_sh} ctxt0; NONE)
        handle Raw_Simplifier.NO_SYMMETRY (R, th) => SOME (R, th);
  in
    check "Raw_Simplifier.flip_simp from ML raises NO_SYMMETRY"
      (case outcome of
        SOME (R, th) =>
          same_prop (Thm.full_prop_of th, v "sh kK (ca (Su n)) (cb n)") andalso
          Envir.beta_norm (R $ Free ("a", \<^typ>\<open>int\<close>) $ Free ("b", \<^typ>\<open>int\<close>)) aconv
            Syntax.read_prop ctxt0 "sh kK a b"
      | NONE => false)
      (fn () =>
        (case outcome of
          SOME (R, th) =>
            "NO_SYMMETRY: " ^ term_text ctxt0 R ^ "; " ^ term_text ctxt0 (Thm.full_prop_of th)
        | NONE => "no exception"))
  end;
val _ = check_text "the attribute in a context that is not visible: the same error"
  (no_symmetry_text ^ "sh kK (ca (Su n)) (cb n)")
  (error_text (fn () => flip @{thm ca_sh} (Context_Position.set_visible false ctxt0)));

val _ = check_rules "an equation, in a theory with relations" (flipped @{thm ca_eq}) cs
  [("simps", v "cb n \<equiv> ca (Su n)")];
val _ = Flip_Equations.check "simp flip: on equations, with relations: as without the feature"
  ctxt0;

val _ = check_rules "flipped twice: as flipped once"
  (flip @{thm ca_sa} (flipped @{thm ca_sa})) cs (both (v "sa kK (cb n) (ca (Su n))"));

val _ = check_rules "a statement U t t: no rule of the relation"
  (flip @{thm sa_refl [of kK "ca Zu"]} ctxt0) cs [("simps", eq_True (v "sa kK (ca Zu) (ca Zu)"))];

end
\<close>


section \<open>A relation of functions; a statement equal to the premise only up to beta\<close>

definition pw :: "mstr \<Rightarrow> (int \<Rightarrow> int) \<Rightarrow> (int \<Rightarrow> int) \<Rightarrow> bool"
  where "pw G f g \<longleftrightarrow> (\<forall>x. f x mod 4 = g x mod 4)"

definition fc :: "int \<Rightarrow> int" where "fc x = x + 4"

lemma pw_refl: "pw G f f"
  by (simp add: pw_def)

lemma pw_trans [trans]: "pw G f g \<Longrightarrow> pw G g h \<Longrightarrow> pw G f h"
  by (simp add: pw_def)

text \<open>The condition applies the second related term.\<close>

lemma pw_sym [sym]: "pw G f g \<Longrightarrow> okp (g 0) \<Longrightarrow> pw G g f"
  by (simp add: pw_def)

lemma pw_cong: "G = G' \<Longrightarrow> pw G f f' \<Longrightarrow> pw G g g' \<Longrightarrow> pw G f g = pw G' f' g'"
  by (simp add: pw_def)

lemma fc_pw: "pw kK fc (\<lambda>x. x + 4)"
  by (simp add: pw_def fc_def)

declare pw_refl [cong "pw G"] pw_cong [cong "pw G"]

ML \<open>
local
  open Extended_Cong_Test;
  val ctxt0 = \<^context>;
  val v = schematic ctxt0;
  val both = Extended_Cong_Test_HOL.both;
  fun flipped th = flip th (add_simps [th] ctxt0);
  (*the context is made inside the check, so that an exception fails only this check*)
  fun rules_after name make cs expected =
    let val c = capture name make in check_rules name c cs expected end;
  fun beta_normal name make cs =
    let val c = capture name make; val rs = rules_of cs c in
      check name (not (null rs) andalso forall (fn (_, t) => Envir.beta_norm t aconv t) rs)
        (fn () => "rules: " ^ rules_text c rs)
    end;
  fun beta_redex name t =
    check name (not (Envir.beta_norm t aconv t)) (fn () => "no redex in " ^ term_text ctxt0 t);
in

val cs_f = [\<^const_name>\<open>fc\<close>];
val _ = rules_after "simp flip: the condition of the symmetry rule applies a related term"
  (fn () => flipped @{thm fc_pw}) cs_f (both (v "okp (0 + 4) \<Longrightarrow> pw kK (\<lambda>x. x + 4) fc"));
val _ = beta_normal "and the rules are beta-normal" (fn () => flipped @{thm fc_pw}) cs_f;
val _ = check_rewrite "an assumption so turned gives its rule" Simplifier.asm_rewrite 2000
  (add_simps [@{thm okp_all}] ctxt0) "pw kK fc (\<lambda>x. x + 4) \<Longrightarrow> pw kK (\<lambda>x. x + 4) z"
  (SOME "pw kK fc (\<lambda>x. x + 4) \<Longrightarrow> pw kK fc z");

(*sa ((\<lambda>G. G) kK) (ca (Su ?n)) (cb ?n), from ca_sa: the parameter as a beta-redex*)
val ca_sa_redex =
  Conv.fconv_rule
    (HOLogic.Trueprop_conv (Conv.fun_conv (Conv.fun_conv (Conv.arg_conv (fn ct =>
      Thm.symmetric (Thm.beta_conversion false (Thm.apply \<^cterm>\<open>\<lambda>G::mstr. G\<close> ct)))))))
    @{thm ca_sa};
val _ = beta_redex "the statement has the redex" (Thm.prop_of ca_sa_redex);
val cs_c = [\<^const_name>\<open>ca\<close>, \<^const_name>\<open>cb\<close>];
val _ = rules_after "simp flip: a statement equal to the premise up to beta"
  (fn () => flip ca_sa_redex ctxt0) cs_c (both (v "sa kK (cb n) (ca (Su n))"));
val _ = beta_normal "and the rules are beta-normal" (fn () => flip ca_sa_redex ctxt0) cs_c;

end
\<close>

text \<open>A simpset takes no rule that one of its own conditions gives already (generic_mksimps), here
  statements of a relation; of a flipped theorem the turned rules are tested.\<close>

ML \<open>
local
  open Extended_Cong_Test;
  val ctxt0 = \<^context>;
  val cs = [\<^const_name>\<open>ca\<close>, \<^const_name>\<open>cb\<close>];
  val both = Extended_Cong_Test_HOL.both;
  val v = schematic ctxt0;
  val made = Skip_Proof.make_thm \<^theory> o v;
  fun added s = add_simps [made s] ctxt0;
  fun flipped s = flip (made s) ctxt0;
  val st = "sa kK (ca n) (cb n)";
  val turned = "sa kK (cb n) (ca n)";
in
val _ = check_rules "the condition is the statement: no rule" (added (st ^ " \<Longrightarrow> " ^ st)) cs [];
val _ = check_rules "the same as an implication of HOL" (added (st ^ " \<longrightarrow> " ^ st)) cs [];
val _ = check_rules "another condition: both rules" (added ("okp (ca n) \<Longrightarrow> " ^ st)) cs
  (both (v ("okp (ca n) \<Longrightarrow> " ^ st)));
val _ = check_rules "the condition is the statement turned round: both rules"
  (added (st ^ " \<Longrightarrow> " ^ turned)) cs (both (v (st ^ " \<Longrightarrow> " ^ turned)));
val _ = check_rules "and flipped: no rule" (flipped (st ^ " \<Longrightarrow> " ^ turned)) cs [];
val _ = check_rules "the condition is the statement, flipped: both rules"
  (flipped (st ^ " \<Longrightarrow> " ^ st)) cs (both (v (st ^ " \<Longrightarrow> " ^ turned)));
end
\<close>

end
