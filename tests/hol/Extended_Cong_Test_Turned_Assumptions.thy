(* An assumed statement of a relation that the test reorient refuses is turned round by the
   relation's symmetry rule: a constant on the left, the left side in the right side, a variable
   only on the right; both directions refused; no symmetry rule; a condition on the relation's
   variable or on the related terms; a declared rule against the assumption turned round, as
   with an equation; an assumption equal to the premise only up to beta.  Any failing check fails
   the build. *)

theory Extended_Cong_Test_Turned_Assumptions
  imports Extended_Cong_Test_Symmetry_Base
begin

lemma z_ca_sh: "sh kK 0 (ca Zu)"
  by (simp add: sh_def ca_def)

ML \<open>
local
  open Extended_Cong_Test;
  val ctxt0 = \<^context>;
  val asm = Simplifier.asm_full_rewrite;
  fun rewrites name conv ctxt input expected = check_rewrite name conv 2000 ctxt input expected;
  fun unchanged name conv ctxt input = rewrites name conv ctxt input (SOME input);
in

val _ = rewrites "a constant on the left: turned" asm ctxt0
  "sa kK 0 (ca n) \<Longrightarrow> sa kK (ca n) z" (SOME "sa kK 0 (ca n) \<Longrightarrow> sa kK 0 z");
val _ = rewrites "the left side occurs in the right side: turned" asm ctxt0
  "sa kK (ca n) (six (ca n)) \<Longrightarrow> sa kK (six (ca n)) z"
  (SOME "sa kK (ca n) (six (ca n)) \<Longrightarrow> sa kK (ca n) z");
val _ = rewrites "a variable only on the right: turned, with the variable" asm ctxt0
  "\<forall>m. sa kK 0 (cq m n) \<Longrightarrow> sa kK (cq 3 n) z"
  (SOME "\<forall>m. sa kK 0 (cq m n) \<Longrightarrow> sa kK 0 z");
val _ = rewrites "an assumption that points the right way: as before" asm ctxt0
  "sa kK (ca n) (cb n) \<Longrightarrow> sa kK (ca n) z" (SOME "sa kK (ca n) (cb n) \<Longrightarrow> sa kK (cb n) z");
val both_refused = "\<forall>a b. sa kK (pls a (ca n)) (pls (ca n) b)";
val _ = unchanged "both directions refused: no rule (the left side)" asm ctxt0
  (both_refused ^ " \<Longrightarrow> sa kK (pls 1 (ca n)) z");
val _ = unchanged "both directions refused: no rule (the right side)" asm ctxt0
  (both_refused ^ " \<Longrightarrow> sa kK (pls (ca n) 2) z");
val _ = unchanged "a relation without a symmetry rule: not turned" asm ctxt0
  "sh kK 0 (ca n) \<Longrightarrow> sh kK (ca n) z";
val _ = rewrites "a condition on the relation's variable: turned, the condition proved"
  asm ctxt0 "sb kK 0 (ca n) \<Longrightarrow> sb kK (ca n) z" (SOME "sb kK 0 (ca n) \<Longrightarrow> sb kK 0 z");
val _ = unchanged "conditions on the related terms: not turned" asm
  (add_simps [@{thm okp_all}] ctxt0) "sd kK 0 (ca n) \<Longrightarrow> sd kK (ca n) z";
val _ = rewrites "while the same rule flipped by the user rewrites" Simplifier.rewrite
  (add_simps [@{thm okp_all}] (flip @{thm ca_sd} ctxt0)) "sd kK (cb n) z"
  (SOME "sd kK (ca (Su n)) z");

(*a declared rule against the assumption turned round.  Used as they are, the premises make a
  cycle: without the loop detection, as by default, the step limit is reached; with "skip" the
  detection leaves the least term of the cycle*)
val loop_sa = add_simps [@{thm z_ca_sa}] ctxt0;
val loop_eq = add_simps [@{thm z_ca}] ctxt0;
val detection = Config.put Raw_Simplifier.simp_loop_detection "skip";
val _ = rewrites "the relation, premises used as they are: the step limit"
  Simplifier.asm_rewrite loop_sa "sa kK 0 (ca Zu) \<Longrightarrow> sa kK (ca Zu) z" NONE;
val _ = rewrites "an equation of the same shape, without the feature: the step limit"
  Simplifier.asm_rewrite loop_eq "0 = ca Zu \<Longrightarrow> pP (ca Zu)" NONE;
val _ = collect (fn () =>
  rewrites "the relation, premises used as they are: the least term of the cycle"
    Simplifier.asm_rewrite (detection loop_sa) "sa kK 0 (ca Zu) \<Longrightarrow> sa kK (ca Zu) z"
    (SOME "sa kK 0 (ca Zu) \<Longrightarrow> sa kK 0 z"));
val _ = collect (fn () =>
  rewrites "an equation of the same shape: the least term of the cycle"
    Simplifier.asm_rewrite (detection loop_eq) "0 = ca Zu \<Longrightarrow> pP (ca Zu)"
    (SOME "0 = ca Zu \<Longrightarrow> pP 0"));
val _ = rewrites "the relation, premises simplified first: it ends" asm loop_sa
  "sa kK 0 (ca Zu) \<Longrightarrow> sa kK (ca Zu) z" (SOME "sa kK (ca Zu) z");
val _ = rewrites "the equation, premises simplified first: it ends" asm loop_eq
  "0 = ca Zu \<Longrightarrow> pP (ca Zu)" (SOME "pP (ca Zu)");
val _ = unchanged "without a symmetry rule there is no loop" Simplifier.asm_rewrite
  (add_simps [@{thm z_ca_sh}] ctxt0) "sh kK 0 (ca Zu) \<Longrightarrow> sh kK (ca Zu) z";

(*the assumption sa ((\<lambda>G. G) kK) 0 (ca n), used as it is*)
val redex_kK =
  Term.map_aterms (fn t as Const (\<^const_name>\<open>kK\<close>, T) => Abs ("G", T, Bound 0) $ t | t => t);
val asm_goal =
  Logic.mk_implies
    (redex_kK (Syntax.read_prop ctxt0 "sa kK 0 (ca n)"), Syntax.read_prop ctxt0 "sa kK (ca n) z");
val _ = check "the assumption has the redex" (not (Envir.beta_norm asm_goal aconv asm_goal))
  (fn () => "no redex in " ^ term_text ctxt0 asm_goal);
val _ =
  let
    val (got, _, _) = run_conv Simplifier.asm_rewrite 2000 ctxt0 asm_goal;
    val exp = Syntax.read_prop ctxt0 "sa kK 0 (ca n) \<Longrightarrow> sa kK 0 z";
  in
    check "an assumption equal to the premise up to beta is turned"
      (case got of SOME t => same_prop (t, exp) | NONE => false)
      (fn () => "expected: " ^ term_text ctxt0 exp ^ "\n  got:      " ^ result_text ctxt0 got)
  end;

end
\<close>

end
