(* Raw_Simplifier.rewrite_premises on Pure alone, with extended congruence rules in the simpset.
   Its equation, steps and counters are those of rewrite_cterm on the premises before a fresh
   conclusion, and the equation has no hypothesis; its context assumes exactly the premises left
   that have no schematic variable; a conclusion rewritten there by a new call is the conclusion
   of the one call on the whole implication, with hypotheses among the premises left, and twice
   with the same steps and counters.  A premise taken away by a rule on an implication: the one
   call has also rewritten the conclusion under it, the context has not.  A rule on an
   implication that replaces its conclusion, or no premise: no context.  Any failing check fails
   the build. *)

theory Extended_Cong_Test_Pure_Rewrite_Premises
  imports Extended_Cong_Test_Pure_Rewriting
begin

text \<open>Rules with an implication on their left side: \<open>hp b4\<close> is taken away from any implication,
  and \<open>hp b8\<close> replaces an implication by \<open>hp a8\<close>.  \<open>d1 \<leadsto> d2\<close> at eqr only under \<open>hp b4\<close>.\<close>

consts d1 :: i d2 :: i

axiomatization where
  imp_hp: "(PROP hp b4 \<Longrightarrow> PROP P) \<equiv> PROP P" and
  imp_hp_b8: "(PROP hp b8 \<Longrightarrow> PROP P) \<equiv> PROP hp a8" and
  r_d1: "PROP hp b4 \<Longrightarrow> PROP eqr d1 d2"

bundle b_imp_hp = imp_hp [simp] r_d1 [simp]
bundle b_imp_hp_b8 = imp_hp_b8 [simp]

ML \<open>
local
  open Extended_Cong_Test;
  val ctxt0 = \<^context>;
  fun ctx bs = include_bundles ("atom_rules" :: bs) ctxt0;
  (*rewrite_cterm with the prover of the simplification tactics, throughout*)
  fun simp_rewrite ctxt =
    Raw_Simplifier.rewrite_cterm (true, true, true) (Simplifier.simp_tac_prover ctxt) ctxt;
  fun premises ctxt = Raw_Simplifier.rewrite_premises (Simplifier.simp_tac_prover ctxt) ctxt;
  (*f's result, its steps and its counters (not the times)*)
  fun counted name f ctxt =
    capture name (fn () =>
      let
        val ((res, steps), counts) =
          Simp_Stats.counting (fn ctxt' => Simp_Steps.counting step_bound f ctxt') ctxt;
      in (Exn.release res, steps, filter_out (String.isSuffix "_us" o #1) counts) end);
  fun props ctxt = map (Thm.cterm_of ctxt);
  fun terms_text ctxt ts = commas (map (term_text ctxt) ts);

  (*rewrite_premises on hs is rewrite_cterm on hs ==> PROP ?X; its context assumes the premises
    left without schematic variables; each conclusion c rewritten there is the conclusion of
    rewrite_cterm on hs ==> c, with hypotheses among the premises left, twice the same*)
  fun premises_case name ctxt hs cs =
    let
      val cts = props ctxt hs;
      val ((eq, ctxt_opt), steps1, counts1) = counted name (fn c => premises c cts) ctxt;
      val x = Drule.strip_imp_concl (Thm.lhs_of eq);
      val (eq', steps2, counts2) =
        counted name (fn c => simp_rewrite c (Drule.list_implies (cts, x))) ctxt;
      val _ =
        check (name ^ ": the equation, steps and counters of rewrite_cterm")
          (Thm.prop_of eq aconv Thm.prop_of eq' andalso steps1 = steps2 andalso counts1 = counts2)
          (fn () =>
            "rewrite_premises: " ^ thm_text ctxt eq ^ ", steps " ^ string_of_int steps1 ^
            "\n  rewrite_cterm: " ^ thm_text ctxt eq' ^ ", steps " ^ string_of_int steps2 ^
            "\n  counters: " ^ counters_text shown_counters counts1 ^
            "\n  against: " ^ counters_text shown_counters counts2);
      val _ =
        check (name ^ ": the equation has no hypothesis") (null (Thm.hyps_of eq))
          (fn () => terms_text ctxt (Thm.hyps_of eq));
      val left = map Thm.term_of (Drule.strip_imp_prems (Thm.rhs_of eq));
      val ctxt' = context_of name ctxt_opt;
      val assumed = map Thm.prop_of (Raw_Simplifier.prems_of ctxt');
      val ground = filter (fn t => Term.maxidx_of_term t = ~1) left;
      val _ =
        check (name ^ ": the context assumes the premises left without schematic variables")
          (eq_set (op aconv) (assumed, ground))
          (fn () => "left: " ^ terms_text ctxt left ^ "\n  assumed: " ^ terms_text ctxt assumed);
      val _ =
        cs |> List.app (fn c =>
          let
            val name' = name ^ ": the conclusion " ^ term_text ctxt c;
            val ct = Thm.cterm_of ctxt c;
            val whole =
              capture name' (fn () => simp_rewrite ctxt (Drule.list_implies (cts, ct)));
            val (alone, steps1, counts1) = counted name' (fn c' => simp_rewrite c' ct) ctxt';
            val (again, steps2, counts2) = counted name' (fn c' => simp_rewrite c' ct) ctxt';
            val rhs = Thm.term_of (Thm.rhs_of whole);
            val c' = Thm.term_of (Thm.rhs_of alone);
          in
            check name'
              (eq_list (op aconv) (Logic.strip_imp_prems rhs, left) andalso
                Logic.strip_imp_concl rhs aconv c')
              (fn () => "the one call: " ^ term_text ctxt rhs ^
                "\n  in the context of the premises: " ^ term_text ctxt c');
            check (name' ^ ": hypotheses among the premises left")
              (subset (op aconv) (Thm.hyps_of alone, left))
              (fn () => terms_text ctxt (Thm.hyps_of alone));
            check (name' ^ ": twice, the same result, steps and counters")
              (Thm.prop_of alone aconv Thm.prop_of again andalso steps1 = steps2 andalso
                counts1 = counts2)
              (fn () => "steps " ^ ints [steps1, steps2] ^
                "\n  counters: " ^ counters_text shown_counters counts1 ^
                "\n  again: " ^ counters_text shown_counters counts2)
          end)
    in (eq, ctxt') end;
in

val _ =
  premises_case "premises at eqr, a hypothesis, a condition" (ctx ["b_f1", "b_f2", "b_f3"])
    [\<^prop>\<open>PROP eqr a1 z\<close>, \<^prop>\<open>PROP hp b3\<close>, \<^prop>\<open>PROP cnd gK\<close>]
    [\<^prop>\<open>PROP eqr (f1 a1 b1) z\<close>, \<^prop>\<open>PROP eqr (f2 a3 b3) z\<close>,
     \<^prop>\<open>PROP eqr (f3 gK a1) z\<close>, \<^prop>\<open>PROP eqr a5 z\<close>, \<^prop>\<open>PROP eqr a3 z\<close>];
val _ =
  premises_case "premises rewritten by rules of \<equiv>" (ctx ["b_f1"])
    [\<^prop>\<open>PROP eqr b5 a9\<close>, \<^prop>\<open>PROP hp a9\<close>]
    [\<^prop>\<open>PROP eqr (f1 b5 a9) z\<close>, \<^prop>\<open>PROP hp b4\<close>];
val _ =
  premises_case "a premise with a schematic variable" (ctx ["b_f2"])
    [\<^prop>\<open>PROP hp b3\<close>, schematic ctxt0 "PROP hp u"]
    [\<^prop>\<open>PROP eqr (f2 a3 b3) z\<close>, \<^prop>\<open>PROP eqr a3 z\<close>];

(*the one call rewrites eqr d1 z under hp b4 before imp_hp takes hp b4 away; the context is
  that of the premise left*)
val _ =
  let
    val name = "a premise taken away by a rule on an implication";
    val ctxt = ctx ["b_imp_hp"];
    val hs = [\<^prop>\<open>PROP hp b4\<close>, \<^prop>\<open>PROP hp b3\<close>];
    val (eq, ctxt') = premises_case name ctxt hs [\<^prop>\<open>PROP eqr a1 z\<close>];
    val c = Thm.cterm_of ctxt \<^prop>\<open>PROP eqr d1 z\<close>;
    val whole =
      capture name (fn () => simp_rewrite ctxt (Drule.list_implies (props ctxt hs, c)))
      |> Thm.rhs_of |> Thm.term_of;
    val alone = capture name (fn () => simp_rewrite ctxt' c) |> Thm.rhs_of |> Thm.term_of;
  in
    check_text (name ^ ": the premises left") "hp b3 \<Longrightarrow> PROP ?X"
      (term_text ctxt (Thm.term_of (Thm.rhs_of eq)));
    check_text (name ^ ": the one call on the conclusion eqr d1 z")
      "hp b3 \<Longrightarrow> eqr d2 z" (term_text ctxt whole);
    check_text (name ^ ": eqr d1 z in the context of the premises") "eqr d1 z"
      (term_text ctxt alone)
  end;

val _ =
  let
    val name = "a rule on an implication replaces its conclusion: no context";
    val hs = [\<^prop>\<open>PROP hp b8\<close>, \<^prop>\<open>PROP hp b3\<close>];
    val (eq, ctxt_opt) =
      capture name (fn () => premises (ctx ["b_imp_hp_b8"]) (props ctxt0 hs));
  in
    check name (is_none ctxt_opt) (fn () => "a context");
    check_text (name ^ ": the equation's right side") "hp a8"
      (term_text ctxt0 (Thm.term_of (Thm.rhs_of eq)))
  end;
val _ =
  let
    val name = "no premise: no context";
    val (eq, ctxt_opt) = capture name (fn () => premises (ctx []) []);
  in check name (is_none ctxt_opt andalso Thm.is_reflexive eq) (fn () => thm_text ctxt0 eq) end;

end
\<close>

end
