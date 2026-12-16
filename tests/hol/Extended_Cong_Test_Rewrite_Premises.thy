(* Simplifier.asm_full_simp_premises on HOL.  One context of a subgoal's premises, reused for
   several conclusions, gives each the result of its own asm_full_simp_tac on the whole subgoal,
   with no hypothesis left.  A conclusion that needs conditions proved k deep is rewritten there
   as in the one call, for every simp_depth_limit, without and with an extended congruence rule in
   the simpset, from a caller outside any simplification and from one at simp depth 1; the second
   reaches one level less.  The context has the caller's body mode and visibility.  The steps of
   the premises and of a conclusion add up to those of the one call.  A premise that becomes False
   is assumed there and closes no conclusion, while the one call proves the subgoal.  Any failing
   check fails the build. *)

theory Extended_Cong_Test_Rewrite_Premises
  imports Extended_Cong_Test_Base
begin

consts P :: "nat \<Rightarrow> bool" Q :: "nat \<Rightarrow> bool" R :: "nat \<Rightarrow> bool"

ML \<open>
structure Rewrite_Premises_Test =
struct

open Extended_Cong_Test;

(*the premises hs and conclusions cs of a case read together, so that a name has one type*)
fun read_case ctxt hs cs =
  chop (length hs) (map (Thm.cterm_of ctxt) (Syntax.read_props ctxt (hs @ cs)));

(*rewrite_cterm with the prover of the simplification tactics, throughout*)
fun simp_rewrite ctxt =
  Raw_Simplifier.rewrite_cterm (true, true, true) (Simplifier.simp_tac_prover ctxt) ctxt;

(*the context that a prover gets inside a call of rewrite_cterm on ctxt, one simp depth deeper,
  kept in a ref: the call tries the rule R 0 ==> P 0 = True on P 0.  Where the prover is not
  called, the check of this name fails*)
fun inner_context name ctxt =
  capture name (fn () =>
    let
      val kept = Unsynchronized.ref NONE;
      fun prover ctxt' _ = (kept := SOME ctxt'; NONE);
      val rule = Thm.assume (Thm.cterm_of ctxt \<^prop>\<open>R 0 \<Longrightarrow> P 0 = True\<close>);
      val _ =
        Raw_Simplifier.rewrite_cterm (false, false, false) prover
          (Simplifier.add_simps [rule] ctxt) (Thm.cterm_of ctxt \<^prop>\<open>P 0\<close>);
    in ! kept end)
  |> context_of name;

(*what asm_full_simp_tac leaves: the conclusions of the subgoals*)
fun state_text _ NONE = "failed"
  | state_text ctxt (SOME st) =
      if Thm.no_prems st then "proved"
      else commas (map (term_text ctxt o Logic.strip_imp_concl) (Thm.prems_of st));

fun separately ctxt goal =
  Seq.pull (Simplifier.asm_full_simp_tac ctxt 1 (Goal.init goal)) |> Option.map #1;

(*the subgoal of goal with the context of its premises, as a client would use it: the premises
  rewritten by the equation, the conclusion simplified in that context in a focus that assumes
  the premises left*)
fun by_premise_context ctxt (eq, ctxt') goal =
  let
    val x = Thm.term_of (Drule.strip_imp_concl (Thm.lhs_of eq));
    val eq_c =
      Thm.instantiate (TVars.empty, Vars.make1 (dest_Var x, Drule.strip_imp_concl goal)) eq;
    val st = Conv.gconv_rule (K eq_c) 1 (Goal.init goal);
  in
    Subgoal.FOCUS_PREMS (fn _ => Simplifier.asm_full_simp_tac ctxt' 1) ctxt 1 st
    |> Seq.pull |> Option.map #1
  end;

(*each conclusion: what the one call leaves (expected), and the same from the context of the
  premises, without hypotheses*)
fun reused_case name ctxt hs cases =
  let
    val (cts, cs) = read_case ctxt hs (map #1 cases);
    val (eq, ctxt_opt) = capture name (fn () => Simplifier.asm_full_simp_premises ctxt cts);
    val ctxt' = context_of name ctxt_opt;
  in
    (cs ~~ cases) |> List.app (fn (c, (text, expected)) =>
      let
        val name' = name ^ ": " ^ text;
        val goal = Drule.list_implies (cts, c);
        val one = capture name' (fn () => separately ctxt goal);
        val reused = capture name' (fn () => by_premise_context ctxt (eq, ctxt') goal);
        val same =
          (case (one, reused) of
            (SOME st1, SOME st2) =>
              eq_list (op aconv) (Thm.prems_of st1, Thm.prems_of st2) andalso
                null (Thm.hyps_of st2)
          | (NONE, NONE) => true
          | _ => false);
      in
        check_text (name' ^ ", the one call") expected (state_text ctxt one);
        check name' same (fn () =>
          "asm_full_simp_tac: " ^ state_text ctxt one ^
          "\n  the context of the premises: " ^ state_text ctxt reused ^
          (case reused of
            SOME st => "\n  hypotheses: " ^ commas (map (term_text ctxt) (Thm.hyps_of st))
          | NONE => ""))
      end)
  end;

(*Q 3 needs the conditions Q 2, Q 1 proved one inside the other: at each simp_depth_limit the
  context gives the one call's conclusion; the one call proves it at some limits, not at others.
  Whether it is proved, at the limits 1 to 5*)
fun depth_checks name ctxt0 =
  let
    fun at k =
      let
        val name' = name ^ ", simp_depth_limit " ^ string_of_int k;
        val ctxt = Config.put Raw_Simplifier.simp_depth_limit k ctxt0;
        val (cts, cs) =
          read_case ctxt ["Q 0", "\<And>n. Q n \<Longrightarrow> Q (Suc n)"] ["Q (Suc (Suc (Suc 0)))"];
        val c = the_single cs;
        val (_, ctxt_opt) =
          capture name' (fn () => Simplifier.asm_full_simp_premises ctxt cts);
        val whole = capture name' (fn () => simp_rewrite ctxt (Drule.list_implies (cts, c)));
        val alone = capture name' (fn () => simp_rewrite (context_of name' ctxt_opt) c);
        val (w, a) = (Thm.term_of (Thm.rhs_of whole), Thm.term_of (Thm.rhs_of alone));
        val proved = w aconv \<^prop>\<open>True\<close>;
        val _ =
          check name' ((if proved then w else Logic.strip_imp_concl w) aconv a)
            (fn () =>
              "the one call: " ^ term_text ctxt w ^ "\n  in the context: " ^ term_text ctxt a);
      in proved end;
    val proved = map at [1, 2, 3, 4, 5];
    val _ =
      check (name ^ ": the limits reach the depth") (exists I proved andalso exists not proved)
        (fn () => "proved at " ^ commas (map Bool.toString proved));
  in proved end;

(*depth_checks from ctxt0 and from the context of a prover inside a call on it, at simp depth 1:
  there each limit reaches one level less, so the context of the premises has the depth of its
  caller, not 0*)
fun depth_checks_from_both name ctxt0 =
  let
    val outer = depth_checks name ctxt0;
    val name' = name ^ ", from simp depth 1";
    val inner = depth_checks name' (inner_context name' ctxt0);
  in
    check (name ^ ": from simp depth 1, one level less") (inner = false :: take 4 outer)
      (fn () =>
        "from depth 0: " ^ commas (map Bool.toString outer) ^
        "\n  from depth 1: " ^ commas (map Bool.toString inner))
  end;

(*the context has the caller's body mode and visibility, not those of the call inside: body and
  invisible*)
fun mode_checks name ctxt0 =
  let
    val ctxt = ctxt0 |> Variable.set_body false |> Context_Position.set_visible true;
    val (cts, _) = read_case ctxt ["x = (y :: nat)", "P x"] [];
    val (_, ctxt_opt) = capture name (fn () => Simplifier.asm_full_simp_premises ctxt cts);
    val ctxt' = context_of name ctxt_opt;
  in
    check (name ^ ": not in body mode") (not (Variable.is_body ctxt')) (K "body mode");
    check (name ^ ": visible") (Context_Position.is_visible ctxt') (K "invisible")
  end;

end
\<close>

ML \<open>
local
  open Extended_Cong_Test Rewrite_Premises_Test;
  val ctxt0 = \<^context>;
in

val _ =
  reused_case "one context of the premises, several conclusions" ctxt0
    ["x = (y :: nat)", "P x", "\<And>i. i < n \<Longrightarrow> Q i", "0 < n"]
    [("P y", "proved"), ("Q 0", "proved"), ("R x", "R y"), ("R y \<or> P y", "proved"),
     ("Q n", "Q n"), ("R (x + 0)", "R y")];
val _ =
  reused_case "premises rewritten by each other" ctxt0
    ["f x = (1 :: nat)", "x = 0"] [("f 0 = 1", "proved"), ("R (f x)", "R (Suc 0)"), ("R x", "R 0")];
val _ =
  reused_case "a True premise" ctxt0 ["True", "P 3"] [("P 3", "proved"), ("R 3", "R 3")];
val _ =
  reused_case "arithmetic from the premises" ctxt0 ["i < (n :: nat)"]
    [("i \<le> n", "proved"), ("Suc i \<le> n", "proved"), ("R i", "R i")];

val _ = depth_checks_from_both "the depth" ctxt0;
val _ = mode_checks "the caller's body mode and visibility" ctxt0;

(*the steps of the premises and of a conclusion that stays an implication's conclusion add up
  to those of the one call*)
val _ =
  let
    val name = "the steps of the premises and of the conclusion";
    val (cts, cs) = read_case ctxt0 ["x = (y :: nat)", "P x"] ["R (x + 0)"];
    val c = the_single cs;
    fun steps f =
      capture name (fn () =>
        (case Simp_Steps.counting step_bound f ctxt0 of (res, n) => (Exn.release res, n)));
    val ((_, ctxt_opt), n1) = steps (fn ctxt => Simplifier.asm_full_simp_premises ctxt cts);
    val (_, n2) =
      steps (fn ctxt => simp_rewrite (Simp_Steps.inherit ctxt (context_of name ctxt_opt)) c);
    val (_, n) = steps (fn ctxt => simp_rewrite ctxt (Drule.list_implies (cts, c)));
  in check name (n1 + n2 = n) (fn () => ints [n1, n2, n]) end;

(*a premise that becomes False: assumed in the context, which leaves a conclusion as it is; the
  one call proves the subgoal*)
val _ =
  let
    val name = "a premise that becomes False";
    val (cts, cs) = read_case ctxt0 ["P 2", "Suc n = 0"] ["R n"];
    val c = the_single cs;
    val (eq, ctxt_opt) = capture name (fn () => Simplifier.asm_full_simp_premises ctxt0 cts);
    val ctxt' = context_of name ctxt_opt;
    val left = map Thm.term_of (Drule.strip_imp_prems (Thm.rhs_of eq));
    val assumed = map Thm.prop_of (Raw_Simplifier.prems_of ctxt');
    val alone = Thm.term_of (Thm.rhs_of (capture name (fn () => simp_rewrite ctxt' c)));
    val one = capture name (fn () => separately ctxt0 (Drule.list_implies (cts, c)));
  in
    check (name ^ ": left and assumed")
      (member (op aconv) left \<^prop>\<open>False\<close> andalso member (op aconv) assumed \<^prop>\<open>False\<close>)
      (fn () => thm_text ctxt0 eq ^ "\n  assumed: " ^ commas (map (term_text ctxt0) assumed));
    check_text (name ^ ": the conclusion in the context") "R n" (term_text ctxt0 alone);
    check_text (name ^ ": the one call") "proved" (state_text ctxt0 one)
  end;

end
\<close>

text \<open>The same with an extended congruence rule in the simpset: the call takes the path of the
  engine, and the context carries its slot of assumed propositions.\<close>

definition sr :: "nat \<Rightarrow> nat \<Rightarrow> bool" where "sr x y \<longleftrightarrow> x = y"

lemma sr_refl: "sr x x" and sr_trans: "sr x y \<Longrightarrow> sr y z \<Longrightarrow> sr x z"
  and sr_Suc: "sr x x' \<Longrightarrow> sr (Suc x) (Suc x')"
  by (simp_all add: sr_def)

declare sr_trans [trans]
declare sr_refl [cong "sr"] sr_Suc [cong "sr"]

ML \<open>
local
  open Extended_Cong_Test Rewrite_Premises_Test;
  val ctxt0 = \<^context>;
in

val _ =
  check "an extended congruence rule in the simpset"
    (not (null (extended_congs ctxt0 \<^const_name>\<open>Suc\<close>))) (K "none at Suc");
val _ = depth_checks_from_both "the depth with extended rules" ctxt0;
val _ =
  reused_case "with extended rules" ctxt0
    ["x = (y :: nat)", "P x", "\<And>i. i < n \<Longrightarrow> Q i", "0 < n"]
    [("P y", "proved"), ("Q 0", "proved"), ("R (x + 0)", "R y")];

end
\<close>

end
