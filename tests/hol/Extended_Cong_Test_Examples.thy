(* The examples of the design, written with mults G x y for x * y, ones G for the unit and
   eqs G x y for x =\<^bsub>G\<^esub> y: M is mults_M, E the relation's own rule eqs_cong, and
   mults_unit the rewrite rule x * 1 =\<^bsub>G\<^esub> x.  The running example; the subscript to be
   simplified; If; marks at a position of another relation.  Also: an argument changed by \<equiv>
   alone; the choice that no fixed order of the rules gives; a subscript nested in an argument;
   no hypothesis left in a result; schematic variables; simp del: and simp only:; the steps of
   Simp_Steps; two steps at one position; rules of a relation with a condition; an argument that
   is a view of a structure.  Any failing check fails the build. *)

theory Extended_Cong_Test_Examples
  imports Extended_Cong_Test_Relations
begin

section \<open>Rules\<close>

text \<open>M without its premise for the subscript, which it freezes; the rule of If at
  \<open>eqs G\<close>, with and without the premise for the condition.\<close>

lemma mults_M_frozen: "eqs G x x' \<Longrightarrow> eqs G y y' \<Longrightarrow> eqs G (mults G x y) (mults G x' y')"
  unfolding eqs_def mults_def by (rule mod_mult_cong)

lemma if_eqs: "b = b' \<Longrightarrow> (b' \<Longrightarrow> eqs G x x') \<Longrightarrow> (\<not> b' \<Longrightarrow> eqs G y y') \<Longrightarrow>
    eqs G (if b then x else y) (if b' then x' else y')"
  and if_eqs_frozen: "(b \<Longrightarrow> eqs G x x') \<Longrightarrow> (\<not> b \<Longrightarrow> eqs G y y') \<Longrightarrow>
    eqs G (if b then x else y) (if b then x' else y')"
  by (auto simp: eqs_def)

definition idf :: "int \<Rightarrow> int" where "idf x = x"

lemma idf_id: "idf x = x"
  by (simp add: idf_def)

bundle running = mults_M [cong "eqs G"] mults_unit [simp]
bundle running_frozen = mults_M_frozen [cong "eqs G"] mults_unit [simp]
bundle if_rule = if_eqs [cong "eqs G"]
bundle if_rule_frozen = if_eqs_frozen [cong "eqs G"]
bundle idf_step = idf_id [simp]

text \<open>A recursive definition whose branches the rule of If at \<open>eqs G\<close> enters.\<close>

fun pw :: "mstr \<Rightarrow> int \<Rightarrow> nat \<Rightarrow> int" where
  "pw G x n = (if n = 0 then ones G else mults G x (pw G x (n - 1)))"

declare pw.simps [simp del]

text \<open>An equation for an argument; three rules of one head whose left sides \<open>f e b\<close>,
  \<open>f a ?y\<close>, \<open>f ?x b\<close> are declared in this order; the rule of the carrier, with the
  subscript inside its argument.\<close>

lemma atm_401_402: "atm 401 = atm 402"
  by (simp add: atm_def)

definition fabc :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int" where "fabc x y w = 0"

lemma fabc_A: "eqs kK w w' \<Longrightarrow> eqs kK (fabc (atm 610) (atm 612) w) (fabc (atm 610) (atm 612) w')"
  and fabc_B: "eqs kK y y' \<Longrightarrow> eqs kK (fabc (atm 611) y w) (fabc (atm 611) y' w)"
  and fabc_C: "eqs kK x x' \<Longrightarrow> eqs kK (fabc x (atm 612) w) (fabc x' (atm 612) w)"
  and fabc_x: "eqs kK (atm 611) (atm 613)" and fabc_y: "eqs kK (atm 612) (atm 614)"
  and fabc_w: "eqs kK (atm 615) (atm 616)"
  by (simp_all add: fabc_def atm_def eqs_def)

bundle fabc_rules = fabc_A [cong "eqs kK"] fabc_B [cong "eqs kK"] fabc_C [cong "eqs kK"]
  fabc_x [simp] fabc_y [simp] fabc_w [simp]

lemma carr_cong: "carr G = S' \<Longrightarrow> eqs G x x' \<Longrightarrow> (x \<in> carr G) = (x' \<in> S')"
  by (drule sym) (simp add: carr_def)

bundle carr_rule = carr_cong [cong "eqs G"] q4a5_a [simp]

text \<open>A rewriting under a hypothesis about the first factor's new value.\<close>

lemma hyp_a: "eqs kK (atm 771) (atm 772)"
  and hyp_b: "atm 772 \<in> carr kK \<Longrightarrow> eqs kK (atm 773) (atm 774)"
  by (simp_all add: atm_def eqs_def)

bundle hyp_rules = mults_MKp [cong "eqs kK"] hyp_a [simp] hyp_b [simp]


section \<open>The examples\<close>

ML \<open>
local
  open Extended_Cong_Test;
  val ctxt0 = \<^context>;
  val thy = \<^theory>;
  fun ctx bs = include_bundles bs ctxt0;
in

(*the running example: E at the root, M at the two products; one step of the unit rule, one
  instance of M and one of E, then the step of x =G x to True; no question to the engine*)
val _ = probe "the running example: a * (b * 1) =G a * b is True" (ctx ["running"])
  \<^term>\<open>eqs G (mults G a (mults G b (ones G))) (mults G a b)\<close> (SOME \<^term>\<open>True\<close>)
  [eq_to "relation_steps" 1, eq_to "instances" 2, eq_to "eq_steps" 1,
   eq_to "engine_questions" 0];
val _ = probe "the running example: the theorem at the left side" (ctx ["running"])
  \<^term>\<open>eqs G (mults G a (mults G b (ones G))) z\<close> (SOME \<^term>\<open>eqs G (mults G a b) z\<close>)
  [eq_to "engine_questions" 0];

(*the subscript to be simplified: M takes the relation's normal form, walks the subscript, starts
  anew on the term with kK*)
val _ = probe "the subscript fst (K, H): simplified, M started anew" (ctx ["running"])
  \<^term>\<open>eqs kK (mults (fst (kK, hH)) (mults kK a (ones kK)) b) z\<close>
  (SOME \<^term>\<open>eqs kK (mults kK a b) z\<close>) [eq_to "restarts" 1];
val _ = probe "M without its premise for the subscript: the subscript stays"
  (ctx ["running_frozen"])
  \<^term>\<open>eqs kK (mults (fst (kK, hH)) (mults kK a (ones kK)) b) z\<close>
  (SOME \<^term>\<open>eqs kK (mults (fst (kK, hH)) a b) z\<close>) [];
val _ =
  check_outcome "M without its premise for the subscript: the warning at its declaration"
    (fn () => declare thy "cong \"eqs G\"" @{thms mults_M_frozen})
    "(no error)\nWARNING: This congruence rule does not rewrite the argument G, so the simplifier \
    \leaves G unchanged wherever it uses this rule:\n\
    \\<lbrakk>eqs G x x'; eqs G y y'\<rbrakk> \<Longrightarrow> eqs G (mults G x y) (mults G x' y')";

(*If: at a position of eqs kK the rule of If; at a position of \<equiv> HOL's if_weak_cong, as
  without the feature; the rule without the premise for the condition freezes it*)
val _ = probe "If at eqs kK: the condition and the branch simplified" (ctx ["running", "if_rule"])
  \<^term>\<open>eqs kK (if 0 < (1::nat) then mults kK a (ones kK) else c) z\<close> (SOME \<^term>\<open>eqs kK a z\<close>) [];
val _ = probe "If at a position of \<equiv>: as without the feature" (ctx ["running", "if_rule"])
  \<^term>\<open>(if 0 < (1::nat) then mults kK a (ones kK) else c) = z\<close>
  (SOME \<^term>\<open>mults kK a (ones kK) = z\<close>) [];
val _ = probe "If at eqs kK, the condition frozen: it stays" (ctx ["running", "if_rule_frozen"])
  \<^term>\<open>eqs kK (if 0 < (1::nat) then mults kK a (ones kK) else c) z\<close>
  (SOME \<^term>\<open>eqs kK (if 0 < (1::nat) then a else c) z\<close>) [];
val _ =
  gen_probe {conv = Simplifier.rewrite, idempotent = false}
    "a recursive definition at a position of \<equiv>: unfolded once"
    (ctx ["running", "if_rule"] |> Simplifier.add_simps @{thms pw.simps})
    \<^term>\<open>pw G x m = z\<close>
    (SOME \<^term>\<open>(if m = 0 then ones G else mults G x (pw G x (m - 1))) = z\<close>) NONE [];
val _ =
  let
    val ctxt = ctx ["running", "if_rule"] |> Simplifier.add_simps @{thms pw.simps};
    val (res, _, _) = run_conv Simplifier.rewrite 200 ctxt \<^term>\<open>eqs G (pw G x m) z\<close>;
  in
    check "the same at eqs G with the rule of If: unfolded without end, the step limit"
      (is_none res) (fn () => result_text ctxt res)
  end;

(*marks: a term simplified at \<equiv> arrives at eqs kK: a difference visit makes the step of eqs kK*)
val _ = probe "simplified at \<equiv> under idf, moved to eqs kK: a difference visit"
  (ctx ["running", "idf_step"])
  \<^term>\<open>eqs kK (idf (mults kK b (ones kK))) z\<close> (SOME \<^term>\<open>eqs kK b z\<close>)
  [at_least "differences" 1];
val _ = probe "a branch frozen at \<equiv> by if_weak_cong, moved to eqs kK: simplified there"
  (ctx ["running", "if_rule", "idf_step"])
  \<^term>\<open>eqs kK (idf (if c then mults kK b (ones kK) else d)) z\<close>
  (SOME \<^term>\<open>eqs kK (if c then b else d) z\<close>) [];

(*only \<equiv> changes an argument: the rule is not instantiated, the results are combined*)
val _ = probe "an argument changed by \<equiv> alone: no instance of the rule"
  (ctx ["running"] |> Simplifier.add_simps @{thms atm_401_402})
  \<^term>\<open>eqs kK (mults kK (atm 401) b) z\<close>
  (SOME \<^term>\<open>eqs kK (mults kK (atm 402) b) z\<close>)
  [eq_to "instances" 0, at_least "combinations" 1];

(*rules f e b, f a ?y, f ?x b declared in this order: at f a b only the last two match, and the
  last declared is chosen, although the first is more specific than the last*)
val _ = probe "the choice among the rules that match, not a fixed order" (ctx ["fabc_rules"])
  \<^term>\<open>eqs kK (fabc (atm 611) (atm 612) (atm 615)) z\<close>
  (SOME \<^term>\<open>eqs kK (fabc (atm 613) (atm 612) (atm 615)) z\<close>) [];

(*the subscript inside the argument carr G: the relation eqs (fst (kK, hH)) in normal form*)
val _ = probe "a subscript nested in an argument" (ctx ["carr_rule"])
  \<^term>\<open>atm 51 \<in> carr (fst (kK, hH))\<close> (SOME \<^term>\<open>atm 52 \<in> carr kK\<close>) [];

(*the hypothesis of a rewriting is not left in the result*)
val _ =
  let
    val ctxt = ctx ["hyp_rules"];
    val th =
      Simplifier.rewrite ctxt \<^cterm>\<open>eqs kK (mults kK (atm 771) (atm 773)) z\<close>;
  in
    check "a rewriting under a hypothesis: the hypothesis is not left in the result"
      (null (Thm.hyps_of th) andalso Thm.nprems_of th = 0 andalso
        Thm.term_of (Thm.rhs_of th) aconv \<^term>\<open>eqs kK (mults kK (atm 772) (atm 774)) z\<close>)
      (fn () => thm_text ctxt th ^ "; hypotheses: " ^
        commas (map (term_text ctxt) (Thm.hyps_of th)))
  end;

end
\<close>


section \<open>Schematic variables\<close>

ML \<open>
local
  open Extended_Cong_Test;
  val ctxt = include_bundles ["running"] \<^context>;
  val r = Var (("r", 0), \<^Type>\<open>int\<close>);
  val goal =
    HOLogic.mk_Trueprop (\<^Const>\<open>eqs\<close> $ \<^Const>\<open>kK\<close> $
      \<^term>\<open>mults kK a (mults kK b (ones kK))\<close> $ r);
  fun after tac = Seq.pull (tac ctxt 1 (Goal.init (Thm.cterm_of ctxt goal)));
in

(*simp instantiates ?r by the relation's solver*)
val _ =
  (case after Simplifier.asm_full_simp_tac of
    SOME (st, _) =>
      check "simp on eqs kK (a * (b * 1)) ?r: ?r := a * b"
        (Thm.nprems_of st = 0 andalso
          Logic.unprotect (Thm.concl_of st) aconv
            HOLogic.mk_Trueprop (\<^term>\<open>eqs kK (mults kK a (mults kK b (ones kK)))\<close> $
              \<^term>\<open>mults kK a b\<close>))
        (fn () => thm_text ctxt st)
  | NONE => check "simp on eqs kK (a * (b * 1)) ?r: ?r := a * b" false (K "the tactic fails"));

(*the safe simp tactic does not instantiate ?r*)
val _ =
  (case after Simplifier.safe_asm_full_simp_tac of
    SOME (st, _) =>
      check "safe simp on eqs kK (a * (b * 1)) ?r: ?r not instantiated"
        (Thm.nprems_of st = 1 andalso exists (fn t => Term.exists_subterm (equal r) t)
          (Thm.prems_of st))
        (fn () => thm_text ctxt st)
  | NONE =>
      check "safe simp on eqs kK (a * (b * 1)) ?r: ?r not instantiated" false
        (K "the tactic fails"));

(*a schematic subscript is simplified with, not instantiated*)
val _ =
  probe "a schematic subscript: simplified with, not instantiated" ctxt
    (\<^Const>\<open>eqs\<close> $ Var (("G", 0), \<^Type>\<open>mstr\<close>) $
      (\<^Const>\<open>mults\<close> $ Var (("G", 0), \<^Type>\<open>mstr\<close>) $ \<^term>\<open>a::int\<close> $
        (\<^Const>\<open>ones\<close> $ Var (("G", 0), \<^Type>\<open>mstr\<close>))) $ \<^term>\<open>z::int\<close>)
    (SOME (\<^Const>\<open>eqs\<close> $ Var (("G", 0), \<^Type>\<open>mstr\<close>) $ \<^term>\<open>a::int\<close> $ \<^term>\<open>z::int\<close>)) [];

end
\<close>


section \<open>simp del:, simp only:, and the steps of Simp_Steps\<close>

ML \<open>
local
  open Extended_Cong_Test;
  val ctxt0 = \<^context>;
  val with_rule = Simplifier.add_simps @{thms q4a5_a} ctxt0;
in

val _ = probe "a rewrite rule of eqs kK" with_rule \<^term>\<open>eqs kK (atm 51) z\<close>
  (SOME \<^term>\<open>eqs kK (atm 52) z\<close>) [];
val _ = probe "simp del: of the rule: no rewrite" (Simplifier.del_simps @{thms q4a5_a} with_rule)
  \<^term>\<open>eqs kK (atm 51) z\<close> (SOME \<^term>\<open>eqs kK (atm 51) z\<close>) [];
val _ = probe "a reflexive statement is True by the rule the registration adds" ctxt0
  \<^term>\<open>eqs kK (atm 7) (atm 7)\<close> (SOME \<^term>\<open>True\<close>) [];
val _ = probe "simp del: of the reflexivity theorem removes that rule"
  (Simplifier.del_simps @{thms eqs_refl} ctxt0)
  \<^term>\<open>eqs kK (atm 7) (atm 7)\<close> (SOME \<^term>\<open>eqs kK (atm 7) (atm 7)\<close>) [];
val _ = probe "simp only: does not keep that rule" (Raw_Simplifier.clear_simpset ctxt0)
  \<^term>\<open>eqs kK (atm 7) (atm 7)\<close> (SOME \<^term>\<open>eqs kK (atm 7) (atm 7)\<close>) [];
val _ = probe "simp only: keeps the extended congruence rules"
  (Raw_Simplifier.clear_simpset ctxt0 |> Simplifier.add_simps @{thms q4a5_a})
  \<^term>\<open>eqs kK (atm 51) z\<close> (SOME \<^term>\<open>eqs kK (atm 52) z\<close>) [];

(*a step of a rule of the relation and the application of E that changes the term: two steps,
  and a bound of one step is reached*)
val _ =
  let val (res, steps, _) = rewrite with_rule \<^term>\<open>eqs kK (atm 51) z\<close> in
    check "a rewrite at a relation and the application of E: two steps"
      (res = SOME \<^term>\<open>eqs kK (atm 52) z\<close> andalso steps = 2)
      (fn () => result_text ctxt0 res ^ ", steps " ^ string_of_int steps)
  end;
val _ =
  let val (res, _, _) = run_conv Simplifier.rewrite 1 with_rule \<^term>\<open>eqs kK (atm 51) z\<close> in
    check "a bound of one step is reached" (is_none res) (fn () => result_text ctxt0 res)
  end;

end
\<close>


section \<open>Two steps at one position; rules of a relation with a condition\<close>

lemma two_a: "eqs kK (atm 901) (atm 902)" and two_b: "eqs kK (atm 902) (atm 903)"
  and two_eq: "atm 904 = atm 905" and two_c: "eqs kK (atm 905) (atm 906)"
  and pa_52: "pa (atm 52)"
  by (simp_all add: atm_def eqs_def pa_def)

ML \<open>
local
  open Extended_Cong_Test;
  val ctxt0 = \<^context>;
  fun with_rules ths = Simplifier.add_simps ths ctxt0;
in

val _ = probe "two steps of the relation at one position" (with_rules @{thms two_a two_b})
  \<^term>\<open>eqs kK (atm 901) z\<close> (SOME \<^term>\<open>eqs kK (atm 903) z\<close>)
  [eq_to "relation_steps" 2];
val _ = probe "a step of \<equiv>, then one of the relation, at one position"
  (with_rules @{thms two_eq two_c})
  \<^term>\<open>eqs kK (atm 904) z\<close> (SOME \<^term>\<open>eqs kK (atm 906) z\<close>)
  [eq_to "relation_steps" 1, eq_to "eq_steps" 1];
val _ = probe "a rule of the relation whose condition is proved" (with_rules @{thms q4a5_b pa_52})
  \<^term>\<open>eqs kK (atm 53) z\<close> (SOME \<^term>\<open>eqs kK (atm 54) z\<close>) [];
val _ = probe "a rule of the relation whose condition is not proved: no rewrite"
  (with_rules @{thms q4a5_b}) \<^term>\<open>eqs kK (atm 53) z\<close> (SOME \<^term>\<open>eqs kK (atm 53) z\<close>) [];

end
\<close>


section \<open>An argument that is a view of a structure\<close>

text \<open>\<open>mv S\<close> stands for a view of a structure, as \<open>group.monoid S\<close> is the monoid of a group.  A
  rule whose argument is \<open>mv S\<close> rewrites it by a premise on the whole argument, \<open>mv S = M'\<close>.
  A premise on the variable inside, \<open>S = S'\<close>, is read as a condition: the argument then changes
  without a premise, and the rule is refused.\<close>

definition mv :: "mstr \<Rightarrow> mstr" where "mv S = S"

lemma mults_view:
  "mv S = M' \<Longrightarrow> eqs (mv S) x x' \<Longrightarrow> eqs (mv S) y y' \<Longrightarrow>
    eqs (mv S) (mults (mv S) x y) (mults M' x' y')"
  unfolding eqs_def mults_def by (rule mod_mult_cong)

lemma mults_view_inner:
  "S = S' \<Longrightarrow> eqs (mv S) x x' \<Longrightarrow> eqs (mv S) y y' \<Longrightarrow>
    eqs (mv S) (mults (mv S) x y) (mults (mv S') x' y')"
  unfolding eqs_def mults_def by (rule mod_mult_cong)

ML \<open>
local
  open Extended_Cong_Test;
  val ctxt0 = \<^context>;
  fun added th = Simplifier.add_extended_cong NONE th (Context.Proof ctxt0);
in

val _ = check "a premise on the whole argument: the rule is added"
  (is_some (added @{thm mults_view})) (K "the rule is refused");
val _ = check "a premise on the variable inside the argument: the rule is refused"
  (is_none (added @{thm mults_view_inner})) (K "the rule is added");
val _ = probe "the rule with the premise on the whole argument, at eqs (mv kK)"
  (Simplifier.add_simps @{thms mults_unit} (Context.proof_of (the (added @{thm mults_view}))))
  \<^term>\<open>eqs (mv kK) (mults (mv kK) (mults (mv kK) a (ones (mv kK))) b) z\<close>
  (SOME \<^term>\<open>eqs (mv kK) (mults (mv kK) a b) z\<close>) [];

end
\<close>

end
