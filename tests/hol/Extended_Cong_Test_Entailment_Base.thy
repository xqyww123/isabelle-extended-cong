(* The vocabulary and the checks of the conditions shaped as an entailment, \<And>x y. A x y \<Longrightarrow> B x y,
   which the condition prover answers by asking the engine.  Every relation is the full relation
   and every head a constant function or an identity, so that every lemma has a one-line proof;
   the definitions are not simp rules, so the simplifier knows of these constants only what the
   theories on top declare.  No entailment rule is declared here.  Every case states its result
   and eight counters. *)

theory Extended_Cong_Test_Entailment_Base
  imports Extended_Cong_Test_Base
begin

text \<open>The counters of the theories on this one count what extended congruence rules do by themselves.\<close>

declare [[simp_conditions_once = false]]

section \<open>Vocabulary\<close>

typedecl estr
consts G0 :: estr
consts G1 :: estr

definition pk :: "estr \<Rightarrow> bool" where "pk G \<longleftrightarrow> True"
definition ent :: "estr \<Rightarrow> bool" where "ent G \<longleftrightarrow> True"
definition nx :: "estr \<Rightarrow> estr" where "nx G = G"
definition rk :: "estr \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where "rk G x y \<longleftrightarrow> True"
definition rk1 :: "estr \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where "rk1 G x y \<longleftrightarrow> True"
definition rg :: "estr \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where "rg G x y \<longleftrightarrow> True"
definition a1 :: int where "a1 = 0"
definition a2 :: int where "a2 = 0"
definition wr :: "estr \<Rightarrow> int \<Rightarrow> bool" where "wr G x \<longleftrightarrow> True"
definition wg :: "estr \<Rightarrow> int \<Rightarrow> bool" where "wg G x \<longleftrightarrow> True"
definition hk :: "estr \<Rightarrow> int \<Rightarrow> int" where "hk G x = x"
definition hk2 :: "estr \<Rightarrow> int \<Rightarrow> int" where "hk2 G x = x"
definition hk3 :: "estr \<Rightarrow> int \<Rightarrow> int" where "hk3 G x = x"
definition hke :: "estr \<Rightarrow> int \<Rightarrow> int" where "hke G x = x"
definition hke3 :: "estr \<Rightarrow> int \<Rightarrow> int" where "hke3 G x = x"
definition hkm :: "estr \<Rightarrow> int \<Rightarrow> int" where "hkm G x = x"
definition hks :: "estr \<Rightarrow> int \<Rightarrow> int" where "hks G x = x"
definition hkp :: "estr \<Rightarrow> int \<Rightarrow> int" where "hkp G x = x"
definition hki :: "estr \<Rightarrow> int \<Rightarrow> int" where "hki G x = x"
definition hkg :: "estr \<Rightarrow> int \<Rightarrow> int" where "hkg G x = x"
definition hkn :: "estr \<Rightarrow> estr \<Rightarrow> int \<Rightarrow> int" where "hkn G H x = x"
definition rq :: "estr \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where "rq G x y \<longleftrightarrow> True"
definition hq :: "estr \<Rightarrow> int \<Rightarrow> int" where "hq G x = x"
definition rl :: "(int \<Rightarrow> int \<Rightarrow> bool) \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> bool"
  where "rl R xs ys \<longleftrightarrow> True"
definition hl :: "estr \<Rightarrow> int list \<Rightarrow> int list" where "hl G xs = xs"
definition wl :: "estr \<Rightarrow> int list \<Rightarrow> bool" where "wl G xs \<longleftrightarrow> True"


section \<open>Lemmas\<close>

lemma pk_I: "pk G" by (simp add: pk_def)
lemma rk_refl: "rk G x x" by (simp (no_asm) add: rk_def)
lemma rk1_refl: "rk1 G x x" by (simp (no_asm) add: rk1_def)
lemma rk_trans [trans]: "rk G x y \<Longrightarrow> rk G y z \<Longrightarrow> rk G x z" by (simp (no_asm) add: rk_def)
lemma rk1_trans [trans]: "rk1 G x y \<Longrightarrow> rk1 G y z \<Longrightarrow> rk1 G x z" by (simp (no_asm) add: rk1_def)

text \<open>Entailment rules from \<open>rk1 G\<close> to \<open>rk G\<close>: with an ordinary condition; with a condition
  that asks the same question; with a condition that asks a larger question at every level.\<close>

lemma rk1_rk: "pk G \<Longrightarrow> rk1 G x y \<Longrightarrow> rk G x y" by (simp (no_asm) add: rk_def)
lemma self_ent: "(\<And>x y. rk1 G x y \<Longrightarrow> rk G x y) \<Longrightarrow> rk1 G x y \<Longrightarrow> rk G x y"
  by (simp (no_asm) add: rk_def)
lemma grow_ent: "(\<And>x y. rk1 (nx G) x y \<Longrightarrow> rk (nx G) x y) \<Longrightarrow> rk1 G x y \<Longrightarrow> rk G x y"
  by (simp (no_asm) add: rk_def)

text \<open>The relation's own congruence rule, a head that puts its argument at \<open>rk G\<close> without it,
  and a rule that concludes \<open>rk1 G\<close>.\<close>

lemma rk_cong: "rk G x x' \<Longrightarrow> rk G y y' \<Longrightarrow> rk G x y = rk G x' y'" by (simp (no_asm) add: rk_def)
lemma wr_cong: "rk G x x' \<Longrightarrow> wr G x = wr G x'" by (simp (no_asm) add: wr_def)
lemma hk_cong: "rk1 G x x' \<Longrightarrow> rk1 G (hk G x) (hk G x')" by (simp (no_asm) add: rk1_def)

text \<open>Congruence rules with one condition each: the entailment shape; the same with the two
  bound variables in the other order; from \<open>\<equiv>\<close>, in both orders; the two statements in
  different orders, which is no entailment between the two relations; the same relation twice;
  two relations with one normal form; an ordinary condition; a condition that an item of the
  slot reduces to the entailment shape; from \<open>\<equiv>\<close> into the relation \<open>rg G\<close>, whose reflexivity
  has a condition.\<close>

lemma hk2_cong: "(\<And>x y. rk1 G x y \<Longrightarrow> rk G x y) \<Longrightarrow> rk G x x' \<Longrightarrow> rk G (hk2 G x) (hk2 G x')"
  by (simp (no_asm) add: rk_def)
lemma hk3_cong: "(\<And>x y. rk1 G y x \<Longrightarrow> rk G y x) \<Longrightarrow> rk G x x' \<Longrightarrow> rk G (hk3 G x) (hk3 G x')"
  by (simp (no_asm) add: rk_def)
lemma hke_cong: "(\<And>x y. x \<equiv> y \<Longrightarrow> rk G x y) \<Longrightarrow> rk G x x' \<Longrightarrow> rk G (hke G x) (hke G x')"
  by (simp (no_asm) add: rk_def)
lemma hke3_cong: "(\<And>x y. y \<equiv> x \<Longrightarrow> rk G y x) \<Longrightarrow> rk G x x' \<Longrightarrow> rk G (hke3 G x) (hke3 G x')"
  by (simp (no_asm) add: rk_def)
lemma hkm_cong: "(\<And>x y. rk1 G x y \<Longrightarrow> rk G y x) \<Longrightarrow> rk G x x' \<Longrightarrow> rk G (hkm G x) (hkm G x')"
  by (simp (no_asm) add: rk_def)
lemma hks_cong: "(\<And>x y. rk G x y \<Longrightarrow> rk G x y) \<Longrightarrow> rk G x x' \<Longrightarrow> rk G (hks G x) (hks G x')"
  by (simp (no_asm) add: rk_def)
lemma hkn_cong: "(\<And>x y. rk (fst (G, H)) x y \<Longrightarrow> rk G x y) \<Longrightarrow> rk G x x' \<Longrightarrow>
    rk G (hkn G H x) (hkn G H x')"
  by (simp (no_asm) add: rk_def)
lemma hkp_cong: "pk G \<Longrightarrow> rk G x x' \<Longrightarrow> rk G (hkp G x) (hkp G x')"
  by (simp (no_asm) add: rk_def)
lemma hki_cong: "ent G \<Longrightarrow> rk G x x' \<Longrightarrow> rk G (hki G x) (hki G x')"
  by (simp (no_asm) add: rk_def)
lemma ent_I: "(\<And>x y. rk1 G x y \<Longrightarrow> rk G x y) \<Longrightarrow> ent G" by (simp (no_asm) add: ent_def)
lemma hkg_cong: "(\<And>x y. x \<equiv> y \<Longrightarrow> rg G x y) \<Longrightarrow> rk G x x' \<Longrightarrow> rk G (hkg G x) (hkg G x')"
  by (simp (no_asm) add: rk_def)

lemma step: "rk G a1 a2" by (simp (no_asm) add: rk_def)
lemma step1: "rk1 G a1 a2" by (simp (no_asm) add: rk1_def)

text \<open>A relation \<open>rq G\<close> that this theory does not register, and a congruence rule whose
  condition is an entailment from it.\<close>

lemma rq_refl: "rq G x x" by (simp (no_asm) add: rq_def)
lemma rq_trans [trans]: "rq G x y \<Longrightarrow> rq G y z \<Longrightarrow> rq G x z" by (simp (no_asm) add: rq_def)
lemma rq_rk: "rq G x y \<Longrightarrow> rk G x y" by (simp (no_asm) add: rk_def)
lemma hq_cong: "(\<And>x y. rq G x y \<Longrightarrow> rk G x y) \<Longrightarrow> rk G x x' \<Longrightarrow> rk G (hq G x) (hq G x')"
  by (simp (no_asm) add: rk_def)

text \<open>A relation whose reflexivity theorem and transitivity rule have a condition of the
  entailment shape.\<close>

lemma rg_refl: "(\<And>x y. rk1 G x y \<Longrightarrow> rk G x y) \<Longrightarrow> rg G x x" by (simp (no_asm) add: rg_def)
lemma rg_trans [trans]:
  "(\<And>x y. rk1 G x y \<Longrightarrow> rk G x y) \<Longrightarrow> rg G x y \<Longrightarrow> rg G y z \<Longrightarrow> rg G x z"
  by (simp (no_asm) add: rg_def)
lemma wg_cong: "rg G x x' \<Longrightarrow> wg G x = wg G x'" by (simp (no_asm) add: wg_def)
lemma g_step: "rg G a1 a2" by (simp (no_asm) add: rg_def)

text \<open>A lifted relation: \<open>rl R\<close> relates lists; the entailment rule between two of its
  instances has a condition of the entailment shape.\<close>

lemma rl_rk_refl: "rl (rk G) xs xs" by (simp (no_asm) add: rl_def)
lemma rl_rk1_refl: "rl (rk1 G) xs xs" by (simp (no_asm) add: rl_def)
lemma rl_rk_trans [trans]: "rl (rk G) xs ys \<Longrightarrow> rl (rk G) ys zs \<Longrightarrow> rl (rk G) xs zs"
  by (simp (no_asm) add: rl_def)
lemma rl_rk1_trans [trans]: "rl (rk1 G) xs ys \<Longrightarrow> rl (rk1 G) ys zs \<Longrightarrow> rl (rk1 G) xs zs"
  by (simp (no_asm) add: rl_def)
lemma rl_mono: "(\<And>x y. R x y \<Longrightarrow> R' x y) \<Longrightarrow> rl R xs ys \<Longrightarrow> rl R' xs ys"
  by (simp (no_asm) add: rl_def)
lemma hl_cong: "rl (rk1 G) xs xs' \<Longrightarrow> rl (rk1 G) (hl G xs) (hl G xs')" by (simp (no_asm) add: rl_def)
lemma wl_cong: "rl (rk G) xs xs' \<Longrightarrow> wl G xs = wl G xs'" by (simp (no_asm) add: wl_def)
lemma l_step: "rl (rk1 G) [a1] [a2]" by (simp (no_asm) add: rl_def)
lemma l_step0: "rl (rk1 G0) [a1] [a2]" by (simp (no_asm) add: rl_def)


section \<open>The relations \<open>rk G\<close> and \<open>rk1 G\<close>; bundles\<close>

declare rk_refl [cong "rk G"] rk1_refl [cong "rk1 G"]

bundle b_wr = wr_cong [cong "rk G"]
bundle b_rk = rk_cong [cong "rk G"]
bundle b_hk = hk_cong [cong "rk1 G"]
bundle b_hk2 = hk2_cong [cong "rk G"]
bundle b_hk3 = hk3_cong [cong "rk G"]
bundle b_hke = hke_cong [cong "rk G"]
bundle b_hke3 = hke3_cong [cong "rk G"]
bundle b_hkm = hkm_cong [cong "rk G"]
bundle b_hks = hks_cong [cong "rk G"]
bundle b_hkn = hkn_cong [cong "rk G"]
bundle b_hkp = hkp_cong [cong "rk G"]
bundle b_hki = hki_cong [cong "rk G"]
bundle b_step = step [simp]
bundle b_step1 = step1 [simp]
bundle b_pk = pk_I [simp]

text \<open>Stored in the simpset of this theory, where \<open>rq G\<close> is not a registered relation
  (Extended_Cong_Test_Entailment_Late registers it afterwards).\<close>

declare hq_cong [cong "rk G"]

text \<open>A bundle applies its attributes once where it is defined: the bundles of the relations
  \<open>rg G\<close> and \<open>rl R\<close> are in the theories that register them.\<close>


section \<open>The checks\<close>

ML \<open>
structure Entailment_Test =
struct

(*the skeleton of a condition with two bound variables and an implication, without the types*)
fun two_binders t =
  (case t of
    Const ("Pure.all", _) $ Abs (_, _, Const ("Pure.all", _) $ Abs (_, _,
      Const ("Pure.imp", _) $ _ $ _)) => true
  | _ => false);

(*an item of the slot that accepts nothing and counts what it is offered: a condition reaches
  the slot after the cache has missed and the entailment step has sent it on; a condition of a
  reflexivity theorem or transitivity rule is offered once more, by the test before it.  Only
  offers under the counters of the case count: the debug comparison, which asks every answer,
  runs with counters of its own*)
fun observer (two: int Unsynchronized.ref, other: int Unsynchronized.ref,
    stats: Simp_Stats.T option Unsynchronized.ref) : Raw_Simplifier.condition_solver =
  {priority = 1000,
   accepts = fn ctxt => fn t =>
     (case (Simp_Stats.get ctxt, ! stats) of
       (SOME s, SOME s') =>
         if pointer_eq (s, s') then
           if two_binders t then two := ! two + 1 else other := ! other + 1
         else ()
     | _ => ();
      false),
   solve = NONE};

(*an item that accepts the conditions with the two binders and sends them to the prover*)
val accept_two_binders: Raw_Simplifier.condition_solver =
  {priority = 0, accepts = fn _ => two_binders, solve = NONE};

(*an item that accepts the conditions with the two binders and proves none*)
val refuse_two_binders: Raw_Simplifier.condition_solver =
  {priority = 0, accepts = fn _ => two_binders, solve = SOME (fn _ => fn _ => NONE)};

type setup =
 {bundles: string list,           (*included in this order*)
  limit: int option,              (*simp_depth_limit; NONE: the default*)
  observe: bool,                  (*with the observer*)
  extra: Proof.context -> Proof.context};

fun cfg bundles limit : setup = {bundles = bundles, limit = limit, observe = true, extra = I};

fun cfg' bundles limit observe extra : setup =
  {bundles = bundles, limit = limit, observe = observe, extra = extra};

(*the counters that a case checks: the calls of rewrite_cterm; the conditions proved after a miss
  of the cache, those of them that failed, the hits of the cache; the questions to the engine;
  the normal forms made; the conditions offered to the slot, those with the two binders and the
  others*)
val checked =
  ["simp_calls", "condition_proofs", "condition_failures", "condition_cache_hits",
   "engine_questions", "normal_forms", "offered_two_binders", "offered_other"];

fun counts (a, b, c, d, e, f, g, h) = checked ~~ [a, b, c, d, e, f, g, h];

val shown =
  checked @
  ["refl_trans_proofs", "refl_trans_failures", "relation_steps", "eq_steps", "attempts", "taken",
   "visits"];

fun prepare ({bundles, limit, observe, extra}: setup) cells ctxt0 =
  ctxt0
  |> Extended_Cong_Test.include_bundles bundles
  |> (case limit of SOME n => Config.put Raw_Simplifier.simp_depth_limit n | NONE => I)
  |> extra
  |> (if observe then Raw_Simplifier.add_condition_solver ("observer", observer cells) else I);

(*f on the context of the setup: what it gave, and the counters by name*)
fun counted (setup: setup) ctxt0 f =
  let
    val cells = (Unsynchronized.ref 0, Unsynchronized.ref 0, Unsynchronized.ref NONE);
    val (res, counts0) =
      Simp_Stats.counting (fn ctxt => (#3 cells := Simp_Stats.get ctxt; f ctxt))
        (prepare setup cells ctxt0);
  in (res, [("offered_two_binders", ! (#1 cells)), ("offered_other", ! (#2 cells))] @ counts0) end;

datatype expect =
    To of term     (*Simplifier.rewrite gives this right-hand side*)
  | Same           (*Simplifier.rewrite leaves the term as it is*)
  | Goal of term;  (*the tactic leaves exactly this subgoal*)

(*the case: what it gave (NONE: the tactic failed) against want, its counters against checks*)
fun verdict name show want got counts checks =
  let
    val wrong = filter (fn (c, n) => Extended_Cong_Test.counter counts c <> n) checks;
    val ok_result = (case got of SOME ts => eq_list (op aconv) (ts, [want]) | NONE => false);
    fun result NONE = "the tactic fails"
      | result (SOME []) = "nothing left"
      | result (SOME ts) = commas (map show ts);
  in
    Extended_Cong_Test.check name (ok_result andalso null wrong) (fn () =>
      "expected: " ^ show want ^ "\n  got:      " ^ result got ^
      (if null wrong then ""
       else "\n  counters expected: " ^
        commas (map (fn (c, n) => c ^ "=" ^ string_of_int n) wrong)) ^
      "\n  counters: " ^ Extended_Cong_Test.counters_text shown counts)
  end;

(*Simplifier.rewrite on t: its right-hand side*)
fun rewrite name (setup: setup) ctxt0 t expect checks =
  let
    val (th, counts) =
      Extended_Cong_Test.capture name (fn () =>
        counted setup ctxt0 (fn ctxt => Simplifier.rewrite ctxt (Thm.cterm_of ctxt t)));
    val want = (case expect of To u => u | Same => t | Goal _ => raise Fail "rewrite: Goal");
  in
    verdict name (Extended_Cong_Test.term_text ctxt0) want (SOME [Thm.term_of (Thm.rhs_of th)])
      counts checks
  end;

(*asm_simp_tac on the goal prop, whose premises are used and not simplified: the subgoals left*)
fun tactic name (setup: setup) ctxt0 prop expect checks =
  let
    val (res, counts) =
      Extended_Cong_Test.capture name (fn () =>
        counted setup ctxt0 (fn ctxt =>
          Seq.pull (Simplifier.asm_simp_tac ctxt 1 (Goal.init (Thm.cterm_of ctxt prop)))));
    val want = (case expect of Goal g => g | _ => raise Fail "tactic: not a Goal");
  in
    verdict name (Extended_Cong_Test.term_text ctxt0) want
      (Option.map (Thm.prems_of o #1) res) counts checks
  end;

end
\<close>

end
