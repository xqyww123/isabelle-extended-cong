(* The loop detection (option simp_loop_detection) with extended congruence rules: cycles at the
   position of a relation and in the parameter of a relation, the relation as part of what is
   compared, the mark of a term left when a later step moves it between a position of \<equiv> and one of
   a relation, a term that recurs inside its own result at a relation, the known corner of a term
   left in a nested call, no loop where a simproc gave a rule, where a mark ends the next round or
   where the call's cache has changed, and the exception LOOP.  Also: a statement U t t gives no
   rule of its relation.  The detection on Isabelle's own simplifier is
   tested with generic_mksimps (Loop_Detection_Test).  Any failing check fails the build. *)

theory Extended_Cong_Test_Loop_Detection
  imports Extended_Cong_Test_Relations
begin

declare [[simp_loop_detection = skip]]

text \<open>Below, a simproc has a state, and the premise \<open>lok = lno\<close> spoils the proof of the condition
  \<open>lok\<close>: \<open>simp_conditions_once\<close> excludes both.\<close>

declare [[simp_conditions_once = false]]

definition la :: int where "la = 0"
definition lb :: int where "lb = 0"
definition lc :: int where "lc = 0"
definition ld :: int where "ld = 0"
definition le :: int where "le = 0"
definition lf :: int where "lf = 0"
definition gp1 :: mstr where "gp1 = MStr 12"
definition gp2 :: mstr where "gp2 = MStr 12"

text \<open>The argument of \<open>at_rel\<close> is at \<open>eqs kK\<close>, that of \<open>at_param\<close> at \<open>eqs gp1\<close>, those of
  \<open>at_eq\<close>, \<open>to_rel\<close> and \<open>wrap\<close> at \<open>\<equiv>\<close>.\<close>

definition at_rel :: "int \<Rightarrow> int" where "at_rel x = 0"
definition at_param :: "int \<Rightarrow> int" where "at_param x = 0"
definition at_eq :: "int \<Rightarrow> int" where "at_eq x = 0"
definition to_rel :: "int \<Rightarrow> int" where "to_rel x = 0"
definition to_eq :: "int \<Rightarrow> int" where "to_eq x = 0"
definition wrap :: "int \<Rightarrow> int" where "wrap x = x"
definition lr :: "int \<Rightarrow> int" where "lr x = 0"
definition lq :: "int \<Rightarrow> int" where "lq x = 0"
definition lok :: bool where "lok = True"
definition lno :: bool where "lno = False"
definition ln1 :: bool where "ln1 = False"
definition ln2 :: bool where "ln2 = False"
definition lg :: "bool \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int" where "lg p x y = 0"
definition lh :: "int \<Rightarrow> int" where "lh x = 0"
definition lt :: bool where "lt = True"
definition lu :: int where "lu = 0"
definition ls :: int where "ls = 0"
definition lm :: "mstr \<Rightarrow> int \<Rightarrow> int" where "lm G x = 0"
definition l2 :: "bool \<Rightarrow> bool \<Rightarrow> int \<Rightarrow> bool \<Rightarrow> int" where "l2 p q x r = 0"
definition l1 :: "bool \<Rightarrow> int \<Rightarrow> int" where "l1 p x = 0"
definition lv :: "(int \<Rightarrow> int) \<Rightarrow> bool" where "lv f = True"
definition lw :: "(int \<Rightarrow> int) \<Rightarrow> int \<Rightarrow> int" where "lw f x = 0"
definition l3 :: "bool \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int" where "l3 p x y z = 0"
definition l4 :: "int \<Rightarrow> int" where "l4 x = 0"

lemmas ld_defs = la_def lb_def lc_def ld_def le_def lf_def gp1_def gp2_def at_rel_def at_param_def
  at_eq_def to_rel_def to_eq_def wrap_def lr_def lq_def lok_def lg_def
  lh_def ln1_def ln2_def lt_def lu_def ls_def lm_def l2_def l1_def lv_def lw_def
  l3_def l4_def eqs_def

lemma at_rel_cong: "eqs kK x x' \<Longrightarrow> at_rel x = at_rel x'"
  and to_eq_cong: "eqs kK x x' \<Longrightarrow> to_eq x = to_eq x'"
  and at_param_cong: "eqs gp1 x x' \<Longrightarrow> at_param x = at_param x'"
  and lq_cong: "eqs kK x x' \<Longrightarrow> eqs kK (lq x) (lq x')"
  by (simp_all add: ld_defs)

text \<open>The steps that move a term from \<open>\<equiv>\<close> to the relation, and back.\<close>

lemma to_rel_step: "to_rel x = at_rel x"
  and to_eq_step: "to_eq x = at_eq x"
  by (simp_all add: ld_defs)

text \<open>A rule with the condition \<open>True\<close> is tried after the rules without a condition.\<close>

lemma rel_ab: "eqs kK la lb"
  and rel_ba: "eqs kK lb la"
  and eq_ab: "la = lb"
  and eq_ba_late: "True \<Longrightarrow> lb = la"
  and rel_bc: "eqs kK lb lc"
  and rel_de: "eqs kK ld le"
  and rel_ed: "eqs kK le ld"
  and eq_df_late: "True \<Longrightarrow> ld = lf"
  and param_12: "gp1 = gp2"
  and param_21: "gp2 = gp1"
  and rel_param: "eqs gp2 la lc"
  and wrap_rel: "eqs kK (wrap x) x"
  and lr_rec: "eqs kK (lr x) (lq (lr x))"
  and rel_b_eq: "eqs kK lb (at_eq lb)"
  and eq_bc_late: "True \<Longrightarrow> lb = lc"
  and rel_ab_ok: "lok \<Longrightarrow> eqs kK la lb"
  and rel_ac_late: "True \<Longrightarrow> eqs kK la lc"
  and rel_aa: "eqs kK la la"
  and lok: "lok"
  and lok_late: "True \<Longrightarrow> lok"
  and lh_step: "lh x = lg (lok = lno) x x"
  and lg_step: "lg p lb y = lh y"
  and ln_12: "ln1 = ln2"
  and ln_21: "ln2 = ln1"
  by (simp_all add: ld_defs)

text \<open>The second argument of \<open>lg\<close> is simplified under the first as a premise.\<close>

lemma lg_cong: "eqs kK x x' \<Longrightarrow> (p \<Longrightarrow> eqs kK y y') \<Longrightarrow> lg p x y = lg p x' y'"
  and lh_cong_if: "ln1 \<Longrightarrow> eqs kK x x' \<Longrightarrow> lh x = lh x'"
  and lh_cong: "eqs kK x x' \<Longrightarrow> lh x = lh x'"
  by (simp_all add: ld_defs)

text \<open>Under \<open>lt\<close> and \<open>lok = lno\<close> the parameter \<open>gp1\<close> becomes \<open>gp2\<close> by the second, under \<open>lt\<close> alone by
  the first.\<close>

lemma lm_cong: "G = G' \<Longrightarrow> eqs G x x' \<Longrightarrow> lm G x = lm G' x'"
  and lm_cong_ok: "lok \<Longrightarrow> G = G' \<Longrightarrow> eqs kK x x' \<Longrightarrow> lm G x = lm G' x'"
  and l2_cong: "(p \<Longrightarrow> q \<Longrightarrow> eqs kK x x') \<Longrightarrow> (p \<Longrightarrow> r = r') \<Longrightarrow> l2 p q x r = l2 p q x' r'"
  and l1_cong: "(p \<Longrightarrow> eqs kK x x') \<Longrightarrow> l1 p x = l1 p x'"
  and param_no: "lok = lno \<Longrightarrow> gp1 = gp2"
  and param_lt: "lt \<Longrightarrow> gp1 = gp2"
  and lu_step: "lu = l2 lt (lok = lno) (lm gp1 la) (eqs gp1 lc ld)"
  and l2_step: "l2 p q x r = l1 p x"
  and l1_step: "l1 lt (lm gp2 lb) = lu"
  and lu_step_alone: "lu = l2 lt (lok = lno) (lm gp1 la) lt"
  by (simp_all add: ld_defs)

text \<open>\<open>ru\<close> entails \<open>eqs\<close> only under \<open>lok = lno\<close>.\<close>

lemma eqs_ru: "eqs G x y \<Longrightarrow> ru G x y"
  unfolding eqs_def ru_def by (erule mod_dvd_cancel) simp

lemma ru_eqs: "lok = lno \<Longrightarrow> ru G x y \<Longrightarrow> eqs G x y"
  by (simp add: lok_def lno_def)

lemma lw_apx: "apx x x' \<Longrightarrow> apx (lw f x) (lw f x')"
  and lw_eqs: "lv f \<Longrightarrow> eqs kK x x' \<Longrightarrow> eqs kK (lw f x) (lw f x')"
  and lw_eqs_ok: "lok \<Longrightarrow> lv f \<Longrightarrow> apx x x' \<Longrightarrow> eqs kK (lw f x) (lw f x')"
  and l3_cong: "(p \<Longrightarrow> ru kK x x') \<Longrightarrow> (p \<Longrightarrow> eqs kK y y') \<Longrightarrow> (p \<Longrightarrow> ru kK z z') \<Longrightarrow>
    l3 p x y z = l3 p x' y' z'"
  and l4_cong: "ru kK x x' \<Longrightarrow> l4 x = l4 x'"
  and lv_all: "lv f"
  and apx_ab: "apx la lb"
  and ru_cd: "ru kK lc ld"
  and ls_step: "ls = l3 (lok = lno) (lw (\<lambda>x. x) la) lc (lw (\<lambda>y. y) le)"
  and l3_step: "l3 p x y z = l4 x"
  and l4_step: "l4 (lw (\<lambda>x. x) la) = ls"
  and ls_step_one: "ls = l3 (lok = lno) (lw (\<lambda>x. x) la) lc (lw (\<lambda>x. x) le)"
  by (simp_all add: ld_defs apx_def ru_def)

lemma wrap_cong: "x = y \<Longrightarrow> wrap x = wrap y"
  by simp

bundle ld_heads = at_rel_cong [cong "eqs kK"] to_eq_cong [cong "eqs kK"]
  at_param_cong [cong "eqs gp1"] lq_cong [cong "eqs kK"]

ML \<open>
local
  open Extended_Cong_Test;
  val ctxt0 = include_bundles ["ld_heads"] \<^context>;
  val add_simps = Simplifier.add_simps;
  fun declare_in' text th ctxt = declare_in ctxt text th;

  (*the warnings of probe, which also checks the number of terms left*)
  fun probe_left name ctxt t expect left =
    let val (_, ws) = collect (fn () => probe name ctxt t (SOME expect) [eq_to "left_terms" left])
    in ws end;

  fun check_warning name expected ws =
    check_text (name ^ ": the warning") expected (cat_lines (distinct (op =) ws));
in

(* cycles at the position of a relation *)

val _ =
  ["at_rel la", "at_rel lb"] |> List.app (fn s =>
    let
      val ws =
        probe_left ("a cycle of rules of a relation, at " ^ s) (add_simps @{thms rel_ab rel_ba} ctxt0)
          (Syntax.read_term ctxt0 s) \<^term>\<open>at_rel la\<close> 1;
    in
      check_warning s
        "The simplifier leaves la as it is, since these rewrite steps lead back to it:\n\
        \  eqs kK la lb  (rule \"rel_ab\")\n\
        \  eqs kK lb la  (rule \"rel_ba\")" ws
    end);

val _ =
  let
    val (res, _) = collect (fn () =>
      run_conv Simplifier.asm_rewrite 2000 ctxt0
        \<^prop>\<open>eqs kK la lb \<Longrightarrow> eqs kK lb la \<Longrightarrow> pP (at_rel lb)\<close>);
  in
    check_text "a cycle of assumed relations"
      "\<lbrakk>eqs kK la lb; eqs kK lb la\<rbrakk> \<Longrightarrow> pP (at_rel la)" (result_text ctxt0 (#1 res))
  end;

(*the parameter of the rule's relation and that of the position have the same normal form; how
  often the parameters are normalized, each time leaving a term, is not fixed here*)
val _ =
  let
    val ((res, _, counts), _) = collect (fn () =>
      rewrite (add_simps @{thms param_12 param_21 rel_param} ctxt0) \<^term>\<open>at_param la\<close>);
  in
    check "a cycle in the parameter of a relation"
      (same_result (res, SOME \<^term>\<open>at_param lc\<close>) andalso counter counts "left_terms" > 0)
      (fn () => result_text ctxt0 res ^ ", " ^ counters_text ["left_terms"] counts)
  end;


(* the relation is part of what is compared *)

(*lb at eqs kK becomes at_eq lb; inside it, lb at \<equiv> is another step*)
val _ =
  probe_left "the same term at another relation" (add_simps @{thms rel_b_eq eq_bc_late} ctxt0)
    \<^term>\<open>at_rel lb\<close> \<^term>\<open>at_rel (at_eq lc)\<close> 0;


(* the mark of a term left, moved by a later step *)

(*left at \<equiv>: la \<rightarrow> lb \<rightarrow> la; at the relation lb has the rule rel_bc, tried before eq_ba_late*)
val _ =
  let val ctxt = add_simps @{thms eq_ab eq_ba_late rel_bc to_rel_step} ctxt0 in
    ignore (probe_left "at the relation" ctxt \<^term>\<open>at_rel la\<close> \<^term>\<open>at_rel lc\<close> 0);
    ignore (probe_left "left at \<equiv>" ctxt \<^term>\<open>at_eq lb\<close> \<^term>\<open>at_eq la\<close> 1);
    ignore (probe_left "left at \<equiv>, then moved to the relation" ctxt
      \<^term>\<open>to_rel la\<close> \<^term>\<open>at_rel lc\<close> 1)
  end;

(*left at the relation: ld \<rightarrow> le \<rightarrow> ld, before eq_df_late is tried; at \<equiv> that rule applies*)
val _ =
  let val ctxt = add_simps @{thms rel_de rel_ed eq_df_late to_eq_step} ctxt0 in
    ignore (probe_left "at \<equiv>" ctxt \<^term>\<open>at_eq ld\<close> \<^term>\<open>at_eq lf\<close> 0);
    ignore (probe_left "left at the relation" ctxt \<^term>\<open>at_rel ld\<close> \<^term>\<open>at_rel ld\<close> 1);
    ignore (probe_left "left at the relation, then moved to \<equiv>" ctxt
      \<^term>\<open>to_eq ld\<close> \<^term>\<open>at_eq lf\<close> 1)
  end;


(* a term that recurs inside its own result at a relation *)

val _ =
  let val ctxt = add_simps @{thms lr_rec} ctxt0 in
    check_text "recurring at a relation: the error"
      "The simplifier cannot simplify \"lr x\", since this rewrite step needs \"lr x\" simplified \
      \again:\n  eqs kK (lr x) (lq (lr x))  (rule \"lr_rec\")"
      (error_text (fn () => Simplifier.rewrite ctxt \<^cterm>\<open>at_rel (lr x)\<close>));
    probe "recurring at a relation, in a bounded run: the step limit" ctxt
      \<^term>\<open>at_rel (lr x)\<close> NONE [];
    check "recurring at a relation, under a bound on the visits: NONE"
      (is_none (Simp_Visits.limited 1000
        (fn ctxt' => Simplifier.rewrite ctxt' \<^cterm>\<open>at_rel (lr x)\<close>) ctxt))
      (K "a result")
  end;


(* a known corner: a term left in the call that proves the premise of an ordinary congruence rule *)

(*wrap la is simplified through wrap_cong, whose premise a call of its own proves; la is left there
  and comes back as simplified, so after wrap_rel only the relation's rules are tried on it.  A
  second call gives at_rel lc*)
val _ =
  let
    val ctxt =
      add_simps @{thms eq_ab eq_ba_late rel_bc wrap_rel} ctxt0 |> Simplifier.add_cong @{thm wrap_cong};
    fun run t = #1 (#1 (collect (fn () => rewrite ctxt t)));
  in
    check_text "left in a nested call" "at_rel la"
      (result_text ctxt (run \<^term>\<open>at_rel (wrap la)\<close>));
    check_text "left in a nested call: simplified again" "at_rel lc"
      (result_text ctxt (run \<^term>\<open>at_rel la\<close>))
  end;


(* a simproc that gave a rule since the earlier step: no loop *)

(*la \<rightarrow> lb \<rightarrow> la at eqs kK, the first step with a condition that a simproc proves once; the second time
  la has the rule rel_ac_late only.  A detection that ignored the simproc would stop there*)
val _ =
  ["none", "skip", "error"] |> List.app (fn value =>
    let
      val left = Unsynchronized.ref 1;
      val once =
        Simplifier.make_simproc \<^context>
         {name = "once", kind = Simplifier.Simproc, lhss = [\<^term>\<open>lok\<close>],
          proc = fn _ => fn _ => fn _ =>
            if ! left = 0 then NONE
            else (left := ! left - 1; SOME (@{thm lok} RS @{thm Eq_TrueI})),
          identifier = []};
      val ctxt =
        ctxt0
        |> Config.put Raw_Simplifier.simp_loop_detection value
        |> add_simps @{thms rel_ab_ok rel_ac_late rel_ba}
        |> Simplifier.add_proc once;
      val name = "a condition that a simproc proves once, at a relation, " ^ value;
      val ((res, steps, _), ws) = collect (fn () =>
        capture name (fn () => rewrite ctxt \<^term>\<open>at_rel la\<close>));
    in
      check_text name "at_rel lc" (result_text ctxt res);
      check_text (name ^ ": simproc used up, no warning") "true, 0"
        (Bool.toString (! left = 0) ^ ", " ^ string_of_int (length ws));
      check (name ^ ": the way through lb") (steps >= 4) (fn () => string_of_int steps ^ " steps")
    end);


(* a mark made under a premise: no loop *)

(*lh la \<rightarrow> lg (lok = lno) la la: the first la becomes lb, the second stays, since the premise lok = lno
  turns the condition lok of rel_ab_ok into lno.  lg_step gives lh la again, now with that la known
  to be simplified: in the second round no la becomes lb, and it ends*)
val _ =
  ["none", "skip", "error"] |> List.app (fn value =>
    let
      val ctxt =
        declare_in ctxt0 "cong \"eqs kK\"" @{thm lg_cong}
        |> Config.put Raw_Simplifier.simp_loop_detection value
        |> add_simps @{thms lok_late rel_ab_ok lh_step lg_step};
      val name = "a mark made under a premise ends the second round, " ^ value;
      val ((res, _, _), ws) = collect (fn () =>
        capture name (fn () => rewrite ctxt \<^term>\<open>lh la\<close>));
    in
      check_text name "lg (lok = lno) la la" (result_text ctxt res);
      check_text (name ^ ": no warning") "" (cat_lines ws)
    end);

(*without the blocking premise the rounds go on: the loop is found*)
val _ =
  let
    val ctxt =
      declare_in ctxt0 "cong \"eqs kK\"" @{thm lg_cong}
      |> Config.put Raw_Simplifier.simp_loop_detection "error"
      |> add_simps @{thms rel_ab lg_step}
      |> add_simps [@{lemma "lh x = lg lno x x" by (simp add: ld_defs)}];
  in
    check_text "the same without the blocking premise: LOOP" "LOOP"
      (Raw_Simplifier.catch_loop (fn () => (rewrite ctxt \<^term>\<open>lh la\<close>; "no loop")) (K "LOOP") ())
  end;


(* the call's cache has kept something new since the earlier step: no loop *)

(*lu \<rightarrow> l2 lt (lok = lno) (lm gp1 la) (eqs gp1 lc ld) \<rightarrow> l1 lt (lm gp2 la) \<rightarrow> l1 lt (lm gp2 lb) \<rightarrow> lu.  In the
  first round lm gp2 la rests on lok = lno, by which eqs gp1 is eqs gp2 there: under lt alone it is
  simplified again, and la becomes lb.  Later eqs gp1 lc ld gets the same answer by lt, and the
  second round is given that one: la is left, and it ends*)
val _ =
  let
    fun ctxt_with step value =
      ctxt0
      |> fold (fn th => fn c => declare_in c "cong \"eqs G\"" th) @{thms lm_cong}
      |> fold (fn th => fn c => declare_in c "cong \"eqs kK\"" th) @{thms lm_cong_ok l2_cong l1_cong}
      |> Config.put Raw_Simplifier.simp_loop_detection value
      |> add_simps (@{thms lok_late rel_ab l2_step l1_step param_no param_lt} @ [step]);
  in
    ["none", "skip", "error"] |> List.app (fn value =>
      let
        val ctxt = ctxt_with @{thm lu_step} value;
        val name = "an answer of the cache that ends the second round, " ^ value;
        val ((res, _, _), ws) = collect (fn () =>
          capture name (fn () => rewrite ctxt \<^term>\<open>lu\<close>));
      in
        check_text name "l1 lt (lm gp2 la)" (result_text ctxt res);
        check_text (name ^ ": no warning") "" (cat_lines ws)
      end);
    (*without the term that gets the second answer the rounds go on: the loop is found*)
    check_text "the same without the second answer: LOOP" "LOOP"
      (Raw_Simplifier.catch_loop
        (fn () => (rewrite (ctxt_with @{thm lu_step_alone} "error") \<^term>\<open>lu\<close>; "no loop"))
        (K "LOOP") ())
  end;

(*a choice: those at lw (\<lambda>x. x) la and at lw (\<lambda>y. y) le differ in the name of a bound variable only,
  so that each replaces the other in the cache.  The first is made before ru kK is found to entail
  eqs kK under lok = lno, and made again in the second round it rests on that: lw (\<lambda>x. x) la is
  simplified again without the premise, and la becomes lb*)
val _ =
  let
    fun ctxt_with step value =
      ctxt0
      |> fold (declare_in' "cong entailment") @{thms eqs_ru ru_eqs}
      |> fold (declare_in' "cong \"apx\"") @{thms lw_apx}
      |> fold (declare_in' "cong \"eqs kK\"") @{thms lw_eqs lw_eqs_ok}
      |> fold (declare_in' "cong \"ru kK\"") @{thms l3_cong l4_cong}
      |> Config.put Raw_Simplifier.simp_loop_detection value
      |> add_simps (@{thms lok_late lv_all apx_ab ru_cd l3_step l4_step} @ [step]);
  in
    ["none", "skip", "error"] |> List.app (fn value =>
      let
        val ctxt = ctxt_with @{thm ls_step} value;
        val name = "a choice made again that ends the second round, " ^ value;
        val ((res, _, _), ws) = collect (fn () =>
          capture name (fn () => rewrite ctxt \<^term>\<open>ls\<close>));
      in
        check name (same_result (res, SOME \<^term>\<open>l4 (lw (\<lambda>x. x) lb)\<close>))
          (fn () => result_text ctxt res);
        check_text (name ^ ": no warning") "" (cat_lines ws)
      end);
    (*with one name the choice is kept and the rounds go on: the loop is found*)
    check_text "the same with one name of the bound variables: LOOP" "LOOP"
      (Raw_Simplifier.catch_loop
        (fn () => (rewrite (ctxt_with @{thm ls_step_one} "error") \<^term>\<open>ls\<close>; "no loop"))
        (K "LOOP") ())
  end;


(* the exception LOOP *)

val _ =
  let
    val loop = Config.put Raw_Simplifier.simp_loop_detection "error";
    fun raises ctxt ct =
      Raw_Simplifier.catch_loop (fn () => (Simplifier.rewrite ctxt ct; "no loop")) (K "LOOP") ();
    val cycle = add_simps @{thms rel_ab rel_ba} ctxt0;
    val recur = add_simps @{thms lr_rec} ctxt0;
    val (texts, ws) = collect (fn () =>
      [raises (loop cycle) \<^cterm>\<open>at_rel la\<close>, raises (loop recur) \<^cterm>\<open>at_rel (lr x)\<close>,
       raises (loop cycle) \<^cterm>\<open>at_rel lc\<close>]);
  in
    check_text "LOOP at a relation" "LOOP, LOOP, no loop" (commas texts);
    check_text "LOOP: no warning" "" (cat_lines ws);
    (*nothing of a call that ended by LOOP stays*)
    ignore (probe_left "after LOOP" cycle \<^term>\<open>at_rel la\<close> \<^term>\<open>at_rel la\<close> 1)
  end;

(*a loop that only the comparison of the choices (extended_cong_compare_choices) meets, since it asks
  a condition that the choice does not need: the call itself goes on*)
val _ =
  let
    val ctxt =
      ctxt0
      |> fold (fn th => fn c => declare_in c "cong \"eqs kK\"" th) @{thms lh_cong_if lh_cong}
      |> Config.put Raw_Simplifier.simp_loop_detection "error"
      |> add_simps @{thms ln_12 ln_21};
  in
    check_text "a loop in the comparison of the choices" "lh la"
      (Raw_Simplifier.catch_loop
        (fn () => result_text ctxt (#1 (rewrite ctxt \<^term>\<open>lh la\<close>))) (K "LOOP") ())
  end;


(* a statement U t t gives no rule of the relation: without the detection both ends are reached *)

val _ =
  let
    val none = Config.put Raw_Simplifier.simp_loop_detection "none";
    val ctxt = none (add_simps @{thms rel_aa} ctxt0);
  in
    check "a [simp] statement U t t: no step" (#2 (rewrite ctxt \<^term>\<open>at_rel la\<close>) = 0)
      (K "steps made")
  end;

end
\<close>

end
