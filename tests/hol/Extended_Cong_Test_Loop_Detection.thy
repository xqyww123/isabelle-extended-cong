(* The loop detection (option simp_loop_detection) with extended congruence rules: cycles at the
   position of a relation and in the parameter of a relation, the relation as part of what is
   compared, the mark of a term left when a later step moves it between a position of \<equiv> and one of
   a relation, a term that recurs inside its own result at a relation, and the known corner of a
   term left in a nested call.  The detection on
   Isabelle's own simplifier is tested with generic_mksimps (Loop_Detection_Test).  Any failing
   check fails the build. *)

theory Extended_Cong_Test_Loop_Detection
  imports Extended_Cong_Test_Relations
begin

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

lemmas ld_defs = la_def lb_def lc_def ld_def le_def lf_def gp1_def gp2_def at_rel_def at_param_def
  at_eq_def to_rel_def to_eq_def wrap_def lr_def lq_def eqs_def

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
  by (simp_all add: ld_defs)

lemma wrap_cong: "x = y \<Longrightarrow> wrap x = wrap y"
  by simp

bundle ld_heads = at_rel_cong [cong "eqs kK"] to_eq_cong [cong "eqs kK"]
  at_param_cong [cong "eqs gp1"] lq_cong [cong "eqs kK"]

ML \<open>
local
  open Extended_Cong_Test;
  val ctxt0 = include_bundles ["ld_heads"] \<^context>;
  val add_simps = Simplifier.add_simps;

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
      \<^term>\<open>at_rel (lr x)\<close> NONE []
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

end
\<close>

end
