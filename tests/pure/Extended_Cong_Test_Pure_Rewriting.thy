(* Rewriting on Pure alone: registration, extended congruence rules, the choice of a rule,
   simp_tac.  Each check rewrites R t z, where the relation's own rule puts t at the position R.
   Any failing check fails the build. *)

theory Extended_Cong_Test_Pure_Rewriting
  imports Extended_Cong_Test_Pure_Relations
begin

section \<open>Heads and their congruence rules\<close>

consts
  f1 :: "i \<Rightarrow> i \<Rightarrow> i" f2 :: "i \<Rightarrow> i \<Rightarrow> i" f3 :: "g \<Rightarrow> i \<Rightarrow> i" f4 :: "i \<Rightarrow> i \<Rightarrow> i"
  f5 :: "i \<Rightarrow> i \<Rightarrow> i" f9 :: "i \<Rightarrow> i"
  sp :: "g \<Rightarrow> i \<Rightarrow> i \<Rightarrow> i" vv :: "i \<Rightarrow> i \<Rightarrow> i" fb :: "g \<Rightarrow> i \<Rightarrow> i \<Rightarrow> i"
  st :: "i \<Rightarrow> i \<Rightarrow> i" stc :: "g \<Rightarrow> i \<Rightarrow> i \<Rightarrow> i"

axiomatization where
  \<comment> \<open>premises at a relation\<close>
  f1_c: "PROP eqr x x' \<Longrightarrow> PROP eqr y y' \<Longrightarrow> PROP eqr (f1 x y) (f1 x' y')" and
  \<comment> \<open>a hypothesis (y frozen)\<close>
  f2_c: "(PROP hp y \<Longrightarrow> PROP eqr x x') \<Longrightarrow> PROP eqr (f2 x y) (f2 x' y)" and
  \<comment> \<open>a condition (G frozen)\<close>
  f3_c: "PROP cnd G \<Longrightarrow> PROP eqr x x' \<Longrightarrow> PROP eqr (f3 G x) (f3 G x')" and
  \<comment> \<open>a frozen argument y\<close>
  f4_c: "PROP eqr x x' \<Longrightarrow> PROP eqr (f4 x y) (f4 x' y)" and
  \<comment> \<open>an ordinary congruence rule\<close>
  f5_c: "x \<equiv> x' \<Longrightarrow> f5 x y \<equiv> f5 x' y" and
  \<comment> \<open>the choice: specific and general\<close>
  sp_g: "PROP eqr x x' \<Longrightarrow> PROP eqr (sp G x y) (sp G x' y)" and
  sp_s: "PROP eqr y y' \<Longrightarrow> PROP eqr (sp gK x y) (sp gK x y')" and
  \<comment> \<open>variants\<close>
  vv_1: "PROP eqr x x' \<Longrightarrow> PROP eqr (vv x y) (vv x' y)" and
  vv_2: "PROP eqr y y' \<Longrightarrow> PROP eqr (vv x y) (vv x y')" and
  \<comment> \<open>the fallback: the newest needs cnd G\<close>
  fb_1: "PROP eqr x x' \<Longrightarrow> PROP eqr (fb G x y) (fb G x' y)" and
  fb_2: "PROP cnd G \<Longrightarrow> PROP eqr y y' \<Longrightarrow> PROP eqr (fb G x y) (fb G x y')" and
  \<comment> \<open>strength: concluding rw (weaker) and eqr (stronger)\<close>
  st_w: "PROP rw x x' \<Longrightarrow> PROP rw (st x y) (st x' y)" and
  st_s: "PROP eqr y y' \<Longrightarrow> PROP eqr (st x y) (st x y')" and
  stc_w: "PROP cnd G \<Longrightarrow> PROP rw x x' \<Longrightarrow> PROP rw (stc G x y) (stc G x' y)" and
  stc_s: "PROP eqr y y' \<Longrightarrow> PROP eqr (stc G x y) (stc G x y')"

bundle b_f1 = f1_c [cong "eqr"]
bundle b_f1_del = f1_c [cong del "eqr"]
bundle b_f2 = f2_c [cong "eqr"]
bundle b_f3 = f3_c [cong "eqr"]
bundle b_f4 = f4_c [cong "eqr"]
bundle b_f5 = f5_c [cong]
bundle b_f5_del = f5_c [cong del]
bundle b_sp_gs = sp_g [cong "eqr"] sp_s [cong "eqr"]
bundle b_sp_sg = sp_s [cong "eqr"] sp_g [cong "eqr"]
bundle b_vv_12 = vv_1 [cong "eqr"] vv_2 [cong "eqr"]
bundle b_vv_21 = vv_2 [cong "eqr"] vv_1 [cong "eqr"]
bundle b_fb = fb_1 [cong "eqr"] fb_2 [cong "eqr"]
bundle b_st_ws = st_w [cong "rw"] st_s [cong "eqr"]
bundle b_st_sw = st_s [cong "eqr"] st_w [cong "rw"]
bundle b_stc = stc_w [cong "rw"] stc_s [cong "eqr"]


section \<open>Registration\<close>

ML \<open>
local
  open Extended_Cong_Test;
  val ctxt0 = \<^context>;
  fun ctx bs = include_bundles ("atom_rules" :: bs) ctxt0;
  fun probe name ctxt t expect conditions =
    gen_probe {conv = Simplifier.rewrite, idempotent = false} name ctxt t expect NONE conditions;
in

val _ = check "the relations are registered" (Cong_Entailment.has_relations ctxt0)
  (K "has_relations is false");
val _ =
  check "a statement of the subscripted relation is read"
    (case Cong_Entailment.read_statement ctxt0 \<^prop>\<open>PROP rs gK a1 a2\<close> of
      SOME (_, (l, r)) => l aconv \<^term>\<open>a1\<close> andalso r aconv \<^term>\<open>a2\<close>
    | NONE => false)
    (K "read_statement of rs gK a1 a2");
val _ = probe "a rewrite rule of eqr at eqr" (ctx []) \<^prop>\<open>PROP eqr a1 z\<close>
  (SOME \<^prop>\<open>PROP eqr a2 z\<close>) [];
val _ = probe "the subscript gK: its rule" (ctx []) \<^prop>\<open>PROP rs gK a7 z\<close>
  (SOME \<^prop>\<open>PROP rs gK a8 z\<close>) [];
val _ = probe "the subscript gH: not gK's rule" (ctx []) \<^prop>\<open>PROP rs gH a7 z\<close>
  (SOME \<^prop>\<open>PROP rs gH a7 z\<close>) [];
val _ = probe "the subscript gH: the rule for any subscript" (ctx []) \<^prop>\<open>PROP rs gH b7 z\<close>
  (SOME \<^prop>\<open>PROP rs gH b8 z\<close>) [];
val _ = probe "entailment: eqr's rule at rw" (ctx []) \<^prop>\<open>PROP rw a1 z\<close>
  (SOME \<^prop>\<open>PROP rw a2 z\<close>) [];
val _ = probe "entailment: rw's rule not at eqr" (ctx []) \<^prop>\<open>PROP eqr a5 z\<close>
  (SOME \<^prop>\<open>PROP eqr a5 z\<close>) [];
val _ = probe "a \<equiv> rule at a relation position" (ctx []) \<^prop>\<open>PROP eqr a9 z\<close>
  (SOME \<^prop>\<open>PROP eqr b4 z\<close>) [];

end
\<close>


section \<open>Extended congruence rules\<close>

ML \<open>
local
  open Extended_Cong_Test;
  val ctxt0 = \<^context>;
  fun ctx bs = include_bundles ("atom_rules" :: bs) ctxt0;
  fun probe name ctxt t expect conditions =
    gen_probe {conv = Simplifier.rewrite, idempotent = false} name ctxt t expect NONE conditions;
in

val _ = probe "premises at eqr" (ctx ["b_f1"]) \<^prop>\<open>PROP eqr (f1 a1 b1) z\<close>
  (SOME \<^prop>\<open>PROP eqr (f1 a2 b2) z\<close>) [];
val _ = probe "without the rule: the existing descent at \<equiv>" (ctx [])
  \<^prop>\<open>PROP eqr (f1 a1 b5) z\<close> (SOME \<^prop>\<open>PROP eqr (f1 a1 b6) z\<close>) [];
val _ = probe "a hypothesis assumed: the conditional rule" (ctx ["b_f2"])
  \<^prop>\<open>PROP eqr (f2 a3 b3) z\<close> (SOME \<^prop>\<open>PROP eqr (f2 a4 b3) z\<close>) [];
val _ = probe "another hypothesis: not the conditional rule" (ctx ["b_f2"])
  \<^prop>\<open>PROP eqr (f2 a3 b4) z\<close> (SOME \<^prop>\<open>PROP eqr (f2 a3 b4) z\<close>) [];
val _ = probe "a condition proved" (ctx ["b_f3"]) \<^prop>\<open>PROP eqr (f3 gK a1) z\<close>
  (SOME \<^prop>\<open>PROP eqr (f3 gK a2) z\<close>) [eq_to "condition_failures" 0];
val _ = probe "a condition not proved: the existing descent" (ctx ["b_f3"])
  \<^prop>\<open>PROP eqr (f3 gH a1) z\<close> (SOME \<^prop>\<open>PROP eqr (f3 gH a1) z\<close>)
  [eq_to "condition_failures" 1];
val _ = probe "a frozen argument is not rewritten" (ctx ["b_f4"])
  \<^prop>\<open>PROP eqr (f4 a1 b5) z\<close> (SOME \<^prop>\<open>PROP eqr (f4 a2 b5) z\<close>) [];
val _ = probe "[cong] on an ordinary rule" (ctx ["b_f5"]) \<^term>\<open>f5 b5 b5\<close>
  (SOME \<^term>\<open>f5 b6 b5\<close>) [];
val _ = probe "[cong del] on an ordinary rule" (ctx ["b_f5", "b_f5_del"]) \<^term>\<open>f5 b5 b5\<close>
  (SOME \<^term>\<open>f5 b6 b6\<close>) [];
val _ = probe "[cong del] on an extended rule" (ctx ["b_f1", "b_f1_del"])
  \<^prop>\<open>PROP eqr (f1 a1 b5) z\<close> (SOME \<^prop>\<open>PROP eqr (f1 a1 b6) z\<close>) [];

end
\<close>


section \<open>The choice\<close>

ML \<open>
local
  open Extended_Cong_Test;
  val ctxt0 = \<^context>;
  fun ctx bs = include_bundles ("atom_rules" :: bs) ctxt0;
  fun probe name ctxt t expect conditions =
    gen_probe {conv = Simplifier.rewrite, idempotent = false} name ctxt t expect NONE conditions;
in

val _ = probe "general, specific at gK: specific" (ctx ["b_sp_gs"])
  \<^prop>\<open>PROP eqr (sp gK a1 b1) z\<close> (SOME \<^prop>\<open>PROP eqr (sp gK a1 b2) z\<close>) [];
val _ = probe "specific, general at gK: specific" (ctx ["b_sp_sg"])
  \<^prop>\<open>PROP eqr (sp gK a1 b1) z\<close> (SOME \<^prop>\<open>PROP eqr (sp gK a1 b2) z\<close>) [];
val _ = probe "general, specific at gH: general" (ctx ["b_sp_gs"])
  \<^prop>\<open>PROP eqr (sp gH a1 b1) z\<close> (SOME \<^prop>\<open>PROP eqr (sp gH a2 b1) z\<close>) [];
val _ = probe "variants 1, 2: 2" (ctx ["b_vv_12"]) \<^prop>\<open>PROP eqr (vv a1 b1) z\<close>
  (SOME \<^prop>\<open>PROP eqr (vv a1 b2) z\<close>) [];
val _ = probe "variants 2, 1: 1" (ctx ["b_vv_21"]) \<^prop>\<open>PROP eqr (vv a1 b1) z\<close>
  (SOME \<^prop>\<open>PROP eqr (vv a2 b1) z\<close>) [];
val _ = probe "the newest's condition holds: the newest" (ctx ["b_fb"])
  \<^prop>\<open>PROP eqr (fb gK a1 b1) z\<close> (SOME \<^prop>\<open>PROP eqr (fb gK a1 b2) z\<close>) [];
val _ = probe "the newest's condition fails: the fallback" (ctx ["b_fb"])
  \<^prop>\<open>PROP eqr (fb gH a1 b1) z\<close> (SOME \<^prop>\<open>PROP eqr (fb gH a2 b1) z\<close>)
  [eq_to "condition_failures" 1];
val _ = probe "strength at rw: the rule concluding rw" (ctx ["b_st_ws"])
  \<^prop>\<open>PROP rw (st a5 b1) z\<close> (SOME \<^prop>\<open>PROP rw (st a6 b1) z\<close>) [];
val _ = probe "strength at rw, other order: the rule concluding rw" (ctx ["b_st_sw"])
  \<^prop>\<open>PROP rw (st a5 b1) z\<close> (SOME \<^prop>\<open>PROP rw (st a6 b1) z\<close>) [];
val _ = probe "strength at eqr: only the rule concluding eqr" (ctx ["b_st_ws"])
  \<^prop>\<open>PROP eqr (st a5 b1) z\<close> (SOME \<^prop>\<open>PROP eqr (st a5 b2) z\<close>) [];
val _ = probe "strength at rw, the weak rule's condition fails: the strong rule"
  (ctx ["b_stc"]) \<^prop>\<open>PROP rw (stc gH a5 b1) z\<close>
  (SOME \<^prop>\<open>PROP rw (stc gH a5 b2) z\<close>) [];
val _ = probe "strength at rw, the weak rule's condition holds: the weak rule"
  (ctx ["b_stc"]) \<^prop>\<open>PROP rw (stc gK a5 b1) z\<close>
  (SOME \<^prop>\<open>PROP rw (stc gK a6 b1) z\<close>) [];

end
\<close>


section \<open>simp_tac with an explicit simpset; a node where no rule applies\<close>

ML \<open>
local
  open Extended_Cong_Test;
  val ctxt0 = \<^context>;
  val ss_ctxt = Raw_Simplifier.clear_simpset ctxt0 |> include_bundles ["atom_rules", "b_f1"];
  fun proves ctxt goal tac =
    is_some (try (Goal.prove_internal ctxt [] (Thm.cterm_of ctxt goal)) (fn _ => tac ctxt 1));
in

val _ =
  check "simp_tac, explicit simpset: both sides to one term, then reflexivity"
    (proves ss_ctxt \<^prop>\<open>PROP eqr (f1 a1 b1) (f1 a2 b2)\<close> Simplifier.simp_tac)
    (K "not proved");
val _ =
  check "simp_tac, explicit simpset: a goal that does not hold is not proved"
    (not (proves ss_ctxt \<^prop>\<open>PROP eqr (f1 a1 b1) (f1 a2 b5)\<close> Simplifier.simp_tac))
    (K "proved");
val _ =
  check "asm_full_simp_tac: a step under a hypothesis of the goal"
    (proves ss_ctxt \<^prop>\<open>PROP hp b3 \<Longrightarrow> PROP eqr a3 a4\<close> Simplifier.asm_full_simp_tac)
    (K "not proved");
val _ =
  check "asm_full_simp_tac: no step without the hypothesis"
    (not (proves ss_ctxt \<^prop>\<open>PROP eqr a3 a4\<close> Simplifier.asm_full_simp_tac))
    (K "proved");
val _ =
  gen_probe {conv = Simplifier.rewrite, idempotent = false}
    "a reflexive statement stays: Pure has no True for (R x x) \<equiv> True"
    (include_bundles ["atom_rules"] ctxt0)
    \<^prop>\<open>PROP eqr a1 a2\<close> (SOME \<^prop>\<open>PROP eqr a2 a2\<close>) NONE [];
val _ =
  let
    val t = \<^prop>\<open>PROP eqr (f9 a1) z\<close>;
    val (res, steps, _) = rewrite (include_bundles ["atom_rules"] ctxt0) t;
  in
    check "a node where no rule applies: unchanged, no step"
      (res = SOME t andalso steps = 0)
      (fn () => "result " ^ result_text ctxt0 res ^ ", simp steps " ^ string_of_int steps)
  end;

end
\<close>

end
