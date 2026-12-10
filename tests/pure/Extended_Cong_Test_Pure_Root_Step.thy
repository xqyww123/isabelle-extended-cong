(* A condition that no item of the slot accepts is proved by one rewrite at the root of its
   statement, then the safe solvers.  The statement is the argument of a judgment, else the
   proposition; Pure has no judgment, so it is the proposition.  Here the condition is cu G,
   with a unary predicate cu :: g \<Rightarrow> prop; with the prover switched off (no subgoaler), only the
   root step can prove it.  The same with TERM G, a condition of the shape of Pure.term.  Any
   failing check fails the build. *)

theory Extended_Cong_Test_Pure_Root_Step
  imports Extended_Cong_Test_Pure_Relations
begin

axiomatization cu :: "g \<Rightarrow> prop" and fc :: "g \<Rightarrow> i \<Rightarrow> i" and
  ft :: "g \<Rightarrow> i \<Rightarrow> i"
where
  fc_c: "PROP cu G \<Longrightarrow> PROP eqr x x' \<Longrightarrow> PROP eqr (fc G x) (fc G x')" and
  ft_c: "TERM G \<Longrightarrow> PROP eqr x x' \<Longrightarrow> PROP eqr (ft G x) (ft G x')" and
  e_cu: "PROP cu gH \<equiv> PROP cnd gK" and
  e_gH: "gH \<equiv> gK" and
  cu_K: "PROP cu gK"

lemma term_K: "TERM gK" by (tactic \<open>resolve_tac \<^context> [Drule.termI] 1\<close>)

declare cu_K [solver_fact] term_K [solver_fact]

bundle b_fc = fc_c [cong "eqr"] ft_c [cong "eqr"]
bundle b_e_cu = e_cu [simp]
bundle b_e_gH = e_gH [simp]

ML \<open>
local
  open Extended_Cong_Test;
  val ctxt0 = \<^context>;
  fun ctx bs = include_bundles ("atom_rules" :: "b_fc" :: bs) ctxt0;
  fun no_prover ctxt = Raw_Simplifier.set_subgoaler (K (K no_tac)) ctxt;
  fun probe name ctxt t expect =
    gen_probe {conv = Simplifier.rewrite, idempotent = false} name ctxt t expect NONE [];
in

(*with the prover: both conditions are proved, by the prover*)
val _ = probe "with the prover, cu gH \<equiv> cnd gK: proved" (ctx ["b_e_cu"])
  \<^prop>\<open>PROP eqr (fc gH a1) z\<close> (SOME \<^prop>\<open>PROP eqr (fc gH a2) z\<close>);
val _ = probe "with the prover, gH \<equiv> gK: proved" (ctx ["b_e_gH"])
  \<^prop>\<open>PROP eqr (fc gH a1) z\<close> (SOME \<^prop>\<open>PROP eqr (fc gH a2) z\<close>);

(*the root step alone: the rewrite at the root of the proposition cu gH*)
val _ = probe "root step, cu gH \<equiv> cnd gK: the proposition rewritten, proved"
  (no_prover (ctx ["b_e_cu"])) \<^prop>\<open>PROP eqr (fc gH a1) z\<close>
  (SOME \<^prop>\<open>PROP eqr (fc gH a2) z\<close>);
val _ = probe "root step, gH \<equiv> gK: no rewrite at the root of cu gH, not proved"
  (no_prover (ctx ["b_e_gH"])) \<^prop>\<open>PROP eqr (fc gH a1) z\<close>
  (SOME \<^prop>\<open>PROP eqr (fc gK a1) z\<close>);

(*TERM G: Pure.term is no judgment either; only TERM gK is a fact of the solvers*)
val _ = probe "with the prover, TERM gH, gH \<equiv> gK: proved" (ctx ["b_e_gH"])
  \<^prop>\<open>PROP eqr (ft gH a1) z\<close> (SOME \<^prop>\<open>PROP eqr (ft gH a2) z\<close>);
val _ =
  probe "root step, TERM gH, gH \<equiv> gK: no rewrite at the root of TERM gH, not proved"
  (no_prover (ctx ["b_e_gH"])) \<^prop>\<open>PROP eqr (ft gH a1) z\<close>
  (SOME \<^prop>\<open>PROP eqr (ft gK a1) z\<close>);

end
\<close>

end
