(* A minimal object logic on Pure, set up as FOL sets up its equality: a judgment Tr, an object
   equality with eq_reflection, atomize_eq as a defn rule (so that Local_Defs.meta_rewrite reads
   x \<doteq> y as x \<equiv> y), and the simpset's mk_cong.  A relation instantiated by \<doteq> becomes the
   constant eq, not Pure.eq, as a relation instantiated by = in HOL. *)

theory Extended_Cong_Test_Pure_Logic
  imports Extended_Cong_Test_Pure_Base
begin

typedecl o

judgment Tr :: "o \<Rightarrow> prop"  ("(_)" 5)

axiomatization eq :: "'a \<Rightarrow> 'a \<Rightarrow> o"  (infixl "\<doteq>" 50)
  where refl: "a \<doteq> a"
    and eq_reflection: "a \<doteq> b \<Longrightarrow> a \<equiv> b"

lemma atomize_eq: "(x \<equiv> y) \<equiv> Tr (x \<doteq> y)"
proof (rule equal_intr_rule)
  assume "x \<equiv> y"
  show "x \<doteq> y" unfolding \<open>x \<equiv> y\<close> by (rule refl)
next
  assume "x \<doteq> y"
  then show "x \<equiv> y" by (rule eq_reflection)
qed

lemmas [symmetric, defn] = atomize_eq

setup \<open>
  Simplifier.map_theory_simpset
    (Raw_Simplifier.set_mkcong (fn ctxt =>
      Drule.zero_var_indexes o Raw_Simplifier.rewrite_rule ctxt @{thms atomize_eq [symmetric]}))
\<close>

text \<open>The method eqt: unfold the facts eqt_unfold, then in each goal rewrite by its premises
  \<open>a \<doteq> b\<close> (as \<open>a \<equiv> b\<close>) and close it by refl.\<close>

named_theorems eqt_unfold

ML \<open>
fun eqt_tac ctxt =
  Raw_Simplifier.rewrite_goals_tac ctxt (Named_Theorems.get ctxt \<^named_theorems>\<open>eqt_unfold\<close>)
  THEN ALLGOALS (fn i =>
    Subgoal.FOCUS (fn {context = ctxt', prems, ...} =>
      Raw_Simplifier.rewrite_goals_tac ctxt' (map (fn p => p RS @{thm eq_reflection}) prems)
      THEN resolve_tac ctxt' @{thms refl} 1) ctxt i)
\<close>

method_setup eqt = \<open>Scan.succeed (SIMPLE_METHOD o eqt_tac)\<close>

consts k0 :: i

text \<open>The heads of the interpretation that instantiates eqs by \<open>\<lambda>_. (\<doteq>)\<close> and of the one that
  instantiates it by req.\<close>

definition gm :: "g \<Rightarrow> i \<Rightarrow> i \<Rightarrow> i" where "gm G x y \<equiv> x"
definition gp :: "g \<Rightarrow> i \<Rightarrow> o" where "gp G x \<equiv> x \<doteq> k0"
definition gq :: "g \<Rightarrow> i \<Rightarrow> o" where "gq G x \<equiv> k0 \<doteq> x"
definition gh :: "i \<Rightarrow> i \<Rightarrow> i" where "gh x y \<equiv> y"

definition req :: "g \<Rightarrow> i \<Rightarrow> i \<Rightarrow> o" where "req G x y \<equiv> x \<doteq> y"
definition rm :: "g \<Rightarrow> i \<Rightarrow> i \<Rightarrow> i" where "rm G x y \<equiv> y"
definition rp :: "g \<Rightarrow> i \<Rightarrow> o" where "rp G x \<equiv> x \<doteq> x"
definition rq :: "g \<Rightarrow> i \<Rightarrow> o" where "rq G x \<equiv> k0 \<doteq> k0"
definition rh :: "i \<Rightarrow> i \<Rightarrow> i" where "rh x y \<equiv> x"

declare req_def [eqt_unfold]

end
