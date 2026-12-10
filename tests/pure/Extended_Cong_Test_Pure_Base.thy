(* The base of the tests on Pure alone: the checks, the debug comparison of choices, two types,
   and a subgoaler and solvers for a simplifier without an object logic. *)

theory Extended_Cong_Test_Pure_Base
  imports Pure
begin

ML_file \<open>../extended_cong_test.ML\<close>

text \<open>Every choice of an extended congruence rule is also made with every answer asked, and the
  two are compared; every node's finish is checked.\<close>

setup \<open>Config.put_global Raw_Simplifier.extended_cong_compare_choices true\<close>

typedecl i
typedecl g

text \<open>Pure gives no subgoaler and no solver: here the subgoaler is \<open>asm_full_simp_tac\<close>, and both
  solvers resolve with reflexivity, the premises and the facts \<open>solver_fact\<close>.\<close>

named_theorems solver_fact "facts that the solvers of the tests use"

setup \<open>
  let
    fun facts_tac ctxt =
      resolve_tac ctxt
        (Drule.reflexive_thm :: Named_Theorems.get ctxt \<^named_theorems>\<open>solver_fact\<close> @
          Raw_Simplifier.prems_of ctxt);
    val solver = Raw_Simplifier.mk_solver "solver facts" facts_tac;
  in
    Simplifier.map_theory_simpset
      (Raw_Simplifier.set_subgoaler Simplifier.asm_full_simp_tac
        #> Raw_Simplifier.add_unsafe_solver solver
        #> Raw_Simplifier.add_safe_solver solver)
  end
\<close>

end
