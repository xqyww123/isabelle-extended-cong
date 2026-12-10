(* The base of the tests on HOL: the checks and the debug comparison of choices.  No relation is
   registered here: the theories that need a context without relations import only this one. *)

theory Extended_Cong_Test_Base
  imports Main
begin

ML_file \<open>../extended_cong_test.ML\<close>

text \<open>Every choice of an extended congruence rule is also made with every answer asked, and the
  two are compared; every node's finish is checked.\<close>

setup \<open>Config.put_global Raw_Simplifier.extended_cong_compare_choices true\<close>

ML \<open>
structure Extended_Cong_Test_HOL =
struct

(*propositions assumed as simp rules*)
fun assume_props props ctxt =
  Simplifier.add_simps (map (Thm.assume o Thm.cterm_of ctxt o HOLogic.mk_Trueprop) props) ctxt;

(*the relation R :: 'a \<Rightarrow> 'a \<Rightarrow> bool as the engine keeps it: \<lambda>x y. Trueprop (R x y)*)
fun relation R =
  let val T = Term.domain_type (Term.fastype_of R)
  in Abs ("x", T, Abs ("y", T, HOLogic.mk_Trueprop (R $ Bound 1 $ Bound 0))) end;

(*conds \<Longrightarrow> P  as  conds \<Longrightarrow> P \<equiv> True*)
fun eq_True t =
  Logic.list_implies (Logic.strip_imp_prems t,
    Logic.mk_equals (HOLogic.dest_Trueprop (Logic.strip_imp_concl t), \<^Const>\<open>True\<close>));

(*the relation rule of a statement and its \<equiv> True rule*)
fun both t = [("relation_simps", t), ("simps", eq_True t)];

end
\<close>

end
