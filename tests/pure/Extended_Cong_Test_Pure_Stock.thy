(* A simpset without registered relations and without extended rules: the results and the
   numbers of simplifier steps are those of Isabelle2026 without the feature, recorded here.
   Any failing check fails the build. *)

theory Extended_Cong_Test_Pure_Stock
  imports Extended_Cong_Test_Pure_Base
begin

consts k0 :: i  k1 :: i  k2 :: i  k3 :: i

axiomatization
  pl :: "i \<Rightarrow> i \<Rightarrow> i" and nn :: "i \<Rightarrow> i" and ok :: "i \<Rightarrow> prop" and
  wk :: "i \<Rightarrow> i \<Rightarrow> i"
where
  pl_k0: "pl k0 x \<equiv> x" and
  pl_comm: "pl x y \<equiv> pl y x" and
  nn_nn: "PROP ok x \<Longrightarrow> nn (nn x) \<equiv> x" and
  ok_k1: "PROP ok k1" and
  k2_k3: "k2 \<equiv> k3" and
  wk_cong: "x \<equiv> x' \<Longrightarrow> wk x y \<equiv> wk x' y"

declare ok_k1 [solver_fact]

ML \<open>
local
  open Extended_Cong_Test;
  val ctxt =
    \<^context> |> Simplifier.add_simps @{thms pl_k0 pl_comm nn_nn k2_k3}
    |> Simplifier.add_cong @{thm wk_cong};
  (*the term, and the result and the steps of Isabelle2026 without the feature*)
  val cases =
   [("permutative and unit", \<^term>\<open>pl k2 (pl k0 k1)\<close>, "pl k1 k3", 3),
    ("conditional, condition proved", \<^term>\<open>nn (nn k1)\<close>, "k1", 1),
    ("conditional, condition not proved", \<^term>\<open>nn (nn k2)\<close>, "nn (nn k3)", 1),
    ("ordinary cong rule freezes an argument", \<^term>\<open>wk k2 k2\<close>, "wk k3 k2", 2),
    ("beta", \<^term>\<open>(\<lambda>x. pl x k0) k2\<close>, "k3", 3),
    ("a proposition", \<^term>\<open>PROP ok (pl k0 k2) \<Longrightarrow> PROP ok (nn (nn k1))\<close>,
      "ok (pl k0 k2) \<Longrightarrow> ok k1", 1),
    ("nothing applies", \<^term>\<open>wk k0 k1\<close>, "wk k0 k1", 0)];
in
  val _ =
    check "no relation and no extended rule in the simpset"
      (not (Cong_Entailment.has_relations ctxt) andalso
        null (#extended_congs (Raw_Simplifier.dest_extended (simpset_of ctxt))))
      (K "a relation or an extended rule");
  val _ =
    cases |> List.app (fn (name, t, result, steps) =>
      let val (res, n, _) = run_conv Simplifier.rewrite 100000 ctxt t in
        check_text ("as without the feature: " ^ name)
          (result ^ ", steps " ^ string_of_int steps)
          (result_text ctxt res ^ ", steps " ^ string_of_int n)
      end);
end
\<close>

end
