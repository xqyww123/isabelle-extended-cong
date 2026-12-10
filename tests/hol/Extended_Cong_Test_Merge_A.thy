(* A parent that declares the variant pt_1, registers the relation ma, and adds the items a and
   shared to the slot. *)

theory Extended_Cong_Test_Merge_A
  imports Extended_Cong_Test_Variants
begin

declare pt_1 [cong "eqs kK"]

definition ma :: "int \<Rightarrow> int \<Rightarrow> bool" where "ma x y \<longleftrightarrow> x mod 2 = y mod 2"

lemma ma_refl: "ma x x" and ma_trans [trans]: "ma x y \<Longrightarrow> ma y z \<Longrightarrow> ma x z"
  and ma_cong: "ma x x' \<Longrightarrow> ma y y' \<Longrightarrow> ma x y = ma x' y'"
  and ma_a: "ma (atm 41) (atm 42)"
  by (simp_all add: ma_def atm_def)

declare ma_refl [cong "ma"] ma_cong [cong "ma"]

setup \<open>
  Simplifier.map_theory_simpset
    (Raw_Simplifier.add_condition_solver
      ("merge_a", {priority = 1, accepts = fn _ => fn _ => false, solve = NONE}) #>
     Raw_Simplifier.add_condition_solver
      ("merge_shared", {priority = 1, accepts = fn _ => fn _ => false, solve = NONE}))
\<close>

end
