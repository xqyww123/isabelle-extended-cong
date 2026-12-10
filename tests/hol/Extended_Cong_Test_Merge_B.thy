(* A parent that declares the variant pt_2, registers the relation mb, and adds the items b and
   shared to the slot. *)

theory Extended_Cong_Test_Merge_B
  imports Extended_Cong_Test_Variants
begin

declare pt_2 [cong "eqs kK"]

definition mb :: "int \<Rightarrow> int \<Rightarrow> bool" where "mb x y \<longleftrightarrow> x mod 3 = y mod 3"

lemma mb_refl: "mb x x" and mb_trans [trans]: "mb x y \<Longrightarrow> mb y z \<Longrightarrow> mb x z"
  and mb_cong: "mb x x' \<Longrightarrow> mb y y' \<Longrightarrow> mb x y = mb x' y'"
  and mb_a: "mb (atm 43) (atm 44)"
  by (simp_all add: mb_def atm_def)

declare mb_refl [cong "mb"] mb_cong [cong "mb"]

setup \<open>
  Simplifier.map_theory_simpset
    (Raw_Simplifier.add_condition_solver
      ("merge_b", {priority = 2, accepts = fn _ => fn _ => false, solve = NONE}) #>
     Raw_Simplifier.add_condition_solver
      ("merge_shared", {priority = 2, accepts = fn _ => fn _ => false, solve = NONE}))
\<close>

end
