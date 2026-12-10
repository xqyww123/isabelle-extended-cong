(* Relations of type i \<Rightarrow> i \<Rightarrow> prop on Pure alone (one with a subscript of type g), their
   registration, a condition accepted by an item of the slot, atoms and their rewrite rules. *)

theory Extended_Cong_Test_Pure_Relations
  imports Extended_Cong_Test_Pure_Base
begin

section \<open>Relations: reflexivity [cong "R"], transitivity [trans], entailment\<close>

axiomatization
  eqr :: "i \<Rightarrow> i \<Rightarrow> prop" and   \<comment> \<open>without parameter\<close>
  rw :: "i \<Rightarrow> i \<Rightarrow> prop" and    \<comment> \<open>weaker: eqr entails rw\<close>
  rs :: "g \<Rightarrow> i \<Rightarrow> i \<Rightarrow> prop" and   \<comment> \<open>with a subscript\<close>
  gK :: g and gH :: g
where
  eqr_refl: "PROP eqr x x" and eqr_trans: "PROP eqr x y \<Longrightarrow> PROP eqr y z \<Longrightarrow> PROP eqr x z" and
  rw_refl: "PROP rw x x" and rw_trans: "PROP rw x y \<Longrightarrow> PROP rw y z \<Longrightarrow> PROP rw x z" and
  rs_refl: "PROP rs G x x" and
  rs_trans: "PROP rs G x y \<Longrightarrow> PROP rs G y z \<Longrightarrow> PROP rs G x z" and
  eqr_rw: "PROP eqr x y \<Longrightarrow> PROP rw x y" and
  eqr_cong: "PROP eqr x x' \<Longrightarrow> PROP eqr y y' \<Longrightarrow> (PROP eqr x y \<equiv> PROP eqr x' y')" and
  rw_cong: "PROP rw x x' \<Longrightarrow> PROP rw y y' \<Longrightarrow> (PROP rw x y \<equiv> PROP rw x' y')" and
  rs_cong: "G \<equiv> G' \<Longrightarrow> PROP rs G x x' \<Longrightarrow> PROP rs G y y' \<Longrightarrow> (PROP rs G x y \<equiv> PROP rs G' x' y')"

declare eqr_trans [trans] rw_trans [trans] rs_trans [trans]
declare eqr_refl [cong "eqr"] rw_refl [cong "rw"] rs_refl [cong "rs G"]
declare eqr_rw [cong entailment]

text \<open>Each relation's own congruence rule: a goal \<open>R t z\<close> puts \<open>t\<close> at the position \<open>R\<close>. Its
  conclusion is \<open>\<equiv>\<close>, so the attribute names the relation of its rewritings.\<close>

declare eqr_cong [cong "eqr"] rw_cong [cong "rw"] rs_cong [cong "rs G"]


section \<open>Conditions and hypotheses\<close>

text \<open>\<open>cnd G\<close> is a condition that an item of the slot accepts and leaves to the prover;
  \<open>cnd gK\<close> holds, \<open>cnd gH\<close> is not provable. \<open>hp x\<close> is a hypothesis of rewritings.\<close>

axiomatization cnd :: "g \<Rightarrow> prop" and hp :: "i \<Rightarrow> prop" where cnd_K: "PROP cnd gK"

declare cnd_K [solver_fact]

setup \<open>
  Simplifier.map_theory_simpset
    (Raw_Simplifier.add_condition_solver ("Extended_Cong_Test_Pure_Relations.cnd",
      {priority = 0,
       accepts = fn _ => fn t =>
        (case t of Const (\<^const_name>\<open>cnd\<close>, _) $ _ => true | _ => false),
       solve = NONE}))
\<close>


section \<open>Atoms and their rewrite rules\<close>

consts
  a1 :: i a2 :: i a3 :: i a4 :: i a5 :: i a6 :: i a7 :: i a8 :: i a9 :: i
  b1 :: i b2 :: i b3 :: i b4 :: i b5 :: i b6 :: i b7 :: i b8 :: i z :: i

text \<open>Rewrite rules of relations, declared [simp] in a bundle: \<open>a1 \<leadsto> a2\<close> and \<open>b1 \<leadsto> b2\<close> at
  eqr; \<open>a3 \<leadsto> a4\<close> at eqr only under the hypothesis \<open>hp b3\<close>; \<open>a5 \<leadsto> a6\<close> at rw;
  \<open>a7 \<leadsto> a8\<close> at rs with the subscript gK, \<open>b7 \<leadsto> b8\<close> at rs with any subscript; rules of
  \<open>\<equiv>\<close>: \<open>b5 \<equiv> b6\<close> and \<open>a9 \<equiv> b4\<close>.\<close>

axiomatization where
  r_a1: "PROP eqr a1 a2" and r_b1: "PROP eqr b1 b2" and
  r_a3: "PROP hp b3 \<Longrightarrow> PROP eqr a3 a4" and
  r_a5: "PROP rw a5 a6" and
  r_a7: "PROP rs gK a7 a8" and r_b7: "PROP rs G b7 b8" and
  e_b5: "b5 \<equiv> b6" and e_a9: "a9 \<equiv> b4"

bundle atom_rules = r_a1 [simp] r_b1 [simp] r_a3 [simp] r_a5 [simp] r_a7 [simp] r_b7 [simp]
  e_b5 [simp] e_a9 [simp]

end
