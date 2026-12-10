(* Symmetry rules, simp flip: and turned assumptions on Pure alone: rq has a symmetry rule, rn has
   none; a statement of a relation has no \<equiv> True rule here.  Any failing check fails the build. *)

theory Extended_Cong_Test_Pure_Symmetry
  imports Extended_Cong_Test_Pure_Base
begin

consts k0 :: i k1 :: i k2 :: i

axiomatization
  rq :: "i \<Rightarrow> i \<Rightarrow> prop" and rn :: "i \<Rightarrow> i \<Rightarrow> prop" and fq :: "i \<Rightarrow> i" and gq :: "i \<Rightarrow> i"
where
  rq_refl: "PROP rq x x" and rq_trans: "PROP rq x y \<Longrightarrow> PROP rq y z \<Longrightarrow> PROP rq x z" and
  rq_sym: "PROP rq x y \<Longrightarrow> PROP rq y x" and
  rq_cong: "PROP rq x x' \<Longrightarrow> PROP rq y y' \<Longrightarrow> (PROP rq x y \<equiv> PROP rq x' y')" and
  fq_gq: "PROP rq (fq x) (gq x)" and
  rn_refl: "PROP rn x x" and rn_trans: "PROP rn x y \<Longrightarrow> PROP rn y z \<Longrightarrow> PROP rn x z" and
  rn_cong: "PROP rn x x' \<Longrightarrow> PROP rn y y' \<Longrightarrow> (PROP rn x y \<equiv> PROP rn x' y')" and
  fq_gq_n: "PROP rn (fq x) (gq x)"

declare rq_trans [trans] rn_trans [trans]
declare rq_sym [sym]
declare rq_refl [cong "rq"] rn_refl [cong "rn"]
declare rq_cong [cong "rq"] rn_cong [cong "rn"]

ML \<open>
local
  open Extended_Cong_Test;
  val ctxt0 = \<^context>;
  val cs = [\<^const_name>\<open>fq\<close>];
  val rewrites = check_rewrite;
  val c = flip @{thm fq_gq} (add_simps [@{thm fq_gq}] ctxt0);
in

val _ = check_rules "the rule added: the relation rule alone" (add_simps [@{thm fq_gq}] ctxt0) cs
  [("relation_simps", schematic ctxt0 "PROP rq (fq x) (gq x)")];
val _ = check_rules "flipped: the relation rule turned round, no other rule" c cs
  [("relation_simps", schematic ctxt0 "PROP rq (gq x) (fq x)")];
val _ = rewrites "the new direction rewrites" Simplifier.rewrite 2000 c "PROP rq (gq k1) k2"
  (SOME "PROP rq (fq k1) k2");
val _ = rewrites "the old direction does not" Simplifier.rewrite 2000 c "PROP rq (fq k1) k2"
  (SOME "PROP rq (fq k1) k2");
val _ = check_text "the text for a relation without a symmetry rule"
  "This rule of the relation rn cannot be flipped, since the relation was registered without a \
  \symmetry rule: declare the symmetry rule with [sym], then register the relation again:\n\
  \rn (fq x) (gq x)"
  (error_text (fn () => flip @{thm fq_gq_n} ctxt0));
val _ = rewrites "an assumption with a constant on the left: turned"
  Simplifier.asm_full_rewrite 2000 ctxt0 "PROP rq k0 (gq k1) \<Longrightarrow> PROP rq (gq k1) k2"
  (SOME "PROP rq k0 (gq k1) \<Longrightarrow> PROP rq k0 k2");
val _ = rewrites "the same for a relation without a symmetry rule: not turned"
  Simplifier.asm_full_rewrite 2000 ctxt0 "PROP rn k0 (gq k1) \<Longrightarrow> PROP rn (gq k1) k2"
  (SOME "PROP rn k0 (gq k1) \<Longrightarrow> PROP rn (gq k1) k2");

end
\<close>

end
