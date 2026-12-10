(* The walk order and restart_reads of rules over relations of type i \<Rightarrow> i \<Rightarrow> prop, the restart
   after a change of an argument that a later hypothesis names, and the warning when the walk
   order differs from the written order.  Any failing check fails the build. *)

theory Extended_Cong_Test_Pure_Walk_Order
  imports Extended_Cong_Test_Pure_Relations
begin

consts pm :: "g \<Rightarrow> i \<Rightarrow> i \<Rightarrow> i" ph :: "i \<Rightarrow> i \<Rightarrow> i" c1 :: i c2 :: i c3 :: i c4 :: i

axiomatization where
  pm_rev: "PROP rs G y y' \<Longrightarrow> G \<equiv> G' \<Longrightarrow> PROP rs G x x' \<Longrightarrow> PROP rs G (pm G x y) (pm G' x' y')" and
  pm_walk: "G \<equiv> G' \<Longrightarrow> PROP rs G y y' \<Longrightarrow> PROP rs G x x' \<Longrightarrow> PROP rs G (pm G x y) (pm G' x' y')" and
  ph_H: "PROP eqr x x' \<Longrightarrow> (PROP hp x \<Longrightarrow> PROP eqr y y') \<Longrightarrow> PROP eqr (ph x y) (ph x' y')" and
  ph_H2: "(PROP hp x \<Longrightarrow> PROP eqr y y') \<Longrightarrow> PROP eqr x x' \<Longrightarrow> PROP eqr (ph x y) (ph x' y')" and
  r_c1: "PROP eqr c1 c2" and
  r_c3: "PROP hp c2 \<Longrightarrow> PROP eqr c3 c4"

bundle b_H = ph_H [cong "eqr"] r_c1 [simp] r_c3 [simp]
bundle b_H2 = ph_H2 [cong "eqr"] r_c1 [simp] r_c3 [simp]

ML \<open>
local
  open Extended_Cong_Test;
  val ctxt0 = \<^context>;
  val thy = \<^theory>;
  fun ctx bs = include_bundles bs ctxt0;
  fun probe name ctxt t expect conditions =
    gen_probe {conv = Simplifier.rewrite, idempotent = false} name ctxt t expect NONE conditions;
  val reordered =
    "WARNING: The simplifier uses this congruence rule with its premises in another order:\n";
in

val _ = check_walk_order ctxt0 "pm_rev: walk order and restart_reads" @{thm pm_rev} [0, 2, 1] [0];
val _ = check_walk_order ctxt0 "pm_walk: walk order and restart_reads" @{thm pm_walk} [0, 2, 1] [0];
val _ = check_walk_order ctxt0 "ph_H: walk order and restart_reads" @{thm ph_H} [0, 1] [0];
val _ = check_walk_order ctxt0 "ph_H2: walk order and restart_reads" @{thm ph_H2} [0, 1] [0];

(*x changes, the rule anew, y walked under hp of x's new value*)
val _ = probe "the rule anew after x's change" (ctx ["b_H"]) \<^prop>\<open>PROP eqr (ph c1 c3) z\<close>
  (SOME \<^prop>\<open>PROP eqr (ph c2 c4) z\<close>) [eq_to "restarts" 1, eq_to "weakened_marks" 0];
val _ = probe "the same rule written in another order: walked as the first"
  (ctx ["b_H2"]) \<^prop>\<open>PROP eqr (ph c1 c3) z\<close>
  (SOME \<^prop>\<open>PROP eqr (ph c2 c4) z\<close>) [eq_to "restarts" 1, eq_to "weakened_marks" 0];

val _ = check_outcome "the warning: pm_rev" (fn () => declare thy "cong \"rs G\"" @{thms pm_rev})
  ("(no error)\n" ^ reordered ^
    "\<lbrakk>G \<equiv> G'; rs G y y'; rs G x x'\<rbrakk> \<Longrightarrow> rs G (pm G x y) (pm G' x' y')");
val _ = check_outcome "the warning: ph_H2" (fn () => declare thy "cong \"eqr\"" @{thms ph_H2})
  ("(no error)\n" ^ reordered ^
    "\<lbrakk>eqr x x'; hp x \<Longrightarrow> eqr y y'\<rbrakk> \<Longrightarrow> eqr (ph x y) (ph x' y')");
val _ = check_outcome "no warning: the walk order as written"
  (fn () => declare thy "cong \"rs G\"" @{thms pm_walk}) "(no error)";
val _ = check_outcome "no warning: deletion"
  (fn () => declare thy "cong del \"rs G\"" @{thms pm_rev}) "(no error)";

end
\<close>

end
