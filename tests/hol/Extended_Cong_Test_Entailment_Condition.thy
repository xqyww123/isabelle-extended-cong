(* One entailment rule with an ordinary condition: pk G \<Longrightarrow> rk1 G x y \<Longrightarrow> rk G x y; the condition
   pk G0 is provable exactly when the bundle b_pk is included.  The entailment step proves a
   condition shaped as an entailment by the engine's path; the bound variables in the other
   order; from \<equiv>; a path whose condition fails, also where the entailment is a premise of the
   goal; an item of the slot that hands back such a condition; the answer reused at a node.  Any
   failing check fails the build. *)

theory Extended_Cong_Test_Entailment_Condition
  imports Extended_Cong_Test_Entailment_Base
begin

declare rk1_rk [cong entailment]

ML \<open>
local
  open Entailment_Test;
  val ctxt = \<^context>;
  fun rw name bundles t expect checks =
    rewrite name (cfg bundles NONE) ctxt t expect (counts checks);
  fun rw' name bundles observe extra t expect checks =
    rewrite name (cfg' bundles NONE observe extra) ctxt t expect (counts checks);
  fun tac name bundles extra prop expect checks =
    tactic name (cfg' bundles NONE true extra) ctxt prop expect (counts checks);

  (*the item of the slot that reduces ent G to the entailment shape by ent_I: the premise of
    the theorem handed back is a new condition*)
  val ent_item: Raw_Simplifier.condition_solver =
    {priority = 0,
     accepts = fn _ => fn t =>
       (case t of
         Const (\<^const_name>\<open>Trueprop\<close>, _) $ (Const (\<^const_name>\<open>ent\<close>, _) $ _) => true
       | _ => false),
     solve = SOME (fn ctxt' => fn ct =>
       (case Thm.term_of ct of
         _ $ (_ $ g) =>
           SOME (Drule.infer_instantiate' ctxt' [SOME (Thm.cterm_of ctxt' g)] @{thm ent_I})
       | _ => NONE))};
  val with_ent_item = Raw_Simplifier.add_condition_solver ("ent", ent_item);
  val refusing = Raw_Simplifier.add_condition_solver ("refuse", refuse_two_binders);

  val premise = \<^prop>\<open>\<And>x y. rk1 G0 x y \<Longrightarrow> rk G0 x y\<close>;
  val goal = Logic.mk_implies (premise, \<^prop>\<open>wr G0 (hk2 G0 a1)\<close>);
in

(*the entailment step proves the condition*)
val _ = rw "hk2, the path's condition provable" ["b_wr", "b_hk2", "b_step", "b_pk"]
  \<^term>\<open>wr G0 (hk2 G0 a1)\<close> (To \<^term>\<open>wr G0 (hk2 G0 a2)\<close>) (1, 2, 0, 0, 1, 2, 0, 1);
val _ = rw "the same with the relation's own cong rule" ["b_wr", "b_rk", "b_hk2", "b_step", "b_pk"]
  \<^term>\<open>wr G0 (hk2 G0 a1)\<close> (To \<^term>\<open>wr G0 (hk2 G0 a2)\<close>) (1, 2, 0, 0, 1, 2, 0, 1);
val _ = rw' "the same without the observer" ["b_wr", "b_hk2", "b_step", "b_pk"] false I
  \<^term>\<open>wr G0 (hk2 G0 a1)\<close> (To \<^term>\<open>wr G0 (hk2 G0 a2)\<close>) (1, 2, 0, 0, 1, 2, 0, 0);
val _ = rw "hk2 with the subscript fst (G0, G1): normal forms" ["b_wr", "b_hk2", "b_step", "b_pk"]
  \<^term>\<open>wr G0 (hk2 (fst (G0, G1)) a1)\<close> (To \<^term>\<open>wr G0 (hk2 (fst (G0, G1)) a2)\<close>)
  (1, 2, 0, 0, 1, 4, 0, 1);
val _ = rw "hke: the condition from the Pure equality" ["b_wr", "b_hke", "b_step"]
  \<^term>\<open>wr G0 (hke G0 a1)\<close> (To \<^term>\<open>wr G0 (hke G0 a2)\<close>) (1, 1, 0, 0, 0, 0, 0, 0);
val _ = rw "hks: the same relation twice" ["b_wr", "b_hks", "b_step"]
  \<^term>\<open>wr G0 (hks G0 a1)\<close> (To \<^term>\<open>wr G0 (hks G0 a2)\<close>) (1, 1, 0, 0, 0, 0, 0, 0);
val _ = rw "hkn: two relations with one normal form" ["b_wr", "b_hkn", "b_step"]
  \<^term>\<open>wr G0 (hkn G0 G1 a1)\<close> (To \<^term>\<open>wr G0 (hkn G0 G1 a2)\<close>)
  (1, 1, 0, 0, 0, 2, 0, 0);

(*the two bound variables in the other order*)
val _ = rw "hk3, the bound variables in the other order, without the relation's own cong rule"
  ["b_wr", "b_hk3", "b_step", "b_pk"]
  \<^term>\<open>wr G0 (hk3 G0 a1)\<close> (To \<^term>\<open>wr G0 (hk3 G0 a2)\<close>) (1, 2, 0, 0, 1, 2, 0, 1);
val _ = rw "hk3, with the relation's own cong rule" ["b_wr", "b_rk", "b_hk3", "b_step", "b_pk"]
  \<^term>\<open>wr G0 (hk3 G0 a1)\<close> (To \<^term>\<open>wr G0 (hk3 G0 a2)\<close>) (1, 2, 0, 0, 1, 2, 0, 1);
val _ = rw "hke3: from the Pure equality, in the other order" ["b_wr", "b_hke3", "b_step"]
  \<^term>\<open>wr G0 (hke3 G0 a1)\<close> (To \<^term>\<open>wr G0 (hke3 G0 a2)\<close>) (1, 1, 0, 0, 0, 0, 0, 0);
val _ = rw "hkm: the two statements in different orders are no entailment"
  ["b_wr", "b_hkm", "b_step", "b_pk"]
  \<^term>\<open>wr G0 (hkm G0 a1)\<close> Same (4, 1, 1, 0, 0, 0, 1, 0);

(*one path, whose condition pk G0 is not provable (no b_pk)*)
val _ = rw "hkp: an ordinary condition that fails, for comparison" ["b_wr", "b_hkp", "b_step"]
  \<^term>\<open>wr G0 (hkp G0 a1)\<close> Same (2, 1, 1, 0, 0, 0, 0, 1);
val _ = rw "hkp, with the relation's own cong rule" ["b_wr", "b_rk", "b_hkp", "b_step"]
  \<^term>\<open>wr G0 (hkp G0 a1)\<close> Same (2, 1, 1, 0, 0, 0, 0, 1);
val _ = rw "hk2, the path's condition not provable, without the relation's own cong rule"
  ["b_wr", "b_hk2", "b_step"]
  \<^term>\<open>wr G0 (hk2 G0 a1)\<close> Same (2, 2, 2, 0, 1, 2, 0, 1);
val _ = rw "hk2, the path's condition not provable, with the relation's own cong rule"
  ["b_wr", "b_rk", "b_hk2", "b_step"]
  \<^term>\<open>wr G0 (hk2 G0 a1)\<close> Same (2, 2, 2, 0, 1, 2, 0, 1);

(*the path's condition fails, and the entailment is a premise of the goal: not used*)
val _ = tac "the path's condition fails, the entailment a premise, without the own cong rule"
  ["b_wr", "b_hk2", "b_step"] I goal (Goal goal) (2, 2, 2, 0, 1, 2, 0, 1);
val _ = tac "the path's condition fails, the entailment a premise, with the own cong rule"
  ["b_wr", "b_rk", "b_hk2", "b_step"] I goal (Goal goal) (2, 2, 2, 0, 1, 2, 0, 1);
val _ = tac "the same, with an item that accepts such conditions and proves none"
  ["b_wr", "b_rk", "b_hk2", "b_step"] refusing goal (Goal goal) (2, 2, 2, 0, 1, 2, 0, 1);

(*an item of the slot hands back a premise of the entailment shape*)
val _ = rw' "hki with the item that hands back the entailment" ["b_wr", "b_hki", "b_step", "b_pk"]
  true with_ent_item
  \<^term>\<open>wr G0 (hki G0 a1)\<close> (To \<^term>\<open>wr G0 (hki G0 a2)\<close>) (1, 3, 0, 0, 1, 2, 0, 2);
val _ = rw "hki without the item" ["b_wr", "b_hki", "b_step", "b_pk"]
  \<^term>\<open>wr G0 (hki G0 a1)\<close> Same (2, 1, 1, 0, 0, 0, 0, 1);

(*the entailment proved for a condition answers the same question at a node*)
val _ = rw "hk2 around hk, whose rule concludes rk1 G0 at a position of rk G0"
  ["b_wr", "b_hk2", "b_hk", "b_step1", "b_pk"]
  \<^term>\<open>wr G0 (hk2 G0 (hk G0 a1))\<close> (To \<^term>\<open>wr G0 (hk2 G0 (hk G0 a2))\<close>)
  (1, 2, 0, 0, 1, 2, 0, 1);

end
\<close>

end
