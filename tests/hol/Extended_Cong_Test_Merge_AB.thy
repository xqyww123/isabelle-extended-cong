(* Theory merge, imports A B: the rules of B that A lacks come after those of A, so pt_2 is the
   last declared.  The relations that A and B register are both registered; the items of the
   slot of both are there, and of two items of one name that of B, the second parent (as stock
   merges its loop tactics).  Any failing check fails the build. *)

theory Extended_Cong_Test_Merge_AB
  imports Extended_Cong_Test_Merge_A Extended_Cong_Test_Merge_B
begin

ML \<open>check_variant "imports A B: the variant of B" \<^context> \<^Const>\<open>pt\<close> 2 []\<close>

ML \<open>
local
  open Extended_Cong_Test;
  val ctxt = \<^context> |> Simplifier.add_simps @{thms ma_a mb_a};
  val items = #condition_solvers (Raw_Simplifier.dest_extended (simpset_of ctxt));
in
  val _ = probe "the relation of A is registered and used" ctxt \<^term>\<open>ma (atm 41) z\<close>
    (SOME \<^term>\<open>ma (atm 42) z\<close>) [];
  val _ = probe "the relation of B is registered and used" ctxt \<^term>\<open>mb (atm 43) z\<close>
    (SOME \<^term>\<open>mb (atm 44) z\<close>) [];
  val _ =
    check "the items of the slot of both parents"
      (AList.defined (op =) items "merge_a" andalso AList.defined (op =) items "merge_b")
      (fn () => commas (map #1 items));
  val _ =
    check "of two items of one name, that of the second parent, B"
      (Option.map #priority (AList.lookup (op =) items "merge_shared") = SOME 2)
      (fn () => commas (map (fn (name, {priority, ...}) =>
        name ^ " (priority " ^ string_of_int priority ^ ")") items));
end
\<close>

end
