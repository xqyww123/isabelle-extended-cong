(* Sorting n factors by ordered rewriting with permutative rules of eqs kK: the same normal form
   as with the equations at HOL's =; every variable of a rule's left side is an argument of mults
   with the mark of eqs kK and stays at a position of eqs kK, so a moved subterm is skipped whole,
   without difference visits, and the visits grow with the square of n.  Any failing check fails
   the build. *)

theory Extended_Cong_Test_AC
  imports Extended_Cong_Test_Relations
begin

lemma mults_assoc: "eqs G (mults G (mults G x y) w) (mults G x (mults G y w))"
  and mults_comm: "eqs G (mults G x y) (mults G y x)"
  and mults_left_comm: "eqs G (mults G x (mults G y w)) (mults G y (mults G x w))"
  and mults_assoc_eq: "mults G (mults G x y) w = mults G x (mults G y w)"
  and mults_comm_eq: "mults G x y = mults G y x"
  and mults_left_comm_eq: "mults G x (mults G y w) = mults G y (mults G x w)"
  by (simp_all add: eqs_def mults_def algebra_simps)

bundle ac_eqs = mults_M [cong "eqs G"] mults_assoc [simp] mults_comm [simp] mults_left_comm [simp]

ML \<open>
local
  open Extended_Cong_Test;
  val ctxt0 = \<^context>;
  val rel_ctxt = include_bundles ["ac_eqs"] ctxt0;
  val hol_ctxt =
    Simplifier.add_simps @{thms mults_assoc_eq mults_comm_eq mults_left_comm_eq} ctxt0;
  val kK = \<^Const>\<open>kK\<close>;
  val z = Free ("z", \<^Type>\<open>int\<close>);
  (*x_n * (x_(n-1) * (... * x_1))*)
  fun factors n =
    fold (fn i => fn t => \<^Const>\<open>mults\<close> $ kK $ Free ("x" ^ string_of_int i, \<^Type>\<open>int\<close>) $ t)
      (2 upto n) (Free ("x1", \<^Type>\<open>int\<close>));
  fun at_rel t = \<^Const>\<open>eqs\<close> $ kK $ t $ z;
  fun sorted n =
    let
      val (rel_res, _, rel_counts) = rewrite rel_ctxt (at_rel (factors n));
      val (hol_res, _, _) = rewrite hol_ctxt (HOLogic.mk_eq (factors n, z));
      fun inner (SOME (_ $ t $ _)) = SOME t
        | inner _ = NONE;
    in
      check ("sorting " ^ string_of_int n ^ " factors: the normal form of HOL's =")
        (is_some (inner rel_res) andalso inner rel_res = inner hol_res)
        (fn () => result_text ctxt0 rel_res ^ " against " ^ result_text ctxt0 hol_res);
      check ("sorting " ^ string_of_int n ^ " factors: moved subterms skipped, no difference visit")
        (counter rel_counts "differences" = 0 andalso counter rel_counts "recorded_skips" >= 1)
        (fn () => counters_text shown_counters rel_counts);
      counter rel_counts "visits"
    end;
  val v8 = sorted 8;
  val v16 = sorted 16;
in
  val _ =
    check "sorting: twice the factors, at most four and a half times the visits" (2 * v16 <= 9 * v8)
      (fn () => "visits at 8 factors " ^ string_of_int v8 ^ ", at 16 factors " ^ string_of_int v16);
end
\<close>

end
