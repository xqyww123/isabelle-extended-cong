(* The bound on the calls of the simplifier (structure Simp_Calls of generic_mksimps) with
   extended congruence rules: each condition proved and each normal form made counts as a call,
   so the bound ends work that starts no simplification: conditions of entailment rules that
   double at every level, a condition solver that leaves a premise no smaller than its
   condition, and a rule with a relation that contains a larger instance of its own left side.
   Every test without a bound on the calls reads the counters of Simp_Stats by
   Extended_Cong_Test.counting, which checks that the calls counted are the sum of three of them;
   the calls of the debug comparison, which the test bases switch on, are not among them.  Any
   failing check fails the build. *)

theory Extended_Cong_Test_Simp_Calls
  imports Extended_Cong_Test_Entailment_Base
begin

definition ny :: "estr \<Rightarrow> estr" where "ny G = G"
definition gr :: "int \<Rightarrow> estr" where "gr x = G0"
definition sg :: "int \<Rightarrow> int" where "sg x = x"

lemma grow_ent_ny: "(\<And>x y. rk1 (ny G) x y \<Longrightarrow> rk (ny G) x y) \<Longrightarrow> rk1 G x y \<Longrightarrow> rk G x y"
  by (simp (no_asm) add: rk_def)
lemma pk_nx: "pk (nx G) \<Longrightarrow> pk G" by (simp add: pk_def)
lemma gr_cong: "rk (gr (sg x)) x x' \<Longrightarrow> gr x = gr x'" by (simp add: gr_def)
lemma sg_step: "rk G0 (sg x) x" by (simp (no_asm) add: rk_def)

bundle b_grow = grow_ent [cong entailment]
bundle b_grow_ny = grow_ent_ny [cong entailment]
bundle b_gr = gr_cong [cong "rk G"]
bundle b_sg = sg_step [simp]

ML \<open>
local
  open Extended_Cong_Test;
  val ctxt = \<^context>;

  (*Simplifier.rewrite on t ends at 200 calls, one of them made by the entry of the simplifier,
    without a step; the refused call does nothing, so no counter of Simp_Stats has it.  The time
    limit only keeps a failing check from going on*)
  fun ends_at_bound name ctxt0 t =
    let
      val ct = Thm.cterm_of ctxt0 t;
      val (((result, n), steps), counts) =
        Timeout.apply (Time.fromSeconds 60)
          (Simp_Stats.counting (fn ctxt1 =>
            let val (ctxt2, steps) = Simp_Steps.meter ctxt1
            in (Simp_Calls.counting 200 (fn c => Simplifier.rewrite c ct) ctxt2, steps ()) end))
          ctxt0;
      val exceeded = (case result of Exn.Exn Simp_Calls.EXCEEDED => true | _ => false);
    in
      check name
        (exceeded andalso n = 201 andalso calls_of counts = 200 andalso
          counter counts "simp_calls" = 1 andalso steps = 0)
        (fn () => string_of_int n ^ " calls, " ^ string_of_int steps ^ " steps, " ^
          counters_text call_counters counts)
    end;
in

(*two entailment rules whose conditions ask a larger question at every level: with
  simp_depth_limit n, 1 + 2 + ... + 2^(n-1) conditions, the first one that of hk2_cong*)
val _ =
  let
    val bundles = ["b_wr", "b_hk2", "b_step", "b_grow", "b_grow_ny"];
    val ctxt1 = include_bundles bundles ctxt;
    val t = \<^term>\<open>wr G0 (hk2 G0 a1)\<close>;
    fun conditions n =
      let
        val (_, counts) =
          counting (fn c => Simplifier.rewrite c (Thm.cterm_of ctxt t))
            (Config.put Raw_Simplifier.simp_depth_limit n ctxt1);
      in counter counts "condition_proofs" end;
    val ns = map conditions (1 upto 6);
  in
    check_text "two entailment rules: the conditions with simp_depth_limit 1 to 6"
      "[1, 3, 7, 15, 31, 63]" (ints ns);
    ends_at_bound "two entailment rules" ctxt1 t
  end;

(*a condition solver that leaves pk (nx G) of pk G*)
val _ =
  let
    val solver: Raw_Simplifier.condition_solver =
      {priority = 0,
       accepts = fn _ => fn t =>
         (case t of \<^Const_>\<open>Trueprop for \<open>\<^Const_>\<open>pk for _\<close>\<close>\<close> => true | _ => false),
       solve = SOME (fn _ => fn ct =>
         SOME (Thm.instantiate' [] [SOME (Thm.dest_arg (Thm.dest_arg ct))] @{thm pk_nx}))};
  in
    ends_at_bound "a condition solver that leaves a premise no smaller"
      (include_bundles ["b_wr", "b_hkp", "b_step"] ctxt
        |> Raw_Simplifier.add_condition_solver ("pk_nx", solver))
      \<^term>\<open>wr G0 (hkp G0 a1)\<close>
  end;

(*a rule for gr x with the relation rk (gr (sg x)): whether sg_step rewrites sg a1 at that relation
  asks for its normal form, which simplifies gr (sg (sg a1)), and so on*)
val _ =
  ends_at_bound "a relation with a larger instance of the rule's left side"
    (include_bundles ["b_gr", "b_sg"] ctxt) \<^term>\<open>gr (sg a1)\<close>;

end
\<close>

end
