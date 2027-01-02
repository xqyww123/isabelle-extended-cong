(* The work of the simplifier with extended congruence rules, as structure Simp_Visits of
   generic_mksimps counts and bounds it.  Beside what counts without extended
   rules, the size of a condition counts when the simplifier tries to prove it, and that of a
   relation when its reflexivity and transitivity are looked up, when it is brought into normal
   form, and when it is looked up as the premise relation of an entailment rule that concludes the
   relation of a position.  The nodes are counted exactly for conditions of entailment
   rules that double at every level, and for a relation that doubles at every nested rule.  A bound
   ends work within one call of the simplifier: those conditions; a condition solver that leaves a
   premise no smaller than its condition; and a rule with a relation that contains a larger
   instance of its own left side.  The nodes that a step adds count once under nested extended
   rules.  A simproc called at a position of a relation counts as at a position of \<equiv>.  Any failing
   check fails the build. *)

theory Extended_Cong_Test_Simp_Visits
  imports Extended_Cong_Test_Entailment_Base
begin

definition ny :: "estr \<Rightarrow> estr" where "ny G = G"
definition gr :: "int \<Rightarrow> estr" where "gr x = G0"
definition sg :: "int \<Rightarrow> int" where "sg x = x"
definition nest :: "int \<Rightarrow> int" where "nest x = x"
definition pair :: "int \<Rightarrow> int \<Rightarrow> int" where "pair x y = 0"
definition jn :: "estr \<Rightarrow> estr \<Rightarrow> estr" where "jn G H = G"
definition dbl :: "int \<Rightarrow> int" where "dbl x = x"

lemma grow_ent_ny: "(\<And>x y. rk1 (ny G) x y \<Longrightarrow> rk (ny G) x y) \<Longrightarrow> rk1 G x y \<Longrightarrow> rk G x y"
  by (simp (no_asm) add: rk_def)
lemma pk_nx: "pk (nx G) \<Longrightarrow> pk G" by (simp add: pk_def)
lemma gr_cong: "rk (gr (sg x)) x x' \<Longrightarrow> gr x = gr x'" by (simp add: gr_def)
lemma sg_step: "rk G0 (sg x) x" by (simp (no_asm) add: rk_def)
lemma nest_cong: "rk G0 x x' \<Longrightarrow> rk G0 (nest x) (nest x')" by (simp (no_asm) add: rk_def)
lemma nest_ordinary_cong: "x = x' \<Longrightarrow> nest x = nest x'" by simp
lemma a1_pair: "a1 = pair a2 a2" by (simp add: a1_def pair_def)
lemma a1_a2: "a1 = a2" by (simp add: a1_def a2_def)
lemma dbl_cong: "rk (jn G G) x x' \<Longrightarrow> rk G (dbl x) (dbl x')" by (simp (no_asm) add: rk_def)
lemma dbl_ent: "rk1 (jn G G) x y \<Longrightarrow> rk G x y" by (simp (no_asm) add: rk_def)
lemma nx_step1: "rk1 (nx G) a1 a2" by (simp (no_asm) add: rk1_def)

bundle b_grow = grow_ent [cong entailment]
bundle b_grow_ny = grow_ent_ny [cong entailment]
bundle b_gr = gr_cong [cong "rk G"]
bundle b_sg = sg_step [simp]
bundle b_nest = nest_cong [cong "rk G"]
bundle b_nest_ordinary = nest_ordinary_cong [cong]
bundle b_dbl = dbl_cong [cong "rk G"]
bundle b_dbl_ent = dbl_ent [cong entailment]
bundle b_nx_step1 = nx_step1 [simp]

ML \<open>
local
  open Extended_Cong_Test;
  (*without the simprocs of HOL, whose calls would count too*)
  val ctxt = put_simpset HOL_basic_ss \<^context>;

  (*Simplifier.rewrite on t ends at 1000 events, in one call of the simplifier and without a step.
    The time limit only keeps a failing check from going on*)
  fun ends_at_bound name ctxt0 t =
    let
      val ct = Thm.cterm_of ctxt0 t;
      val (((result, n), steps), counts) =
        Timeout.apply (Time.fromSeconds 60)
          (Simp_Stats.counting (fn ctxt1 =>
            let val (ctxt2, steps) = Simp_Steps.meter ctxt1
            in (Simp_Visits.counting 1000 (fn c => Simplifier.rewrite c ct) ctxt2, steps ()) end))
          ctxt0;
      val exceeded = (case result of Exn.Exn Simp_Visits.EXCEEDED => true | _ => false);
    in
      check name
        (exceeded andalso n = 1001 andalso counter counts "simp_calls" = 1 andalso steps = 0)
        (fn () => string_of_int n ^ " events, " ^ string_of_int steps ^ " steps, " ^
          counters_text ["simp_calls", "condition_proofs", "normal_forms"] counts)
    end;

  (*Simplifier.rewrite on t: the nodes counted, and the counters of Simp_Stats.  The nodes are the
    events but for the visits: these runs make no beta step and no new choice, so the statistic
    has every visit*)
  fun nodes_counted ctxt0 t =
    let
      val (ctxt1, events) = Simp_Visits.meter ctxt0;
      val ct = Thm.cterm_of ctxt1 t;
      val (_, counts) = Simp_Stats.counting (fn c => Simplifier.rewrite c ct) ctxt1;
    in (events () - counter counts "visits", counts) end;
in

(*two entailment rules whose conditions ask a larger question at every level: with
  simp_depth_limit n, 1 + 2 + ... + 2^(n-1) conditions, the first one that of hk2_cong.  Nodes: 5 of
  the term, 7 of the relation of the argument of wr, and for each of the 2^(i-1) conditions at
  level i, 2 i + 13 of it and i + 6 of each of its two relations*)
val _ =
  let
    val ctxt1 = include_bundles ["b_wr", "b_hk2", "b_step", "b_grow", "b_grow_ny"] ctxt;
    val t = \<^term>\<open>wr G0 (hk2 G0 a1)\<close>;
    fun run n = nodes_counted (Config.put Raw_Simplifier.simp_depth_limit n ctxt1) t;
    val (nodes, counts) = split_list (map run (1 upto 6));
  in
    check_text "two entailment rules: the conditions with simp_depth_limit 1 to 6"
      "[1, 3, 7, 15, 31, 63]" (ints (map (fn c => counter c "condition_proofs") counts));
    check_text "two entailment rules: the nodes counted, with the same limits"
      "[41, 107, 255, 583, 1303, 2871]" (ints nodes);
    ends_at_bound "two entailment rules" ctxt1 t
  end;

(*wr G0 (dbl (... (dbl a1))), k times dbl.  Nodes: k + 3 of the term, and 2^(i+1) + 5 of the relation of
  the argument under i times dbl, for i from 0 to k; no normal form of it is made.  With dbl_ent
  and nx_step1, at a1 also 2^(k+2) + 5 of the premise relation of dbl_ent*)
val _ =
  let
    fun nested k = funpow k (fn u => \<^term>\<open>dbl\<close> $ u) \<^term>\<open>a1\<close>;
    fun nodes bundles k =
      #1 (nodes_counted (include_bundles (["b_wr", "b_dbl"] @ bundles) ctxt)
        (\<^term>\<open>wr G0\<close> $ nested k));
  in
    check_text "a relation that doubles at every nested extended rule: the nodes counted"
      "[10, 20, 34, 56]" (ints (map (nodes []) (0 upto 3)));
    check_text "the same with the premise relation of an entailment rule: the nodes counted"
      "[19, 33, 55, 93]" (ints (map (nodes ["b_dbl_ent", "b_nx_step1"]) (0 upto 3)))
  end;

(*a condition solver that reduces pk G to pk (nx G)*)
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

(*wr G0 (nest (... (nest a1))), k times nest, with a1 rewritten to pair a2 a2, compared with a1 rewritten to
  a2: 4 visits more, and 2 nodes more, which count once under extended rules, and once more in
  each call that an ordinary congruence rule starts*)
val _ =
  let
    fun count_with bundles th k =
      let
        val (ctxt1, visits) =
          Simp_Visits.meter (include_bundles bundles ctxt |> Simplifier.add_simps [th]);
        val t = \<^term>\<open>wr G0\<close> $ funpow k (fn u => \<^term>\<open>nest\<close> $ u) \<^term>\<open>a1\<close>;
      in ignore (Simplifier.rewrite ctxt1 (Thm.cterm_of ctxt1 t)); visits () end;
    fun differences bundles =
      map (fn k => count_with bundles @{thm a1_pair} k - count_with bundles @{thm a1_a2} k)
        (0 upto 3);
  in
    check_text "nodes added under nested extended rules" "[6, 6, 6, 6]"
      (ints (differences ["b_wr", "b_nest"]));
    check_text "nodes added under nested ordinary rules" "[6, 8, 10, 12]"
      (ints (differences ["b_nest_ordinary"]))
  end;

(*a simproc for a1 that gives nothing: two events more, at \<equiv> and at rk G0*)
val _ =
  let
    val nothing =
      Simplifier.make_simproc \<^context>
       {name = "nothing", kind = Simplifier.Simproc, lhss = [\<^term>\<open>a1\<close>],
        proc = fn _ => fn _ => fn _ => NONE, identifier = []};
    fun events t ctxt0 =
      let val (ctxt1, events) = Simp_Visits.meter ctxt0
      in ignore (Simplifier.rewrite ctxt1 (Thm.cterm_of ctxt1 t)); events () end;
    val ctxt1 = include_bundles ["b_wr"] ctxt;
    fun added t = events t (Simplifier.add_proc nothing ctxt1) - events t ctxt1;
  in
    check_text "a simproc called at \<equiv> and at a relation: the events added" "[2, 2]"
      (ints (map added [\<^term>\<open>a1\<close>, \<^term>\<open>wr G0 a1\<close>]))
  end;

end
\<close>

end
