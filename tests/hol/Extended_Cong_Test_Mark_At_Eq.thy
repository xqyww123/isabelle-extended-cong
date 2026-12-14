(* Whether the mark of a node whose chosen rule concludes \<equiv> counts at a position of \<equiv>.  The
   relation rv kK has a reflexivity theorem whose condition okr kK is not proved here (okr_def is
   no simp rule), so \<equiv> does not entail it here, while it entails the position's relation eqs kK.  The node is chosen
   at eqs kK, then a step moves it to a position of \<equiv>.  When the candidate concluding rv kK is
   left unexamined, the mark does not count at \<equiv> and the node gets a difference visit there;
   when it is examined and fails, the mark counts and the node is skipped.  Any failing check
   fails the build. *)

theory Extended_Cong_Test_Mark_At_Eq
  imports Extended_Cong_Test_Relations
begin

definition rv :: "mstr \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where "rv G x y \<longleftrightarrow> x mod 4 = y mod 4"
definition okr :: "mstr \<Rightarrow> bool" where "okr G \<longleftrightarrow> True"

lemma rv_refl: "okr G \<Longrightarrow> rv G x x"
  and rv_trans [trans]: "rv G x y \<Longrightarrow> rv G y z \<Longrightarrow> rv G x z"
  and rv_eqs: "rv G x y \<Longrightarrow> eqs G x y"
  by (simp_all add: rv_def eqs_def)

declare rv_refl [cong "rv G"] rv_eqs [cong entailment]

definition pf :: "int \<Rightarrow> int \<Rightarrow> int" where "pf x y = 0"
definition kv :: "int \<Rightarrow> int" where "kv x = 0"
definition idw :: "int \<Rightarrow> int" where "idw x = 0"

lemma pf_d: "eqs kK x x' \<Longrightarrow> rv kK (pf x y) (pf x' y)"
  and pf_df: "cf x \<Longrightarrow> eqs kK x x' \<Longrightarrow> rv kK (pf x y) (pf x' y)"
  and pf_e: "eqs kK y y' \<Longrightarrow> pf x y = pf x y'"
  and kv_rule: "eqs kK x x' \<Longrightarrow> kv x = kv x'"
  and kv_step: "kv x = idw x"
  and pf_a: "eqs kK (atm 831) (atm 832)"
  by (simp_all add: pf_def kv_def idw_def rv_def eqs_def atm_def)

bundle pf_unexamined = pf_d [cong "rv kK"] pf_e [cong "eqs kK"] kv_rule [cong "eqs kK"]
  kv_step [simp] pf_a [simp]
bundle pf_examined = pf_e [cong "eqs kK"] pf_df [cong "rv kK"] kv_rule [cong "eqs kK"]
  kv_step [simp] pf_a [simp]

ML \<open>
local
  open Extended_Cong_Test;
  val t = \<^term>\<open>kv (pf (atm 830) (atm 831))\<close>;
  val e = SOME \<^term>\<open>idw (pf (atm 830) (atm 832))\<close>;
  fun ctx b = include_bundles [b] \<^context>;
  val (_, _, unexamined_counts) = rewrite (ctx "pf_unexamined") t;
  val (_, _, examined_counts) = rewrite (ctx "pf_examined") t;
  val d_unexamined = counter unexamined_counts "differences";
  val d_examined = counter examined_counts "differences";
in
  val _ = probe "the candidate concluding rv kK left unexamined" (ctx "pf_unexamined") t e [];
  val _ = probe "the candidate concluding rv kK examined and failing" (ctx "pf_examined") t e [];
  val _ =
    check "the mark does not count at \<equiv>: one more difference visit than when it counts"
      (d_unexamined = d_examined + 1)
      (fn () => "differences " ^ string_of_int d_unexamined ^ " (left unexamined) and " ^
        string_of_int d_examined ^ " (examined, failing)");
end
\<close>

end
