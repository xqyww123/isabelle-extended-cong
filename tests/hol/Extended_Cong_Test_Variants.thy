(* Heads with two variant rules each, for the order of declaration across theories, locales,
   bundles and interpretations: _1 rewrites the first argument, _2 the second; the locale
   pl_locale declares pl_1. *)

theory Extended_Cong_Test_Variants
  imports Extended_Cong_Test_Relations
begin

definition pt :: "int \<Rightarrow> int \<Rightarrow> int" where "pt x y = 0"
definition pd :: "int \<Rightarrow> int \<Rightarrow> int" where "pd x y = 0"
definition pl :: "int \<Rightarrow> int \<Rightarrow> int" where "pl x y = 0"

lemma pt_1: "eqs kK x x' \<Longrightarrow> eqs kK (pt x y) (pt x' y)"
  and pt_2: "eqs kK y y' \<Longrightarrow> eqs kK (pt x y) (pt x y')"
  and pd_1: "eqs kK x x' \<Longrightarrow> eqs kK (pd x y) (pd x' y)"
  and pd_2: "eqs kK y y' \<Longrightarrow> eqs kK (pd x y) (pd x y')"
  and pl_1: "eqs kK x x' \<Longrightarrow> eqs kK (pl x y) (pl x' y)"
  and pl_2: "eqs kK y y' \<Longrightarrow> eqs kK (pl x y) (pl x y')"
  and variant_a: "eqs kK (atm 750) (atm 751)" and variant_b: "eqs kK (atm 752) (atm 753)"
  by (simp_all add: pt_def pd_def pl_def atm_def eqs_def)

bundle variant_rews = variant_a [simp] variant_b [simp]
bundle pl_1_rule = pl_1 [cong "eqs kK"]

locale pl_locale = fixes u :: int
begin
declare pl_1 [cong "eqs kK"]
end

ML \<open>
(*the variant k (1 or 2) is the one chosen at the head c, with the rewrites of both arguments*)
fun check_variant name ctxt c k conditions =
  let
    fun atm i = \<^Const>\<open>atm\<close> $ HOLogic.mk_number \<^Type>\<open>nat\<close> i;
    fun at x y = \<^Const>\<open>eqs\<close> $ \<^Const>\<open>kK\<close> $ (c $ atm x $ atm y) $ Free ("z", \<^Type>\<open>int\<close>);
  in
    Extended_Cong_Test.probe name (Extended_Cong_Test.include_bundles ["variant_rews"] ctxt)
      (at 750 752) (SOME (if k = 1 then at 751 752 else at 750 753)) conditions
  end;
\<close>

end
