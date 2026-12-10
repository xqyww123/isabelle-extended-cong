(* A goal about no relation, G of type unit and of type nat, proved by asm_full_simp_tac before
   and after a relation is registered: no premise with a schematic variable is left.  Any failing
   check fails the build. *)

theory Extended_Cong_Test_Unrelated_Simp
  imports Extended_Cong_Test_Base
begin

definition sq :: "nat \<Rightarrow> nat \<Rightarrow> bool" where "sq x y \<longleftrightarrow> x mod 5 = y mod 5"
definition su :: "unit \<Rightarrow> nat \<Rightarrow> bool" where "su G x \<longleftrightarrow> x mod 5 = 0"
definition sn :: "nat \<Rightarrow> nat \<Rightarrow> bool" where "sn G x \<longleftrightarrow> x mod 5 = 0"

ML \<open>
fun unrelated_simp ctxt name =
  let
    val ctxt' = fold Simplifier.add_simp @{thms sq_def su_def sn_def} ctxt;
    fun one (typ, t) =
      let
        val st = Goal.init (Thm.cterm_of ctxt' t);
        val r =
          (case Seq.pull (asm_full_simp_tac ctxt' 1 st) of
            NONE => "simp fails"
          | SOME (st', _) =>
              if Thm.no_prems st' then "proved"
              else "left: " ^ Extended_Cong_Test.term_text ctxt' (Thm.prop_of st'));
      in Extended_Cong_Test.check_text (name ^ ", G :: " ^ typ) "proved" r end;
  in
    List.app one
      [("unit", \<^prop>\<open>G = G' \<Longrightarrow> sq x x' \<Longrightarrow> su G x = su G' x'\<close>),
       ("nat", \<^prop>\<open>G = G' \<Longrightarrow> sq x x' \<Longrightarrow> sn G x = sn G' x'\<close>)]
  end;
val _ =
  Extended_Cong_Test.check "no relation registered" (not (Cong_Entailment.has_relations \<^context>))
    (K "a relation is registered");
val _ = unrelated_simp \<^context> "no relation registered";
\<close>

definition sr :: "nat \<Rightarrow> nat \<Rightarrow> bool" where "sr x y \<longleftrightarrow> x mod 2 = y mod 2"

lemma sr_refl: "sr x x" and sr_trans: "sr x y \<Longrightarrow> sr y z \<Longrightarrow> sr x z"
  by (simp_all add: sr_def)

declare sr_trans [trans]
declare sr_refl [cong "sr"]

ML \<open>unrelated_simp \<^context> "sr registered"\<close>

end
