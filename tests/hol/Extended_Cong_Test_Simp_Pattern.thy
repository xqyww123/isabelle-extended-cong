(* Simp rules by a pattern (generic_mksimps) for rules of relations: what a pattern for the left
   side of a rule a R b selects, one for a R b, for a R b \<equiv> True and for an equation, with and
   without conditions; deletion; and a registration after the deletion of one of the two rules
   that a R b gives.  Any failing check fails the build. *)

theory Extended_Cong_Test_Simp_Pattern
  imports Extended_Cong_Test_Base
begin

definition md :: "nat \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where "md n x y \<longleftrightarrow> True"
definition le2 :: "int \<Rightarrow> int \<Rightarrow> bool" where "le2 x y \<longleftrightarrow> True"
definition imp2 :: "bool \<Rightarrow> bool \<Rightarrow> bool" where "imp2 p q \<longleftrightarrow> (p \<longrightarrow> q)"
definition fm :: "int \<Rightarrow> int" where "fm x = 0"
definition gm :: "int \<Rightarrow> int" where "gm x = 0"
definition cm :: "int \<Rightarrow> bool" where "cm x \<longleftrightarrow> True"

lemma md_refl: "md n x x" and md_trans [trans]: "md n x y \<Longrightarrow> md n y z \<Longrightarrow> md n x z"
  and le2_refl: "le2 x x" and le2_trans [trans]: "le2 x y \<Longrightarrow> le2 y z \<Longrightarrow> le2 x z"
  and imp2_refl: "imp2 p p" and imp2_trans [trans]: "imp2 p q \<Longrightarrow> imp2 q r \<Longrightarrow> imp2 p r"
  by (simp_all add: md_def le2_def imp2_def)

lemma m5: "md 5 (fm x) 1" and m7: "md 7 (fm x) 2" and mc: "cm x \<Longrightarrow> md 5 (fm x) 3"
  and lf: "le2 (fm x) 4" and eq: "fm x = gm x" and other: "md 5 (gm x) 1"
  and im: "imp2 (md 5 (fm 6) 0) (cm 6)"
  by (simp_all add: md_def le2_def imp2_def cm_def fm_def gm_def)

ML \<open>
local
  open Extended_Cong_Test;
  val registered = \<^context>
    |> fold (fn (text, th) => fn ctxt => declare_in ctxt text th)
      [("cong \"md n\"", @{thm md_refl}), ("cong \"le2\"", @{thm le2_refl}), ("cong \"imp2\"", @{thm imp2_refl})]
    |> put_simpset HOL_basic_ss;
  val rules =
    [("m5", @{thm m5}), ("m7", @{thm m7}), ("mc", @{thm mc}), ("lf", @{thm lf}), ("eq", @{thm eq}),
     ("other", @{thm other}), ("im", @{thm im}), ("refl", @{thm md_refl})];
  fun add names = Simplifier.add_simps (map (fn n => the (AList.lookup (op =) rules n)) names);
  val ctxt = registered |> add (remove (op =) "refl" (map #1 rules));

  (*a rule by the name of its theorem; the rule a R b \<equiv> True with a star*)
  fun shown (_, th) =
    let
      val concl = Logic.strip_imp_concl (Thm.prop_of th);
      fun rule_of t =
        find_first (fn (_, th') =>
          Pattern.equiv \<^theory> (t, Logic.strip_imp_concl (Thm.prop_of th'))) rules |> Option.map #1;
    in
      (case concl of
        \<^Const_>\<open>Pure.eq _ for t \<^Const_>\<open>True\<close>\<close> =>
          Option.map (suffix "*") (rule_of (HOLogic.mk_Trueprop t))
      | \<^Const_>\<open>Pure.eq _ for t u\<close> => rule_of (HOLogic.mk_Trueprop (HOLogic.mk_eq (t, u)))
      | _ => rule_of concl)
      |> the_default (Syntax.string_of_term \<^context> concl)
    end;
  fun names ths = commas (sort_strings (map shown ths));
  val read = Simplifier.read_simp_pattern;
  fun left c = names (Simplifier.dest_simps (simpset_of c) @ #relation_simps (Raw_Simplifier.dest_extended (simpset_of c)));

  fun select (s, matching, others) =
    let val (found, found') = Simplifier.simps_unifying ctxt (read ctxt s) in
      check_text (s ^ ": matching") matching (names found);
      check_text (s ^ ": others that unify") others (names found');
      check_text (s ^ ": matching alone") matching (names (Simplifier.simps_matching ctxt (read ctxt s)))
    end;
  fun rewrites c t = Thm.term_of (Thm.rhs_of (Simplifier.rewrite c (Thm.cterm_of c t)));
in

val _ = check_text "all rules" "eq, im, im*, lf, lf*, m5, m5*, m7, m7*, mc, mc*, other, other*" (left ctxt);

val _ = List.app select
 [(*the left side: every rule that rewrites it*)
  ("fm _", "eq, lf, m5, m7, mc", ""),
  ("fm 8", "", "eq, lf, m5, m7, mc"),
  (*the statement: the rule of the relation and the rule of \<equiv> that it gives*)
  ("md 5 (fm _) 1", "m5, m5*", ""),
  ("md 5 (fm _) _", "im, m5, m5*, mc, mc*", ""),
  ("md _ (fm _) _", "im, m5, m5*, m7, m7*, mc, mc*", ""),
  ("md 5 _ 1", "m5, m5*, other, other*", ""),
  ("md 9 (fm _) _", "", ""),
  ("md ?n (fm 8) 2", "", "m7, m7*"),
  ("le2 _ _", "lf, lf*", ""),
  (*a rule of a relation whose left side is a statement*)
  ("md 5 (fm _) 0", "im", ""),
  ("imp2 _ _", "im, im*", ""),
  (*only the rule of \<equiv>*)
  ("md 5 (fm _) 1 = True", "m5*", ""),
  ("md 5 (fm _) 1 = _", "m5*", ""),
  ("md _ (fm _) _ = True", "m5*, m7*, mc*", ""),
  (*an equation: no rule of a relation*)
  ("fm _ = _", "eq", ""), ("fm _ = gm _", "eq", ""), ("fm _ = 1", "", ""),
  (*with conditions*)
  ("cm _ \<Longrightarrow> md 5 (fm _) 3", "mc, mc*", ""),
  ("PROP _ \<Longrightarrow> md _ _ _", "mc, mc*", ""),
  ("cm _ \<Longrightarrow> md 5 (fm _) 3 = True", "mc*", ""),
  ("cm _ \<Longrightarrow> md 5 (fm _) 1", "", ""),
  ("cm _ \<Longrightarrow> fm _ = _", "", ""),
  (*a term of another type*)
  ("(_::nat) + 0", "", ""),
  ("_", "eq, im, im*, lf, lf*, m5, m5*, m7, m7*, mc, mc*, other, other*", "")];

val _ =
  let fun deleted s = left (Simplifier.del_simps_matching (read ctxt s) ctxt) in
    check_text "deletion by a statement" "eq, im, im*, lf, lf*, m7, m7*, mc, mc*, other, other*" (deleted "md 5 (fm _) 1");
    check_text "deletion by a left side" "im, im*, lf*, m5*, m7*, mc*, other, other*" (deleted "fm _")
  end;

(*a registration makes rules of a relation from the rules a R b \<equiv> True in the simpset: so the rule
  that was deleted alone, by its left side, comes back*)
val _ =
  let
    fun again s =
      let val c = registered |> add ["m5"] in
        Simplifier.del_simps_matching (read c s) c
        |> (fn c' => declare_in c' "cong \"md n\"" @{thm md_refl}) |> left
      end;
  in
    check_text "a registration after deletion by the left side" "m5, m5*, refl*" (again "fm _");
    check_text "a registration after deletion by the statement" "refl*" (again "md 5 (fm _) 1")
  end;

end
\<close>

end
