(* simp flip: on theorems that state no relation, in a context without registered relations: the
   rules it removes and adds are those of Isabelle2026 without the feature, recorded here.  The
   same in a context with relations: Extended_Cong_Test_Flip.  Any failing check fails the
   build. *)

theory Extended_Cong_Test_Flip_Equations
  imports Extended_Cong_Test_Base
begin

ML \<open>
structure Flip_Equations =
struct

(*the rules of the simpset, their variables with index 0*)
fun rules ctxt =
  map (fn (_, th) => Term_Subst.zero_var_indexes (Thm.full_prop_of th))
    (#simps (Raw_Simplifier.dest_ss (simpset_of ctxt)));

(*for each theorem: the rules that flip_simp removes and adds, after the theorem was added*)
fun report ctxt0 named_thms =
  maps (fn (name, th) =>
    let
      val ctxt1 =
        ctxt0 |> Context_Position.set_visible false |> Raw_Simplifier.add_simps [th];
      val rules1 = rules ctxt1;
      val rules2 = rules (Raw_Simplifier.flip_simp th ctxt1);
      fun minus xs ys = filter_out (member (op aconv) ys) xs;
      val show = Extended_Cong_Test.term_text ctxt0;
    in
      (name ^ ":") ::
        sort_strings (map (prefix "  removed: " o show) (minus rules1 rules2)) @
        sort_strings (map (prefix "  added: " o show) (minus rules2 rules1))
    end) named_thms;

val thms =
 [("an equation", @{thm length_append}),
  ("an equation whose right side is a variable", @{thm rev_rev_ident}),
  ("a conditional equation", @{thm Suc_diff_Suc}),
  ("a fact that is no equation", @{thm le_refl}),
  ("a conjunction of two equations", @{thm conjI [OF length_append rev_rev_ident]})];

(*what Isabelle2026 without the feature gives*)
val expected =
 ["an equation:",
  "  removed: length (?xs @ ?ys) \<equiv> length ?xs + length ?ys",
  "  added: length ?xs + length ?ys \<equiv> length (?xs @ ?ys)",
  "an equation whose right side is a variable:",
  "  removed: rev (rev ?y) \<equiv> ?y",
  "  added: ?A = rev (rev ?A) \<equiv> True",
  "a conditional equation:",
  "  removed: ?n < ?m \<Longrightarrow> Suc (?m - Suc ?n) \<equiv> ?m - ?n",
  "  added: ?n < ?m \<Longrightarrow> ?m - ?n \<equiv> Suc (?m - Suc ?n)",
  "a fact that is no equation:",
  "  removed: ?n \<le> ?n \<equiv> True",
  "  added: True = (?n \<le> ?n) \<equiv> True",
  "a conjunction of two equations:",
  "  removed: rev (rev ?y) \<equiv> ?y",
  "  added: ?A = rev (rev ?A) \<equiv> True",
  "  added: length ?xs + length ?ys \<equiv> length (?xs @ ?ys)"];

fun check name ctxt =
  Extended_Cong_Test.check_text name (cat_lines expected) (cat_lines (report ctxt thms));

end
\<close>

ML \<open>
val _ =
  Extended_Cong_Test.check "no relation registered" (not (Cong_Entailment.has_relations \<^context>))
    (K "a relation is registered");
val _ = Flip_Equations.check "simp flip: on equations, without relations: as without the feature"
  \<^context>;
\<close>

end
