(* An equality written in [cong "R"] against one that a morphism produces, on Pure alone: the
   locale wl has a relation parameter wr with values in prop, registered and used by extended
   rules declared [cong "wr"], and an ordinary rule about its parameter wm declared
   [cong "(\<equiv>)"].  The interpretation that instantiates wr by \<equiv> registers nothing for the copies
   of the extended rules and registers the copy of the ordinary rule; the one that instantiates
   wr by a registered relation keeps the extended rules.  Any failing check fails the build. *)

theory Extended_Cong_Test_Pure_Written_Equality
  imports Extended_Cong_Test_Pure_Relations
begin

ML \<open>
(*the rules of head c: how many ordinary and extended, and whether c is in the weak list*)
fun written_equality_rules ctxt c =
  "ordinary " ^ string_of_int (length (Extended_Cong_Test.ordinary_congs ctxt c)) ^
  ", extended " ^ string_of_int (length (Extended_Cong_Test.extended_congs ctxt c)) ^
  ", weak " ^ Value.print_bool (Extended_Cong_Test.is_weak ctxt c);

fun check_written_equality ctxt name c expected =
  Extended_Cong_Test.check_text (name ^ " -- " ^ c) expected (written_equality_rules ctxt c);
\<close>

consts wf :: "i \<Rightarrow> i" wp :: "i \<Rightarrow> prop" wk1 :: "i \<Rightarrow> i" wk2 :: "i \<Rightarrow> i"

locale wl =
  fixes wr :: "i \<Rightarrow> i \<Rightarrow> prop" and wm :: "i \<Rightarrow> i"
  assumes wr_refl: "PROP wr x x"
    and wr_trans: "PROP wr x y \<Longrightarrow> PROP wr y u \<Longrightarrow> PROP wr x u"
    and wf_wr: "PROP wr x x' \<Longrightarrow> PROP wr (wf x) (wf x')"
    and wp_to: "PROP wr x x' \<Longrightarrow> PROP wp x \<Longrightarrow> PROP wp x'"
    and wp_from: "PROP wr x x' \<Longrightarrow> PROP wp x' \<Longrightarrow> PROP wp x"
begin

text \<open>The rules with an equality conclusion are lemmas: as assumptions, the introduction proof
  of the locale predicate (\<open>rewrite_goals_tac\<close>, which rewrites by premises) fails on them in
  Pure.\<close>

lemma wp_wr: assumes "PROP wr x x'" shows "PROP wp x \<equiv> PROP wp x'"
proof (rule equal_intr_rule)
  show "PROP wp x'" if "PROP wp x" using assms that by (rule wp_to)
  show "PROP wp x" if "PROP wp x'" using assms that by (rule wp_from)
qed

lemma wm_eq: assumes "x \<equiv> x'" shows "wm x \<equiv> wm x'"
  unfolding assms by (rule reflexive)

declare wr_trans [trans]
declare wr_refl [cong "wr"]
declare wf_wr [cong "wr"] wp_wr [cong "wr"]
declare wm_eq [cong "(\<equiv>)"]

ML \<open>
val _ = check_written_equality \<^context> "in the locale, wf_wr [cong \"wr\"]"
  "Extended_Cong_Test_Pure_Written_Equality.wf" "ordinary 0, extended 1, weak false";
val _ = check_written_equality \<^context> "in the locale, wp_wr [cong \"wr\"]"
  "Extended_Cong_Test_Pure_Written_Equality.wp" "ordinary 0, extended 1, weak false";
val _ = check_written_equality \<^context> "in the locale, wm_eq [cong \"(\<equiv>)\"]" "wm"
  "ordinary 1, extended 0, weak false";
\<close>

end

interpretation Q: wl "(\<equiv>) :: i \<Rightarrow> i \<Rightarrow> prop" wk1
proof unfold_locales
  show "x \<equiv> x" for x :: i by (rule reflexive)
  show "x \<equiv> u" if "x \<equiv> y" and "y \<equiv> u" for x y u :: i unfolding that by (rule reflexive)
  show "wf x \<equiv> wf x'" if "x \<equiv> x'" for x x' :: i unfolding that by (rule reflexive)
  show "PROP wp x'" if "x \<equiv> x'" and "PROP wp x" for x x' :: i
    using that(2) unfolding that(1) .
  show "PROP wp x" if "x \<equiv> x'" and "PROP wp x'" for x x' :: i
    unfolding that(1) by (rule that(2))
qed

ML \<open>
val _ = check_written_equality \<^context> "after Q (wr := \<equiv>), from wf_wr"
  "Extended_Cong_Test_Pure_Written_Equality.wf" "ordinary 0, extended 0, weak false";
val _ = check_written_equality \<^context> "after Q, from wp_wr"
  "Extended_Cong_Test_Pure_Written_Equality.wp" "ordinary 0, extended 0, weak false";
val _ = check_written_equality \<^context> "after Q, from wm_eq [cong \"(\<equiv>)\"]"
  "Extended_Cong_Test_Pure_Written_Equality.wk1" "ordinary 1, extended 0, weak false";
\<close>

axiomatization wq :: "i \<Rightarrow> i \<Rightarrow> prop" where
  wq_refl: "PROP wq x x" and wq_trans: "PROP wq x y \<Longrightarrow> PROP wq y u \<Longrightarrow> PROP wq x u" and
  wf_wq: "PROP wq x x' \<Longrightarrow> PROP wq (wf x) (wf x')" and
  wp_wq_to: "PROP wq x x' \<Longrightarrow> PROP wp x \<Longrightarrow> PROP wp x'" and
  wp_wq_from: "PROP wq x x' \<Longrightarrow> PROP wp x' \<Longrightarrow> PROP wp x"

interpretation P: wl wq wk2
proof unfold_locales
  show "PROP wq x x" for x by (rule wq_refl)
  show "PROP wq x u" if "PROP wq x y" and "PROP wq y u" for x y u by (rule wq_trans [OF that])
  show "PROP wq (wf x) (wf x')" if "PROP wq x x'" for x x' by (rule wf_wq [OF that])
  show "PROP wp x'" if "PROP wq x x'" and "PROP wp x" for x x' by (rule wp_wq_to [OF that])
  show "PROP wp x" if "PROP wq x x'" and "PROP wp x'" for x x' by (rule wp_wq_from [OF that])
qed

ML \<open>
val _ = check_written_equality \<^context> "after P (wr := wq), from wf_wr"
  "Extended_Cong_Test_Pure_Written_Equality.wf" "ordinary 0, extended 1, weak false";
val _ = check_written_equality \<^context> "after P, from wp_wr"
  "Extended_Cong_Test_Pure_Written_Equality.wp" "ordinary 0, extended 1, weak false";
val _ = check_written_equality \<^context> "after P, from wm_eq [cong \"(\<equiv>)\"]"
  "Extended_Cong_Test_Pure_Written_Equality.wk2" "ordinary 1, extended 0, weak false";
val _ = check_written_equality \<^context> "after P, wk1 still"
  "Extended_Cong_Test_Pure_Written_Equality.wk1" "ordinary 1, extended 0, weak false";
\<close>

text \<open>\<open>[cong "_"]\<close>: the term its argument arrives as, which must not be the mark of a written
  equality; and what the declaration does on rs_cong.\<close>

ML \<open>
local
  open Extended_Cong_Test;
  val ctxt = \<^context>;
  val src = map Token.init_assignable (attribute_src ctxt "cong \"_\"");
  (*the attribute parses its arguments when it is applied*)
  val _ =
    Exn.capture (fn () =>
      Thm.attribute_declaration (Attrib.attribute ctxt src) @{thm rs_cong} (Context.Proof ctxt)) ();
  val arrived =
    (case Token.get_value (Token.closure (nth src 1)) of
      SOME (Token.Term t) => t
    | _ => error "cong \"_\": no term");
  val out = outcome (fn () => declare \<^theory> "cong \"_\"" @{thms rs_cong});
in
val _ =
  check "[cong \"_\"] does not arrive as the mark of a written equality"
    (not (Term.is_dummy_pattern arrived)) (fn () => ML_Syntax.print_term arrived);
val _ =
  check "[cong \"_\"] on rs_cong: not the refusal of [cong]"
    (not (String.isPrefix "ERROR: This congruence rule rewrites" out)) (fn () => out);
end;
\<close>

end
