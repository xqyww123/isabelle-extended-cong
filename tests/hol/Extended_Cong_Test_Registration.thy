(* A pattern that overlaps a registered one: inside a locale, the instance eqs H of the registered
   eqs ?G is registered again, without an error, and the simplifier works with it there.
   Statements declared [simp] before their relation is registered become its rules at the
   registration, also in a locale and its interpretation.  Any failing check fails the build. *)

theory Extended_Cong_Test_Registration
  imports Extended_Cong_Test_Relations
begin

locale overlap = fixes H :: mstr
begin

lemma eqs_refl_H: "eqs H x x"
  by (rule eqs_refl)

ML \<open>
local
  open Extended_Cong_Test;
in
  val _ =
    check_text "the overlapping pattern eqs H registered in the locale: no error" "(no error)"
      (error_text (fn () => declare_in \<^context> "cong \"eqs H\"" @{thm eqs_refl_H}));
end
\<close>

declare eqs_refl_H [cong "eqs H"]

ML \<open>
local
  open Extended_Cong_Test;
  val ctxt =
    declare_in \<^context> "cong \"eqs G\"" @{thm mults_M} |> Simplifier.add_simps @{thms mults_unit};
in
  val _ =
    check "a statement of eqs H is read" (is_some (Cong_Entailment.read_statement ctxt
      \<^prop>\<open>eqs H a b\<close>)) (K "not read");
  val _ = probe "rewriting at eqs H in the locale" ctxt
    \<^term>\<open>eqs H (mults H a (ones H)) z\<close> (SOME \<^term>\<open>eqs H a z\<close>) [];
end
\<close>

end

text \<open>Statements declared [simp] before their relation is registered: the registration gives
  their rules of the relation, as a declaration after it would.  \<open>bf_bq\<close> is a whole statement,
  \<open>bh_bq\<close> a part of a conjunction, \<open>bk_bq\<close> deleted before the registration.\<close>

definition bq :: "mstr \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where "bq G x y \<longleftrightarrow> x mod 4 = y mod 4"
definition bf :: "int \<Rightarrow> int" where "bf x = x + 4"
definition bh :: "int \<Rightarrow> int" where "bh x = x + 4"
definition bk :: "int \<Rightarrow> int" where "bk x = x + 4"

lemma bf_bq [simp]: "bq G (bf x) x"
  and bh_bq [simp]: "bq G (bh x) x \<and> okp x"
  and bk_bq [simp]: "bq G (bk x) x"
  by (simp_all add: bq_def bf_def bh_def bk_def okp_def)

declare bk_bq [simp del]

lemma bq_refl: "bq G x x"
  and bq_trans [trans]: "bq G x y \<Longrightarrow> bq G y z \<Longrightarrow> bq G x z"
  and bq_cong: "G = G' \<Longrightarrow> bq G x x' \<Longrightarrow> bq G y y' \<Longrightarrow> bq G x y = bq G' x' y'"
  by (simp_all add: bq_def)

declare bq_refl [cong "bq G"] bq_cong [cong "bq G"]

ML \<open>
local
  open Extended_Cong_Test;
  val ctxt = \<^context>;
in
  val _ = probe "a statement declared [simp] before the registration rewrites by bq" ctxt
    \<^term>\<open>bq kK (bf (atm 5)) (atm 2)\<close> (SOME \<^term>\<open>bq kK (atm 5) (atm 2)\<close>) [];
  val _ = probe "so does a part of a conjunction" ctxt
    \<^term>\<open>bq kK (bh (atm 5)) (atm 2)\<close> (SOME \<^term>\<open>bq kK (atm 5) (atm 2)\<close>) [];
  val _ = probe "a statement deleted before the registration does not" ctxt
    \<^term>\<open>bq kK (bk (atm 5)) (atm 2)\<close> (SOME \<^term>\<open>bq kK (bk (atm 5)) (atm 2)\<close>) [];
  val _ = probe "simp del after the registration removes the rule"
    (Simplifier.del_simp @{thm bf_bq} ctxt)
    \<^term>\<open>bq kK (bf (atm 5)) (atm 2)\<close> (SOME \<^term>\<open>bq kK (bf (atm 5)) (atm 2)\<close>) [];
  fun bf_rules ctxt' =
    #relation_simps (Raw_Simplifier.dest_extended (Simplifier.simpset_of ctxt'))
    |> filter (fn (_, th) =>
        Term.exists_Const (fn (c, _) => c = \<^const_name>\<open>bf\<close>) (Thm.prop_of th))
    |> length;
  val _ = check_text "declared again after the registration: still one rule" "1"
    (string_of_int (bf_rules (Simplifier.add_simp @{thm bf_bq} ctxt)));
end
\<close>

text \<open>In a locale: the statement declared [simp] before the registration; an interpretation
  replays both in this order.\<close>

definition br :: "mstr \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where "br G x y \<longleftrightarrow> x mod 4 = y mod 4"

locale bl = fixes H :: mstr
begin

lemma bf_br [simp]: "br H (bf x) x"
  by (simp add: br_def bf_def)

lemma br_refl: "br H x x"
  and br_trans [trans]: "br H x y \<Longrightarrow> br H y z \<Longrightarrow> br H x z"
  and br_cong: "br H x x' \<Longrightarrow> br H y y' \<Longrightarrow> br H x y = br H x' y'"
  by (simp_all add: br_def)

declare br_refl [cong "br H"] br_cong [cong "br H"]

ML \<open>
  Extended_Cong_Test.probe "in the locale: a statement declared [simp] before the registration"
    \<^context> \<^term>\<open>br H (bf (atm 5)) (atm 2)\<close> (SOME \<^term>\<open>br H (atm 5) (atm 2)\<close>) []
\<close>

end

interpretation bl kK .

ML \<open>
  Extended_Cong_Test.probe "the interpretation replays the statement and the registration"
    \<^context> \<^term>\<open>br kK (bf (atm 5)) (atm 2)\<close> (SOME \<^term>\<open>br kK (atm 5) (atm 2)\<close>) []
\<close>

end
