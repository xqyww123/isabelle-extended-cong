(* The warning about another walk order is given where the user writes the declaration (here, in
   a locale), and not for the copy that an interpretation makes.  Any failing check fails the
   build. *)

theory Extended_Cong_Test_Walk_Order_Warning
  imports Extended_Cong_Test_Relations
begin

definition lmh :: "mstr \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int" where "lmh G x y = 0"

ML \<open>
(*the warnings that mention the head lmh, from here on, newest first*)
val lmh_warnings = Extended_Cong_Test.listen (String.isSubstring "lmh");
\<close>

locale warn_locale = fixes G0 :: mstr
begin

lemma lmh_rev: "eqs G0 y y' \<Longrightarrow> G0 = G' \<Longrightarrow> eqs G0 x x' \<Longrightarrow> eqs G0 (lmh G0 x y) (lmh G' x' y')"
  by (simp add: lmh_def eqs_def)

declare lmh_rev [cong "eqs G0"]

end

ML \<open>val lmh_in_locale = rev (Synchronized.value lmh_warnings)\<close>

interpretation warn_locale kK .

ML \<open>
local
  val after = rev (Synchronized.value lmh_warnings);
  fun show ws = if null ws then "(none)" else cat_lines ws;
  val expected =
    "The simplifier uses this congruence rule with its premises in another order:\n\
    \\<lbrakk>G0 = G'; eqs G0 y y'; eqs G0 x x'\<rbrakk> \<Longrightarrow> eqs G0 (lmh G0 x y) (lmh G' x' y')";
in
  val _ =
    Extended_Cong_Test.check "the declaration in the locale: one warning, the rule in effect"
      (lmh_in_locale = [expected]) (fn () => "warnings:\n" ^ show lmh_in_locale);
  val _ =
    Extended_Cong_Test.check "the copy of the interpretation: no warning"
      (after = lmh_in_locale) (fn () => "warnings after the interpretation:\n" ^ show after);
end
\<close>

end
