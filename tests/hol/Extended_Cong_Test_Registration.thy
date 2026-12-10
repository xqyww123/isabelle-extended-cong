(* A pattern that overlaps a registered one: inside a locale, the instance eqs H of the registered
   eqs ?G is registered again, without an error, and the simplifier works with it there.  Any
   failing check fails the build. *)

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

end
