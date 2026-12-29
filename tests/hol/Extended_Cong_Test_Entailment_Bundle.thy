(* An entailment rule included from a bundle is used as one declared in the theory; without the
   bundle no rule connects the shapes of the two relations, so the engine is not asked and the
   condition is not proved.  print_simpset lists the stored entailment rules in a
   section of its own, only when there is one.  Any failing check fails the build. *)

theory Extended_Cong_Test_Entailment_Bundle
  imports Extended_Cong_Test_Entailment_Base
begin

bundle e_one = rk1_rk [cong entailment]
bundle e_one_del = rk1_rk [cong entailment del]

ML \<open>
local
  open Entailment_Test;
in
val _ =
  rewrite "hk2, the entailment rule from a bundle"
    (cfg ["e_one", "b_wr", "b_hk2", "b_step", "b_pk"] NONE) \<^context>
    \<^term>\<open>wr G0 (hk2 G0 a1)\<close> (To \<^term>\<open>wr G0 (hk2 G0 a2)\<close>) (counts (1, 2, 0, 0, 1, 0, 0, 1));
val _ =
  rewrite "hk2 without the bundle of the entailment rule"
    (cfg ["b_wr", "b_hk2", "b_step", "b_pk"] NONE) \<^context>
    \<^term>\<open>wr G0 (hk2 G0 a1)\<close> Same (counts (4, 1, 1, 0, 0, 0, 1, 0));
end
\<close>

ML \<open>
local
  open Extended_Cong_Test;
  fun printed ctxt = plain (Pretty.string_of (Simplifier.pretty_simpset false ctxt));
  val heading = String.isSubstring "entailment rules:";
  val with_rule = include_bundles ["e_one"] \<^context>;
  val rule = thm_text with_rule @{thm rk1_rk};
  val text = printed with_rule;
in
val _ = check "print_simpset: no section of entailment rules without one"
  (not (heading (printed \<^context>))) (K "the section is printed");
val _ = check "print_simpset: the entailment rule from a bundle in its section"
  (heading text andalso String.isSubstring rule text)
  (fn () => "the section or the rule " ^ rule ^ " is not printed");
val _ = check "print_simpset: the entailment rule deleted, no section"
  (not (heading (printed (include_bundles ["e_one", "e_one_del"] \<^context>))))
  (K "the section is printed");
end
\<close>

end
