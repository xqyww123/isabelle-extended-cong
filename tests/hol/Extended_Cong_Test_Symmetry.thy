(* The symmetry rule that a registration finds and stores: without conditions, conditions after or
   before the premise, conditions on the related terms, the later of two fitting rules, none for a
   rule about one instance only, none at all; a [sym] rule declared after the registration, then
   the registration made again; a pattern whose parameter has another normal form; the converse of
   a relation with a symmetry rule.  Any failing check fails the build. *)

theory Extended_Cong_Test_Symmetry
  imports Extended_Cong_Test_Symmetry_Base
begin

text \<open>A pattern whose parameter has another normal form with the same variable.\<close>

definition sn :: "mstr \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where "sn G x y \<longleftrightarrow> x mod 4 = y mod 4"

lemma sn_refl: "sn (fst (G, G)) x x"
  by (simp add: sn_def)

lemma sn_trans [trans]: "sn G x y \<Longrightarrow> sn G y z \<Longrightarrow> sn G x z"
  by (simp add: sn_def)

lemma sn_sym [sym]: "sn G x y \<Longrightarrow> sn G y x"
  by (simp add: sn_def)

lemma ca_sn: "sn kK (ca (Su n)) (cb n)"
  by (simp add: sn_def ca_def cb_def)

declare sn_refl [cong "sn (fst (G, G))"]

ML \<open>
local
  open Extended_Cong_Test;
  val ctxt0 = \<^context>;
  val cs = [\<^const_name>\<open>ca\<close>, \<^const_name>\<open>cb\<close>];
  fun symmetry_is name ctxt s expected = check_rule name ctxt (symmetry_of ctxt s) expected;
  val both = Extended_Cong_Test_HOL.both;
in

val _ = symmetry_is "a symmetry rule without conditions" ctxt0 "sa kK a b"
  (SOME "sa kK l r \<Longrightarrow> sa kK r l");
val _ = symmetry_is "the same for another instance of the pattern" ctxt0 "sa hH a b"
  (SOME "sa hH l r \<Longrightarrow> sa hH r l");
val _ = symmetry_is "the condition after the premise" ctxt0 "sb kK a b"
  (SOME "sb kK l r \<Longrightarrow> mmon kK \<Longrightarrow> sb kK r l");
val _ = symmetry_is "the condition before the premise: the premise comes first" ctxt0
  "sc kK a b" (SOME "sc kK l r \<Longrightarrow> mmon kK \<Longrightarrow> sc kK r l");
val _ = symmetry_is "conditions on the related terms are taken" ctxt0 "sd kK a b"
  (SOME "sd kK l r \<Longrightarrow> okp l \<Longrightarrow> okp r \<Longrightarrow> sd kK r l");
val _ = symmetry_is "of two fitting rules the later" ctxt0 "se kK a b"
  (SOME "se kK l r \<Longrightarrow> pP 0 \<Longrightarrow> se kK r l");
val _ = symmetry_is "a rule for one instance does not fit the pattern" ctxt0 "sg kK a b" NONE;
val _ = symmetry_is "no rule: registered, without a symmetry rule" ctxt0 "sh kK a b" NONE;
val _ = check_rewrite "the relation without a symmetry rule is used as before"
  Simplifier.rewrite 2000 (add_simps [@{thm ca_sh}] ctxt0) "sh kK (ca (Su n)) z"
  (SOME "sh kK (cb n) z");

(*[sym] after the registration; then the reflexivity theorem declared again*)
val ctxt1 = attribute_on Calculation.sym_add @{thm sh_sym} ctxt0;
val _ = symmetry_is "a [sym] rule declared after the registration is not seen" ctxt1
  "sh kK a b" NONE;
val _ = check_text "so simp flip: is still refused"
  (no_symmetry_text ^ "sh kK (ca (Su n)) (cb n)")
  (error_text (fn () => flip @{thm ca_sh} ctxt1));
val ctxt2 = declare_in ctxt1 "cong \"sh G\"" @{thm sh_refl};
val _ = symmetry_is "registered again: the rule is found" ctxt2 "sh kK a b"
  (SOME "sh kK l r \<Longrightarrow> sh kK r l");
val _ = check_rules "and simp flip: works" (flip @{thm ca_sh} (add_simps [@{thm ca_sh}] ctxt2)) cs
  (both (schematic ctxt0 "sh kK (cb n) (ca (Su n))"));
val ctxt3 = declare_in ctxt2 "cong \"sh G\"" @{thm sh_refl};
val _ = symmetry_is "a third, identical declaration changes nothing" ctxt3 "sh kK a b"
  (SOME "sh kK l r \<Longrightarrow> sh kK r l");
val _ = check_rewrite "the relation registered again is used as before"
  Simplifier.rewrite 2000 (add_simps [@{thm ca_sh}] ctxt3) "sh kK (ca (Su n)) z"
  (SOME "sh kK (cb n) z");
(*registering again without any change of [sym] keeps the absence*)
val _ = symmetry_is "registered again without a [sym] rule: still none"
  (declare_in ctxt0 "cong \"sh G\"" @{thm sh_refl}) "sh kK a b" NONE;

val _ = symmetry_is "an instance in the form the pattern was written in" ctxt0
  "sn (fst (kK, kK)) a b" (SOME "sn (fst (kK, kK)) l r \<Longrightarrow> sn (fst (kK, kK)) r l");
val _ = symmetry_is "an instance in the normal form of the pattern" ctxt0 "sn kK a b"
  (SOME "sn kK l r \<Longrightarrow> sn kK r l");
val _ = check_rules "simp flip: on a rule in the normal form"
  (flip @{thm ca_sn} (add_simps [@{thm ca_sn}] ctxt0)) cs
  (both (schematic ctxt0 "sn kK (cb n) (ca (Su n))"));

val _ = check_text "the converse of a relation with a symmetry rule is still refused"
  "The relation \"\<lambda>x y. sa G y x\" is the converse of the registered relation \"sa G\": \
  \register only one of them"
  (error_text (fn () => declare_in ctxt0 "cong \"\<lambda>x y. sa G y x\"" @{thm sa_refl}));

end
\<close>

end
