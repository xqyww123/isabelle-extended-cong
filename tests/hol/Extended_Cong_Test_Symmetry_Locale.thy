(* A registration replayed by an interpretation looks the symmetry rule up in the target
   context: found where the locale declares [sym] before [cong "R"].  Any failing check fails the
   build. *)

theory Extended_Cong_Test_Symmetry_Locale
  imports Extended_Cong_Test_Symmetry_Base
begin

locale lrel =
  fixes R :: "int \<Rightarrow> int \<Rightarrow> bool"
  assumes lrefl: "R x x" and ltrans: "R x y \<Longrightarrow> R y z \<Longrightarrow> R x z" and lsym: "R x y \<Longrightarrow> R y x"
begin

declare ltrans [trans]
declare lsym [sym]
declare lrefl [cong "R"]

end

locale lrel2 =
  fixes R :: "int \<Rightarrow> int \<Rightarrow> bool"
  assumes lrefl2: "R x x" and ltrans2: "R x y \<Longrightarrow> R y z \<Longrightarrow> R x z"
    and lsym2: "R x y \<Longrightarrow> R y x"
begin

declare ltrans2 [trans]
declare lrefl2 [cong "R"]
declare lsym2 [sym]

end

definition la :: "int \<Rightarrow> int \<Rightarrow> bool" where "la x y \<longleftrightarrow> x mod 4 = y mod 4"
definition lb :: "int \<Rightarrow> int \<Rightarrow> bool" where "lb x y \<longleftrightarrow> x mod 4 = y mod 4"

lemma ca_la: "la (ca (Su n)) (cb n)" and ca_lb: "lb (ca (Su n)) (cb n)"
  by (simp_all add: la_def lb_def ca_def cb_def)

interpretation A: lrel la
  by unfold_locales (simp_all add: la_def)

interpretation B: lrel2 lb
  by unfold_locales (simp_all add: lb_def)

ML \<open>
local
  open Extended_Cong_Test;
  val ctxt0 = \<^context>;
  val cs = [\<^const_name>\<open>ca\<close>, \<^const_name>\<open>cb\<close>];
  fun symmetry_is name ctxt s expected = check_rule name ctxt (symmetry_of ctxt s) expected;
in

val _ = symmetry_is "[sym] before [cong] in the locale: the instance has its rule" ctxt0
  "la a b" (SOME "la l r \<Longrightarrow> la r l");
val _ = check_rules "and its rules are flipped"
  (flip @{thm ca_la} (add_simps [@{thm ca_la}] ctxt0)) cs
  (Extended_Cong_Test_HOL.both (schematic ctxt0 "la (cb n) (ca (Su n))"));
val _ = symmetry_is "[sym] after [cong] in the locale: the instance has none" ctxt0
  "lb a b" NONE;
val _ = check_text "and its rules are not flipped"
  "This rule of the relation lb cannot be flipped, since the relation was registered without a \
  \symmetry rule: declare the symmetry rule with [sym], then register the relation again:\n\
  \lb (ca (Su n)) (cb n)"
  (error_text (fn () => flip @{thm ca_lb} ctxt0));

end
\<close>

end
