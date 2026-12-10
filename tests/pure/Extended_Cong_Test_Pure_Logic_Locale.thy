(* The locale gl in the minimal object logic: the relation parameter eqs registered in the locale,
   and five rules (assumptions here, as the logic cannot prove them):
   E: the relation's own rule, conclusion an equality, [cong "eqs G"];
   P: conclusion an equality, [cong "eqs G"];
   Q: conclusion an equality, [cong "eqs G"], a second head;
   M: conclusion eqs G, [cong "eqs G"];
   H: an ordinary rule, [cong].
   The checks: the rules of each head in the locale.  Any failing check fails the build. *)

theory Extended_Cong_Test_Pure_Logic_Locale
  imports Extended_Cong_Test_Pure_Logic
begin

locale gl =
  fixes eqs :: "'g \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> o"
    and mult :: "'g \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a"
    and pp :: "'g \<Rightarrow> 'a \<Rightarrow> o"
    and qq :: "'g \<Rightarrow> 'a \<Rightarrow> o"
    and hh :: "'a \<Rightarrow> 'a \<Rightarrow> 'a"
  assumes eqs_refl: "eqs G x x"
    and eqs_trans: "eqs G x y \<Longrightarrow> eqs G y z \<Longrightarrow> eqs G x z"
    and E: "G \<doteq> G' \<Longrightarrow> eqs G x x' \<Longrightarrow> eqs G y y' \<Longrightarrow> eqs G x y \<doteq> eqs G' x' y'"
    and M: "G \<doteq> G' \<Longrightarrow> eqs G x x' \<Longrightarrow> eqs G y y' \<Longrightarrow> eqs G (mult G x y) (mult G' x' y')"
    and P: "G \<doteq> G' \<Longrightarrow> eqs G x x' \<Longrightarrow> pp G x \<doteq> pp G' x'"
    and Q: "G \<doteq> G' \<Longrightarrow> eqs G x x' \<Longrightarrow> qq G x \<doteq> qq G' x'"
    and H: "x \<doteq> x' \<Longrightarrow> hh x y \<doteq> hh x' y"
begin

declare eqs_trans [trans]
declare eqs_refl [cong "eqs G"]
declare E [cong "eqs G"]
declare P [cong "eqs G"]
declare Q [cong "eqs G"]
declare M [cong "eqs G"]
declare H [cong]

ML \<open>
local
  val chk = Extended_Cong_Test.check_table \<^context>;
in
  val _ = chk "in the locale gl, E [cong \"eqs G\"]" "eqs"
    "ordinary: none / extended: \<lbrakk>?G \<equiv> ?G'; eqs ?G ?x ?x'; eqs ?G ?y ?y'\<rbrakk> \<Longrightarrow> \
    \eqs ?G ?x ?y \<equiv> eqs ?G' ?x' ?y' / weak: false";
  val _ = chk "in the locale gl, P [cong \"eqs G\"]" "pp"
    "ordinary: none / extended: \<lbrakk>?G \<equiv> ?G'; eqs ?G ?x ?x'\<rbrakk> \<Longrightarrow> pp ?G ?x \<equiv> pp ?G' ?x' / \
    \weak: false";
  val _ = chk "in the locale gl, Q [cong \"eqs G\"]" "qq"
    "ordinary: none / extended: \<lbrakk>?G \<equiv> ?G'; eqs ?G ?x ?x'\<rbrakk> \<Longrightarrow> qq ?G ?x \<equiv> qq ?G' ?x' / \
    \weak: false";
  val _ = chk "in the locale gl, M [cong \"eqs G\"]" "mult"
    "ordinary: none / extended: \<lbrakk>?G \<equiv> ?G'; eqs ?G ?x ?x'; eqs ?G ?y ?y'\<rbrakk> \<Longrightarrow> \
    \eqs ?G (mult ?G ?x ?y) (mult ?G' ?x' ?y') / weak: false";
  val _ = chk "in the locale gl, H [cong], ordinary" "hh"
    "ordinary: ?x \<equiv> ?x' \<Longrightarrow> hh ?x ?y \<equiv> hh ?x' ?y / extended: none / weak: true";
end
\<close>

end

end
