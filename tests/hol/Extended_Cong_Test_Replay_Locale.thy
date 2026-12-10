(* The locale gl: a relation parameter eqs registered in the locale, and five rules about other
   parameters:
   E: the relation's own rule, conclusion an equality, [cong "eqs G"];
   P: conclusion an equality, [cong "eqs G"];
   Q: conclusion an equality, [cong "eqs G"], about a second head;
   M: conclusion eqs G, [cong "eqs G"];
   H: an ordinary rule, [cong].
   The heads of its interpretations; the checks: the rules of each head in the locale.  Any
   failing check fails the build. *)

theory Extended_Cong_Test_Replay_Locale
  imports Extended_Cong_Test_Base
begin

definition gm :: "unit \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where "gm G x y = x + y"
definition gp :: "unit \<Rightarrow> nat \<Rightarrow> bool" where "gp G x \<longleftrightarrow> x = 0"
definition gq :: "unit \<Rightarrow> nat \<Rightarrow> bool" where "gq G x \<longleftrightarrow> x = 1"
definition gh :: "nat \<Rightarrow> nat \<Rightarrow> nat" where "gh x y = x * y"

text \<open>A relation for an interpretation that keeps the rules extended, and heads for it.\<close>

definition req :: "unit \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where "req G x y \<longleftrightarrow> x mod 2 = y mod 2"
definition rm :: "unit \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where "rm G x y = 0"
definition rp :: "unit \<Rightarrow> nat \<Rightarrow> bool" where "rp G x \<longleftrightarrow> True"
definition rq :: "unit \<Rightarrow> nat \<Rightarrow> bool" where "rq G x \<longleftrightarrow> True"
definition rh :: "nat \<Rightarrow> nat \<Rightarrow> nat" where "rh x y = x + y"

lemma req_trans [trans]: "req G x y \<Longrightarrow> req G y z \<Longrightarrow> req G x z"
  by (simp add: req_def)

locale gl =
  fixes eqs :: "'g \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool"
    and mult :: "'g \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a"
    and pp :: "'g \<Rightarrow> 'a \<Rightarrow> bool"
    and qq :: "'g \<Rightarrow> 'a \<Rightarrow> bool"
    and hh :: "'a \<Rightarrow> 'a \<Rightarrow> 'a"
  assumes eqs_refl: "eqs G x x"
    and eqs_sym: "eqs G x y \<Longrightarrow> eqs G y x"
    and eqs_trans: "eqs G x y \<Longrightarrow> eqs G y z \<Longrightarrow> eqs G x z"
    and mult_resp: "eqs G x x' \<Longrightarrow> eqs G y y' \<Longrightarrow> eqs G (mult G x y) (mult G x' y')"
    and pp_resp: "eqs G x x' \<Longrightarrow> pp G x = pp G x'"
    and qq_resp: "eqs G x x' \<Longrightarrow> qq G x = qq G x'"
begin

lemma E: "G = G' \<Longrightarrow> eqs G x x' \<Longrightarrow> eqs G y y' \<Longrightarrow> (eqs G x y) = (eqs G' x' y')"
  by (metis eqs_sym eqs_trans)

lemma M: "G = G' \<Longrightarrow> eqs G x x' \<Longrightarrow> eqs G y y' \<Longrightarrow> eqs G (mult G x y) (mult G' x' y')"
  by (metis mult_resp)

lemma P: "G = G' \<Longrightarrow> eqs G x x' \<Longrightarrow> pp G x = pp G' x'"
  by (metis pp_resp)

lemma Q: "G = G' \<Longrightarrow> eqs G x x' \<Longrightarrow> qq G x = qq G' x'"
  by (metis qq_resp)

lemma H: "x = x' \<Longrightarrow> hh x y = hh x' y"
  by simp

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
