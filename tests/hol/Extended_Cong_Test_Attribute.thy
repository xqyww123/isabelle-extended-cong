(* The attribute cong: an extended rule whose conclusion is an equality names the relation of a
   rewriting; [cong] and [cong "(=)"] declare ordinary rules only; the replays of
   interpretations, bundles, a later evaluation, the modifier cong:.  Any failing check fails the
   build. *)

theory Extended_Cong_Test_Attribute
  imports Extended_Cong_Test_Replay_Locale
begin

ML \<open>
val attribute_E4 =
  "\<lbrakk>G = G'; eqs G x x'; eqs G y y'\<rbrakk> \<Longrightarrow> eqs G x y = eqs G' x' y'";
val attribute_E4_ext =
  "\<lbrakk>?G \<equiv> ?G'; eqs ?G ?x ?x'; eqs ?G ?y ?y'\<rbrakk> \<Longrightarrow> eqs ?G ?x ?y \<equiv> eqs ?G' ?x' ?y'";
val attribute_declare_eqs =
  "error: This congruence rule rewrites by the relation \"eqs G\": declare it with \
  \[cong \"eqs G\"]:\n";
val attribute_delete_eqs =
  "error: This congruence rule rewrites by the relation \"eqs G\": delete it with \
  \[cong del \"eqs G\"]:\n";
fun check_attribute ctxt name text th c expected =
  Extended_Cong_Test.check_text (name ^ " [" ^ text ^ "]") expected
    (Extended_Cong_Test.try_text ctxt text th c);
fun check_table ctxt name c expected = Extended_Cong_Test.check_table ctxt name c expected;
\<close>


section \<open>Declarations in a locale, and two interpretations\<close>

locale gl4 =
  fixes eqs :: "'g \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool"
    and mult :: "'g \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a"
    and pp :: "'g \<Rightarrow> 'a \<Rightarrow> bool"
    and hh :: "'a \<Rightarrow> 'a \<Rightarrow> 'a"
  assumes eqs4_refl: "eqs G x x"
    and eqs4_sym: "eqs G x y \<Longrightarrow> eqs G y x"
    and eqs4_trans: "eqs G x y \<Longrightarrow> eqs G y z \<Longrightarrow> eqs G x z"
    and mult4_resp: "eqs G x x' \<Longrightarrow> eqs G y y' \<Longrightarrow> eqs G (mult G x y) (mult G x' y')"
    and pp4_resp: "eqs G x x' \<Longrightarrow> pp G x = pp G x'"
begin

lemma E4: "G = G' \<Longrightarrow> eqs G x x' \<Longrightarrow> eqs G y y' \<Longrightarrow> (eqs G x y) = (eqs G' x' y')"
  by (metis eqs4_sym eqs4_trans)

lemma M4: "G = G' \<Longrightarrow> eqs G x x' \<Longrightarrow> eqs G y y' \<Longrightarrow> eqs G (mult G x y) (mult G' x' y')"
  by (metis mult4_resp)

lemma P4: "G = G' \<Longrightarrow> eqs G x x' \<Longrightarrow> pp G x = pp G' x'"
  by (metis pp4_resp)

lemma H4: "x = x' \<Longrightarrow> hh x y = hh x' y"
  by simp

lemma C4: "G = G' \<Longrightarrow> x = x' \<Longrightarrow> pp G x = pp G' x'"
  by simp

declare eqs4_trans [trans]

ML \<open>
val _ =
  let
    val (res, ws) =
      Extended_Cong_Test.collect (fn () =>
        Extended_Cong_Test.try_text \<^context> "cong \"eqs G\"" @{thm E4} "eqs");
  in
    Extended_Cong_Test.check_text "E4, eqs G not registered yet [cong \"eqs G\"]"
      ("accepted; ordinary: none / extended: " ^ attribute_E4_ext ^ " / weak: false\n\
       \WARNING: The simplification cannot work on the relation \"eqs G\": missing reflexivity \
       \theorem")
      (cat_lines (res :: map (prefix "WARNING: ") ws))
  end;
\<close>

declare eqs4_refl [cong "eqs G"]

ML \<open>
val _ = check_attribute \<^context> "E4" "cong" @{thm E4} "eqs" (attribute_declare_eqs ^ attribute_E4);
val _ = check_attribute \<^context> "E4" "cong del" @{thm E4} "eqs" (attribute_delete_eqs ^ attribute_E4);
val _ = check_attribute \<^context> "E4" "cong \"(=)\"" @{thm E4} "eqs"
  (attribute_declare_eqs ^ attribute_E4);
val _ = check_attribute \<^context> "E4" "cong del \"(=)\"" @{thm E4} "eqs"
  (attribute_delete_eqs ^ attribute_E4);
val _ = check_attribute \<^context> "E4" "cong \"eqs G\"" @{thm E4} "eqs"
  ("accepted; ordinary: none / extended: " ^ attribute_E4_ext ^ " / weak: false");
val _ = check_attribute \<^context> "C4, ordinary" "cong \"eqs G\"" @{thm C4} "pp"
  "error: Neither the conclusion nor a rewriting of this rule is a statement of the relation \
  \\"eqs G\":\n\<lbrakk>G = G'; x = x'\<rbrakk> \<Longrightarrow> pp G x = pp G' x'";
val _ = check_attribute \<^context> "M4, concluding eqs G" "cong \"eqs G\"" @{thm M4} "mult"
  "accepted; ordinary: none / extended: \<lbrakk>?G \<equiv> ?G'; eqs ?G ?x ?x'; eqs ?G ?y ?y'\<rbrakk> \<Longrightarrow> \
  \eqs ?G (mult ?G ?x ?y) (mult ?G' ?x' ?y') / weak: false";
val _ = check_attribute \<^context> "H4, ordinary" "cong" @{thm H4} "hh"
  "accepted; ordinary: ?x \<equiv> ?x' \<Longrightarrow> hh ?x ?y \<equiv> hh ?x' ?y / extended: none / weak: true";
\<close>

declare E4 [cong "eqs G"]
declare P4 [cong "eqs G"]
declare M4 [cong "eqs G"]
declare H4 [cong]

end

ML \<open>val attribute_eq_before = Extended_Cong_Test.cong_table \<^context> "HOL.eq"\<close>

interpretation J4: gl4 req rm rp rh
  by unfold_locales (auto simp: req_def rm_def rp_def)

ML \<open>
val _ = check_table \<^context> "J4 (eqs := req), from E4" "Extended_Cong_Test_Replay_Locale.req"
  "ordinary: none / extended: \<lbrakk>?G \<equiv> ?G'; req ?G ?x ?x'; req ?G ?y ?y'\<rbrakk> \<Longrightarrow> \
  \req ?G ?x ?y \<equiv> req ?G' ?x' ?y' / weak: false";
val _ = check_table \<^context> "J4, from P4" "Extended_Cong_Test_Replay_Locale.rp"
  "ordinary: none / extended: \<lbrakk>?G \<equiv> ?G'; req ?G ?x ?x'\<rbrakk> \<Longrightarrow> rp ?G ?x \<equiv> rp ?G' ?x' / \
  \weak: false";
val _ = check_table \<^context> "J4, from H4" "Extended_Cong_Test_Replay_Locale.rh"
  "ordinary: ?x \<equiv> ?x' \<Longrightarrow> rh ?x ?y \<equiv> rh ?x' ?y / extended: none / weak: true";
\<close>

interpretation I4: gl4 "\<lambda>_::unit. (=) :: nat \<Rightarrow> nat \<Rightarrow> bool" gm gp gh
  by unfold_locales (auto simp: gm_def gp_def)

ML \<open>
val _ = check_table \<^context> "I4 (eqs := \<lambda>_. (=)), from E4: as before J4" "HOL.eq"
  attribute_eq_before;
val _ = check_table \<^context> "I4, from P4" "Extended_Cong_Test_Replay_Locale.gp"
  "ordinary: none / extended: none / weak: false";
val _ = check_table \<^context> "I4, from M4" "Extended_Cong_Test_Replay_Locale.gm"
  "ordinary: none / extended: none / weak: false";
val _ = check_table \<^context> "I4, from H4, ordinary" "Extended_Cong_Test_Replay_Locale.gh"
  "ordinary: ?x \<equiv> ?x' \<Longrightarrow> gh ?x ?y \<equiv> gh ?x' ?y / extended: none / weak: true";
\<close>


section \<open>Deletion: \<open>[cong del "eqs G"]\<close> replayed with = keeps the theory's own rule\<close>

locale gl5 =
  fixes eqs :: "'g \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes eqs5_refl: "eqs G x x"
    and eqs5_sym: "eqs G x y \<Longrightarrow> eqs G y x"
    and eqs5_trans: "eqs G x y \<Longrightarrow> eqs G y z \<Longrightarrow> eqs G x z"
begin

lemma E5: "G = G' \<Longrightarrow> eqs G x x' \<Longrightarrow> eqs G y y' \<Longrightarrow> (eqs G x y) = (eqs G' x' y')"
  by (metis eqs5_sym eqs5_trans)

declare eqs5_trans [trans]
declare eqs5_refl [cong "eqs G"]
declare E5 [cong del "eqs G"]

end

lemma eq_left_cong: "x = x' \<Longrightarrow> (x = y) = (x' = y)"
  by simp

declare eq_left_cong [cong]

ML \<open>
val attribute_eq_left = Extended_Cong_Test.cong_table \<^context> "HOL.eq";
val _ = Extended_Cong_Test.check_text "theory with eq_left_cong [cong]: an ordinary rule for HOL.eq"
  "true" (Value.print_bool (not (null (Extended_Cong_Test.ordinary_congs \<^context> "HOL.eq"))));
\<close>

interpretation I5: gl5 "\<lambda>_::unit. (=) :: nat \<Rightarrow> nat \<Rightarrow> bool"
  by unfold_locales auto

ML \<open>
val _ = check_table \<^context> "after I5 of gl5 (E5 [cong del \"eqs G\"])" "HOL.eq" attribute_eq_left;
\<close>

text \<open>The rule has served its purpose. Left in the simpset, it keeps simp from rewriting the
  right-hand side of every equation in the proofs below.\<close>

declare eq_left_cong [cong del]


section \<open>Two relations in one rule; a relation of no rewriting\<close>

locale gl6 =
  fixes eqs :: "'g \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool"
    and rr :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and tt :: "'g \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes eqs6_refl: "eqs G x x"
    and eqs6_sym: "eqs G x y \<Longrightarrow> eqs G y x"
    and eqs6_trans: "eqs G x y \<Longrightarrow> eqs G y z \<Longrightarrow> eqs G x z"
    and rr_refl: "rr x x"
    and rr_trans: "rr x y \<Longrightarrow> rr y z \<Longrightarrow> rr x z"
    and tt_resp: "rr x x' \<Longrightarrow> eqs G y y' \<Longrightarrow> tt G x y = tt G x' y'"
begin

lemma T6: "G = G' \<Longrightarrow> rr x x' \<Longrightarrow> eqs G y y' \<Longrightarrow> tt G x y = tt G' x' y'"
  by (metis tt_resp)

lemma E6: "G = G' \<Longrightarrow> eqs G x x' \<Longrightarrow> eqs G y y' \<Longrightarrow> (eqs G x y) = (eqs G' x' y')"
  by (metis eqs6_sym eqs6_trans)

declare eqs6_trans [trans] rr_trans [trans]
declare eqs6_refl [cong "eqs G"] rr_refl [cong "rr"]

ML \<open>
val attribute_T6 =
  "\<lbrakk>G = G'; rr x x'; eqs G y y'\<rbrakk> \<Longrightarrow> tt G x y = tt G' x' y'";
val attribute_T6_ext =
  "\<lbrakk>?G \<equiv> ?G'; rr ?x ?x'; eqs ?G ?y ?y'\<rbrakk> \<Longrightarrow> tt ?G ?x ?y \<equiv> tt ?G' ?x' ?y'";
val _ = check_attribute \<^context> "T6, the first rewriting not at an equality" "cong" @{thm T6} "tt"
  ("error: This congruence rule rewrites by the relation rr: declare it with [cong \"rr\"]:\n" ^
    attribute_T6);
val _ = check_attribute \<^context> "T6, the relation of the first rewriting" "cong \"rr\"" @{thm T6} "tt"
  ("accepted; ordinary: none / extended: " ^ attribute_T6_ext ^ " / weak: false");
val _ = check_attribute \<^context> "T6, the relation of another rewriting" "cong \"eqs G\"" @{thm T6} "tt"
  ("accepted; ordinary: none / extended: " ^ attribute_T6_ext ^ " / weak: false");
val _ = check_attribute \<^context> "E6, a registered relation of no rewriting" "cong \"rr\"" @{thm E6} "eqs"
  ("error: Neither the conclusion nor a rewriting of this rule is a statement of the relation \
   \rr:\n\<lbrakk>G = G'; eqs G x x'; eqs G y y'\<rbrakk> \<Longrightarrow> eqs G x y = eqs G' x' y'");
\<close>

end


section \<open>Bundles, a later evaluation, the modifier\<close>

definition breq :: "unit \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where "breq G x y \<longleftrightarrow> x mod 3 = y mod 3"

lemma breq_refl: "breq G x x" and breq_trans: "breq G x y \<Longrightarrow> breq G y z \<Longrightarrow> breq G x z"
  by (simp_all add: breq_def)

declare breq_trans [trans]
declare breq_refl [cong "breq G"]

lemma ER: "G = G' \<Longrightarrow> breq G x x' \<Longrightarrow> breq G y y' \<Longrightarrow> breq G x y = breq G' x' y'"
  unfolding breq_def by simp

ML \<open>
val attribute_ER_ext =
  "\<lbrakk>?G \<equiv> ?G'; breq ?G ?x ?x'; breq ?G ?y ?y'\<rbrakk> \<Longrightarrow> \
  \breq ?G ?x ?y \<equiv> breq ?G' ?x' ?y'";
val _ =
  Extended_Cong_Test.check_text "bundle b = ER [cong], at its definition"
    ("error: This congruence rule rewrites by the relation \"breq G\": declare it with \
     \[cong \"breq G\"]:\n\<lbrakk>G = G'; breq G x x'; breq G y y'\<rbrakk> \<Longrightarrow> \
     \breq G x y = breq G' x' y'")
    (Extended_Cong_Test.try_theory \<^theory>
      (Bundle.bundle_cmd {open_bundle = false}
        (\<^binding>\<open>attribute_b\<close>, [(Facts.named "ER", [Token.make_src ("cong", Position.none) []])])
        []));
val _ = check_table \<^context> "the theory, before unbundle" "Extended_Cong_Test_Attribute.breq"
  "ordinary: none / extended: none / weak: false";
val _ = Extended_Cong_Test.check_text "the modifier cong: on ER (unchanged)"
  ("accepted; ordinary: none / extended: " ^ attribute_ER_ext ^ " / weak: false")
  (Extended_Cong_Test.try_modifier \<^context> "cong :" @{thm ER} "Extended_Cong_Test_Attribute.breq");
\<close>

bundle attribute_b2 = ER [cong "breq G"]

unbundle attribute_b2

ML \<open>
val _ = check_table \<^context> "after unbundle of ER [cong \"breq G\"]" "Extended_Cong_Test_Attribute.breq"
  ("ordinary: none / extended: " ^ attribute_ER_ext ^ " / weak: false");
\<close>

text \<open>A rule ordinary at its declaration that reads as extended at a later evaluation: the
  bundle is defined before its relation ql is registered.\<close>

definition ql :: "nat \<Rightarrow> nat \<Rightarrow> bool" where "ql x y \<longleftrightarrow> x mod 5 = y mod 5"
definition qf :: "unit \<Rightarrow> nat \<Rightarrow> bool" where "qf G x \<longleftrightarrow> x mod 5 = 0"

lemma ql_refl: "ql x x" and ql_trans: "ql x y \<Longrightarrow> ql y z \<Longrightarrow> ql x z"
  and QR: "G = G' \<Longrightarrow> ql x x' \<Longrightarrow> qf G x = qf G' x'"
  unfolding ql_def qf_def by simp_all

bundle attribute_b3 = QR [cong]

declare ql_trans [trans]
declare ql_refl [cong "ql"]

ML \<open>
(*the bundle named s, included positively*)
fun attribute_bundle ctxt s = Bundle.check_name ctxt ((true, Position.none), (s, Position.none));
(*unbundle applies the notes in a context that is not visible: a replay, so the refusal is
  silent and nothing is registered*)
val _ =
  Extended_Cong_Test.check_text "unbundle of QR [cong], ql registered since"
    "done" (Extended_Cong_Test.try_theory \<^theory> (Bundle.unbundle [attribute_bundle \<^context> "attribute_b3"]));
val _ =
  check_table
    (Proof_Context.init_global
      (Named_Target.theory_map (Bundle.unbundle [attribute_bundle \<^context> "attribute_b3"]) \<^theory>))
    "after unbundle of QR [cong]" "Extended_Cong_Test_Attribute.qf"
    "ordinary: none / extended: none / weak: false";
val _ =
  check_table
    (\<^context> |> Context_Position.set_visible false
      |> Bundle.includes [attribute_bundle \<^context> "attribute_b3"])
    "includes of QR [cong] in a context that is not visible" "Extended_Cong_Test_Attribute.qf"
    "ordinary: none / extended: none / weak: false";
\<close>

end
