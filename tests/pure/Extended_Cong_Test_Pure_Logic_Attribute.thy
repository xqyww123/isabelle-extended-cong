(* The attribute cong in the minimal object logic: an extended rule whose conclusion is an
   equality names the relation of a rewriting; [cong] and [cong "(\<doteq>)"] declare ordinary rules
   only; the replays of interpretations, bundles, a later evaluation, the modifier cong:.  Any
   failing check fails the build. *)

theory Extended_Cong_Test_Pure_Logic_Attribute
  imports Extended_Cong_Test_Pure_Logic
begin

ML \<open>
val attribute_E4 =
  "\<lbrakk>G \<doteq> G'; eqs G x x'; eqs G y y'\<rbrakk> \<Longrightarrow> eqs G x y \<doteq> eqs G' x' y'";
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
\<close>


section \<open>Declarations in a locale, and two interpretations\<close>

locale gl4 =
  fixes eqs :: "'g \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> o"
    and mult :: "'g \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a"
    and pp :: "'g \<Rightarrow> 'a \<Rightarrow> o"
    and hh :: "'a \<Rightarrow> 'a \<Rightarrow> 'a"
  assumes eqs4_refl: "eqs G x x"
    and eqs4_trans: "eqs G x y \<Longrightarrow> eqs G y z \<Longrightarrow> eqs G x z"
    and E4: "G \<doteq> G' \<Longrightarrow> eqs G x x' \<Longrightarrow> eqs G y y' \<Longrightarrow> eqs G x y \<doteq> eqs G' x' y'"
    and M4: "G \<doteq> G' \<Longrightarrow> eqs G x x' \<Longrightarrow> eqs G y y' \<Longrightarrow> eqs G (mult G x y) (mult G' x' y')"
    and P4: "G \<doteq> G' \<Longrightarrow> eqs G x x' \<Longrightarrow> pp G x \<doteq> pp G' x'"
    and H4: "x \<doteq> x' \<Longrightarrow> hh x y \<doteq> hh x' y"
    and C4: "G \<doteq> G' \<Longrightarrow> x \<doteq> x' \<Longrightarrow> pp G x \<doteq> pp G' x'"
begin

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
val _ =
  check_attribute \<^context> "E4" "cong del" @{thm E4} "eqs" (attribute_delete_eqs ^ attribute_E4);
val _ =
  check_attribute \<^context> "E4" "cong \"(\<doteq>)\"" @{thm E4} "eqs"
    (attribute_declare_eqs ^ attribute_E4);
val _ =
  check_attribute \<^context> "E4" "cong del \"(\<doteq>)\"" @{thm E4} "eqs"
    (attribute_delete_eqs ^ attribute_E4);
val _ = check_attribute \<^context> "E4" "cong \"eqs G\"" @{thm E4} "eqs"
  ("accepted; ordinary: none / extended: " ^ attribute_E4_ext ^ " / weak: false");
val _ = check_attribute \<^context> "C4, ordinary" "cong \"eqs G\"" @{thm C4} "pp"
  "error: Neither the conclusion nor a rewriting of this rule is a statement of the relation \
  \\"eqs G\":\n\<lbrakk>G \<doteq> G'; x \<doteq> x'\<rbrakk> \<Longrightarrow> pp G x \<doteq> pp G' x'";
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

interpretation J4: gl4 req rm rp rh
  by unfold_locales eqt

ML \<open>
val _ = Extended_Cong_Test.check_table \<^context> "J4 (eqs := req), from E4"
  "Extended_Cong_Test_Pure_Logic.req"
  "ordinary: none / extended: \<lbrakk>?G \<equiv> ?G'; req ?G ?x ?x'; req ?G ?y ?y'\<rbrakk> \<Longrightarrow> \
  \req ?G ?x ?y \<equiv> req ?G' ?x' ?y' / weak: false";
val _ = Extended_Cong_Test.check_table \<^context> "J4, from P4" "Extended_Cong_Test_Pure_Logic.rp"
  "ordinary: none / extended: \<lbrakk>?G \<equiv> ?G'; req ?G ?x ?x'\<rbrakk> \<Longrightarrow> rp ?G ?x \<equiv> rp ?G' ?x' / \
  \weak: false";
val _ = Extended_Cong_Test.check_table \<^context> "J4, from H4" "Extended_Cong_Test_Pure_Logic.rh"
  "ordinary: ?x \<equiv> ?x' \<Longrightarrow> rh ?x ?y \<equiv> rh ?x' ?y / extended: none / weak: true";
\<close>

interpretation I4: gl4 "\<lambda>_::g. (\<doteq>) :: i \<Rightarrow> i \<Rightarrow> o" gm gp gh
  by unfold_locales eqt

ML \<open>
val _ = Extended_Cong_Test.check_table \<^context> "I4 (eqs := \<lambda>_. (\<doteq>)), from E4"
  "Extended_Cong_Test_Pure_Logic.eq" "ordinary: none / extended: none / weak: false";
val _ = Extended_Cong_Test.check_table \<^context> "I4, from P4" "Extended_Cong_Test_Pure_Logic.gp"
  "ordinary: none / extended: none / weak: false";
val _ = Extended_Cong_Test.check_table \<^context> "I4, from M4" "Extended_Cong_Test_Pure_Logic.gm"
  "ordinary: none / extended: none / weak: false";
val _ =
  Extended_Cong_Test.check_table \<^context> "I4, from H4, ordinary"
    "Extended_Cong_Test_Pure_Logic.gh"
    "ordinary: ?x \<equiv> ?x' \<Longrightarrow> gh ?x ?y \<equiv> gh ?x' ?y / extended: none / weak: true";
\<close>


section \<open>Deletion: \<open>[cong del "eqs G"]\<close> replayed with \<open>\<doteq>\<close> keeps the theory's own rule\<close>

locale gl5 =
  fixes eqs :: "'g \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> o"
  assumes eqs5_refl: "eqs G x x"
    and eqs5_trans: "eqs G x y \<Longrightarrow> eqs G y z \<Longrightarrow> eqs G x z"
    and E5: "G \<doteq> G' \<Longrightarrow> eqs G x x' \<Longrightarrow> eqs G y y' \<Longrightarrow> eqs G x y \<doteq> eqs G' x' y'"
begin

declare eqs5_trans [trans]
declare eqs5_refl [cong "eqs G"]
declare E5 [cong del "eqs G"]

end

lemma eq_left_cong: "x \<doteq> x' \<Longrightarrow> (x \<doteq> y) \<doteq> (x' \<doteq> y)"
  by eqt

declare eq_left_cong [cong]

ML \<open>
val attribute_eq_left =
  "ordinary: ?x \<equiv> ?x' \<Longrightarrow> ?x \<doteq> ?y \<equiv> ?x' \<doteq> ?y / extended: none / weak: true";
val _ =
  Extended_Cong_Test.check_table \<^context> "theory with eq_left_cong [cong]"
    "Extended_Cong_Test_Pure_Logic.eq" attribute_eq_left;
\<close>

interpretation I5: gl5 "\<lambda>_::g. (\<doteq>) :: i \<Rightarrow> i \<Rightarrow> o"
  by unfold_locales eqt

ML \<open>
val _ =
  Extended_Cong_Test.check_table \<^context> "after I5 of gl5 (E5 [cong del \"eqs G\"])"
    "Extended_Cong_Test_Pure_Logic.eq" attribute_eq_left;
\<close>


section \<open>Two relations in one rule; a relation of no rewriting\<close>

locale gl6 =
  fixes eqs :: "'g \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> o"
    and rr :: "'a \<Rightarrow> 'a \<Rightarrow> o"
    and tt :: "'g \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> o"
  assumes eqs6_refl: "eqs G x x"
    and eqs6_trans: "eqs G x y \<Longrightarrow> eqs G y z \<Longrightarrow> eqs G x z"
    and rr_refl: "rr x x"
    and rr_trans: "rr x y \<Longrightarrow> rr y z \<Longrightarrow> rr x z"
    and T6: "G \<doteq> G' \<Longrightarrow> rr x x' \<Longrightarrow> eqs G y y' \<Longrightarrow> tt G x y \<doteq> tt G' x' y'"
    and E6: "G \<doteq> G' \<Longrightarrow> eqs G x x' \<Longrightarrow> eqs G y y' \<Longrightarrow> eqs G x y \<doteq> eqs G' x' y'"
begin

declare eqs6_trans [trans] rr_trans [trans]
declare eqs6_refl [cong "eqs G"] rr_refl [cong "rr"]

ML \<open>
val attribute_T6 =
  "\<lbrakk>G \<doteq> G'; rr x x'; eqs G y y'\<rbrakk> \<Longrightarrow> tt G x y \<doteq> tt G' x' y'";
val attribute_T6_ext =
  "\<lbrakk>?G \<equiv> ?G'; rr ?x ?x'; eqs ?G ?y ?y'\<rbrakk> \<Longrightarrow> tt ?G ?x ?y \<equiv> tt ?G' ?x' ?y'";
val _ = check_attribute \<^context> "T6, the first rewriting not at an equality" "cong" @{thm T6} "tt"
  ("error: This congruence rule rewrites by the relation rr: declare it with [cong \"rr\"]:\n" ^
    attribute_T6);
val _ =
  check_attribute \<^context> "T6, the relation of the first rewriting" "cong \"rr\"" @{thm T6} "tt"
    ("accepted; ordinary: none / extended: " ^ attribute_T6_ext ^ " / weak: false");
val _ =
  check_attribute \<^context> "T6, the relation of another rewriting" "cong \"eqs G\"" @{thm T6}
    "tt" ("accepted; ordinary: none / extended: " ^ attribute_T6_ext ^ " / weak: false");
val _ =
  check_attribute \<^context> "E6, a registered relation of no rewriting" "cong \"rr\"" @{thm E6}
    "eqs"
    ("error: Neither the conclusion nor a rewriting of this rule is a statement of the relation \
     \rr:\n\<lbrakk>G \<doteq> G'; eqs G x x'; eqs G y y'\<rbrakk> \<Longrightarrow> eqs G x y \<doteq> eqs G' x' y'");
\<close>

end


section \<open>Bundles, a later evaluation, the modifier\<close>

text \<open>A relation of its own (req is registered by interpretation J4 already).\<close>

definition breq :: "g \<Rightarrow> i \<Rightarrow> i \<Rightarrow> o" where "breq G x y \<equiv> x \<doteq> y"

declare breq_def [eqt_unfold]

lemma breq_refl: "breq G x x" and breq_trans: "breq G x y \<Longrightarrow> breq G y z \<Longrightarrow> breq G x z"
  by eqt

declare breq_trans [trans]
declare breq_refl [cong "breq G"]

lemma ER: "G \<doteq> G' \<Longrightarrow> breq G x x' \<Longrightarrow> breq G y y' \<Longrightarrow> breq G x y \<doteq> breq G' x' y'"
  by eqt

ML \<open>
val attribute_ER_ext =
  "\<lbrakk>?G \<equiv> ?G'; breq ?G ?x ?x'; breq ?G ?y ?y'\<rbrakk> \<Longrightarrow> \
  \breq ?G ?x ?y \<equiv> breq ?G' ?x' ?y'";
val _ =
  Extended_Cong_Test.check_text "bundle b = ER [cong], at its definition"
    ("error: This congruence rule rewrites by the relation \"breq G\": declare it with \
     \[cong \"breq G\"]:\n\<lbrakk>G \<doteq> G'; breq G x x'; breq G y y'\<rbrakk> \<Longrightarrow> \
     \breq G x y \<doteq> breq G' x' y'")
    (Extended_Cong_Test.try_theory \<^theory>
      (Bundle.bundle_cmd {open_bundle = false}
        (\<^binding>\<open>attribute_b\<close>, [(Facts.named "ER", [Token.make_src ("cong", Position.none) []])])
        []));
val _ =
  Extended_Cong_Test.check_table \<^context> "the theory, before unbundle"
    "Extended_Cong_Test_Pure_Logic_Attribute.breq" "ordinary: none / extended: none / weak: false";
val _ =
  Extended_Cong_Test.check_text "the modifier cong: on ER (unchanged)"
    ("accepted; ordinary: none / extended: " ^ attribute_ER_ext ^ " / weak: false")
    (Extended_Cong_Test.try_modifier \<^context> "cong :" @{thm ER}
      "Extended_Cong_Test_Pure_Logic_Attribute.breq");
\<close>

bundle attribute_b2 = ER [cong "breq G"]

unbundle attribute_b2

ML \<open>
val _ =
  Extended_Cong_Test.check_table \<^context> "after unbundle of ER [cong \"breq G\"]"
    "Extended_Cong_Test_Pure_Logic_Attribute.breq"
    ("ordinary: none / extended: " ^ attribute_ER_ext ^ " / weak: false");
\<close>

text \<open>A rule ordinary at its declaration that reads as extended at a later evaluation: the
  bundle is defined before its relation ql is registered.\<close>

consts ql :: "i \<Rightarrow> i \<Rightarrow> o" qf :: "g \<Rightarrow> i \<Rightarrow> o"

axiomatization where
  ql_refl: "ql x x" and ql_trans: "ql x y \<Longrightarrow> ql y z \<Longrightarrow> ql x z" and
  QR: "G \<doteq> G' \<Longrightarrow> ql x x' \<Longrightarrow> qf G x \<doteq> qf G' x'"

bundle attribute_b3 = QR [cong]

declare ql_trans [trans]
declare ql_refl [cong "ql"]

ML \<open>
(*the bundle named s, included positively*)
fun attribute_bundle ctxt s = Bundle.check_name ctxt ((true, Position.none), (s, Position.none));
(*unbundle applies the notes in a context that is not visible: a replay, so the refusal is
  silent and nothing is registered*)
val _ =
  Extended_Cong_Test.check_text "unbundle of QR [cong], ql registered since" "done"
    (Extended_Cong_Test.try_theory \<^theory>
      (Bundle.unbundle [attribute_bundle \<^context> "attribute_b3"]));
val _ =
  Extended_Cong_Test.check_table
    (Proof_Context.init_global
      (Named_Target.theory_map (Bundle.unbundle [attribute_bundle \<^context> "attribute_b3"])
        \<^theory>))
    "after unbundle of QR [cong]" "Extended_Cong_Test_Pure_Logic_Attribute.qf"
    "ordinary: none / extended: none / weak: false";
val _ =
  Extended_Cong_Test.check_table
    (\<^context> |> Context_Position.set_visible false
      |> Bundle.includes [attribute_bundle \<^context> "attribute_b3"])
    "includes of QR [cong] in a context that is not visible"
    "Extended_Cong_Test_Pure_Logic_Attribute.qf" "ordinary: none / extended: none / weak: false";
\<close>

end
