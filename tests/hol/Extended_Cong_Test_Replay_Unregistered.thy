(* A copy whose relation is neither registered nor an equality: the locale gu2 registers eqs and
   declares U2 with [cong "eqs G"]; interpretation K instantiates eqs by \<lambda>G x y. fk2 G (sx2 x) y,
   a relation whose registration the replay refuses.  Nothing is registered for fk2, and a simp
   rule still rewrites inside its argument.  A copy whose R the interpretation turns into an
   equality, and whose other relation is not registered at the replay, is kept as the locale read
   it.  Any failing check fails the build. *)

theory Extended_Cong_Test_Replay_Unregistered
  imports Extended_Cong_Test_Base
begin

definition sx2 :: "nat \<Rightarrow> nat" where "sx2 x = x"
definition fk2 :: "unit \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where "fk2 G a y \<longleftrightarrow> a mod 7 = y mod 7"

definition c1 :: nat where "c1 = 1"
definition c2 :: nat where "c2 = 1"
consts d0 :: nat

lemma c12: "c1 = c2"
  by (simp add: c1_def c2_def)

locale gu2 =
  fixes eqs :: "'g \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes eqsv_refl: "eqs G x x"
    and eqsv_sym: "eqs G x y \<Longrightarrow> eqs G y x"
    and eqsv_trans: "eqs G x y \<Longrightarrow> eqs G y z \<Longrightarrow> eqs G x z"
begin

lemma U2: "G = G' \<Longrightarrow> eqs G x x' \<Longrightarrow> eqs G y y' \<Longrightarrow> (eqs G x y) = (eqs G' x' y')"
  by (metis eqsv_sym eqsv_trans)

declare eqsv_trans [trans]
declare eqsv_refl [cong "eqs G"]
declare U2 [cong "eqs G"]

end

ML \<open>
(*simp with c12 on fk2 () (sx2 c1) d0 in the context ctxt0*)
fun unregistered_rewrite ctxt0 name =
  let val ctxt = Simplifier.add_simp @{thm c12} ctxt0 in
    Extended_Cong_Test.check_text (name ^ ", simp with c12 on fk2 () (sx2 c1) d0")
      "fk2 () (sx2 c1) d0 \<equiv> fk2 () (sx2 c2) d0"
      (Extended_Cong_Test.thm_text ctxt
        (Simplifier.rewrite ctxt (Thm.cterm_of ctxt \<^term>\<open>fk2 () (sx2 c1) d0\<close>)))
  end;
val _ = unregistered_rewrite \<^context> "before the interpretation";
\<close>

interpretation K: gu2 "\<lambda>G x y. fk2 G (sx2 x) y"
  by unfold_locales (auto simp: fk2_def sx2_def)

ML \<open>
val _ =
  Extended_Cong_Test.check "after interpretation K, fk2 is no registered relation"
    (is_none (Cong_Entailment.read_statement \<^context> \<^prop>\<open>fk2 () (sx2 c1) d0\<close>))
    (K "a statement of a registered relation");
val _ =
  Extended_Cong_Test.check_table \<^context> "after interpretation K"
    "Extended_Cong_Test_Replay_Unregistered.fk2" "ordinary: none / extended: none / weak: false";
val _ = unregistered_rewrite \<^context> "after interpretation K";
\<close>

text \<open>A rule declared with \<open>[cong "R"]\<close>, \<open>R\<close> a parameter, while the relation of its other premise
  is not registered; an interpretation instantiates \<open>R\<close> by an equality.  The copy is read as
  the locale read the rule: it is kept and used once that relation is registered, whether that
  happens after the interpretation (\<open>gr1\<close>) or in the locale, after the rule (\<open>gr2\<close>) or
  before it (\<open>gr3\<close>).\<close>

definition ru :: "nat \<Rightarrow> nat \<Rightarrow> bool" where "ru x y \<longleftrightarrow> x mod 7 = y mod 7"
definition rv :: "nat \<Rightarrow> nat \<Rightarrow> bool" where "rv x y \<longleftrightarrow> x mod 7 = y mod 7"
definition rw :: "nat \<Rightarrow> nat \<Rightarrow> bool" where "rw x y \<longleftrightarrow> x mod 7 = y mod 7"
definition kr :: "nat \<Rightarrow> nat \<Rightarrow> nat" where "kr x y = (x + y) mod 7"
definition ks :: "nat \<Rightarrow> nat \<Rightarrow> nat" where "ks x y = (x + y) mod 7"
definition kt :: "nat \<Rightarrow> nat \<Rightarrow> nat" where "kt x y = (x + y) mod 7"

lemma ru_refl: "ru x x" and ru_trans: "ru x y \<Longrightarrow> ru y z \<Longrightarrow> ru x z"
  and ru_8: "ru 8 15" and rv_8: "rv 8 15" and rw_8: "rw 8 15"
  by (simp_all add: ru_def rv_def rw_def)

locale gr1 =
  fixes R :: "nat \<Rightarrow> nat \<Rightarrow> bool"
  assumes R_kr: "R x x' \<Longrightarrow> ru y y' \<Longrightarrow> R (kr x y) (kr x' y')"
begin
declare R_kr [cong "R"]
end

interpretation I1: gr1 "(=)"
  by unfold_locales (auto simp: kr_def ru_def intro: mod_add_cong)

declare ru_trans [trans] ru_refl [cong "ru"]

locale gr2 =
  fixes R :: "nat \<Rightarrow> nat \<Rightarrow> bool" and S :: "nat \<Rightarrow> nat \<Rightarrow> bool"
  assumes R_ks: "R x x' \<Longrightarrow> S y y' \<Longrightarrow> R (ks x y) (ks x' y')"
    and S_refl: "S x x" and S_trans: "S x y \<Longrightarrow> S y z \<Longrightarrow> S x z"
begin
declare R_ks [cong "R"]
declare S_trans [trans] S_refl [cong "S"]
end

interpretation I2: gr2 "(=)" rv
  by unfold_locales (auto simp: ks_def rv_def intro: mod_add_cong)

locale gr3 =
  fixes R :: "nat \<Rightarrow> nat \<Rightarrow> bool" and S :: "nat \<Rightarrow> nat \<Rightarrow> bool"
  assumes S_refl: "S x x" and S_trans: "S x y \<Longrightarrow> S y z \<Longrightarrow> S x z"
    and R_kt: "R x x' \<Longrightarrow> S y y' \<Longrightarrow> R (kt x y) (kt x' y')"
begin
declare S_trans [trans] S_refl [cong "S"]
declare R_kt [cong "R"]
end

interpretation I3: gr3 "(=)" rw
  by unfold_locales (auto simp: kt_def rw_def intro: mod_add_cong)

ML \<open>
local
  open Extended_Cong_Test;
  val ctxt = \<^context>;
  fun copy_used name c rel ths input expected =
   (check_table ctxt name c
      ("ordinary: none / extended: \<lbrakk>?x \<equiv> ?x'; " ^ rel ^ " ?y ?y'\<rbrakk> \<Longrightarrow> " ^
        Long_Name.base_name c ^ " ?x ?y \<equiv> " ^ Long_Name.base_name c ^ " ?x' ?y' / weak: false");
    check_rewrite (name ^ ": the copy is used") Simplifier.rewrite 2000 (add_simps ths ctxt)
      input (SOME expected));
in
val _ = copy_used "ru registered after the interpretation" \<^const_name>\<open>kr\<close> "ru" @{thms ru_8}
  "kr x 8 = w" "kr x 15 = w";
val _ = copy_used "the rule, then S registered in the locale" \<^const_name>\<open>ks\<close> "rv" @{thms rv_8}
  "ks x 8 = w" "ks x 15 = w";
val _ = copy_used "S registered, then the rule in the locale" \<^const_name>\<open>kt\<close> "rw" @{thms rw_8}
  "kt x 8 = w" "kt x 15 = w";
end
\<close>

end
