(* The order of declaration across contexts: several facts in one declaration, declarations at
   theory level, in a proof, by the modifier cong: of simp, deletions; a locale, unbundle,
   interpretations.  Any failing check fails the build. *)

theory Extended_Cong_Test_Declarations
  imports Extended_Cong_Test_Selection Extended_Cong_Test_Variants
begin

section \<open>Several facts in one declaration: the last of them is the last declared\<close>

text \<open>An unnamed context block declares into the theory itself: pv_r1 is the last declared
  from here on.\<close>

context
begin

lemmas [cong "eqs kK"] = pv_r2 pv_r1

ML \<open>
  Extended_Cong_Test.probe "lemmas [cong] = r2 r1: r1"
    (Extended_Cong_Test.include_bundles ["pv_rews"] \<^context>)
    \<^term>\<open>eqs kK (pv (atm 720) (atm 722)) z\<close>
    (SOME \<^term>\<open>eqs kK (pv (atm 721) (atm 722)) z\<close>) []
\<close>

end


section \<open>Declarations at theory level, in a proof, by the modifier, deletions\<close>

declare pv_r1 [cong "eqs kK"] pv_r2 [cong "eqs kK"]

ML \<open>
fun check_pv name ctxt r conditions =
  let val e = if r = 1 then \<^term>\<open>eqs kK (pv (atm 721) (atm 722)) z\<close>
    else \<^term>\<open>eqs kK (pv (atm 720) (atm 723)) z\<close>
  in
    Extended_Cong_Test.probe name (Extended_Cong_Test.include_bundles ["pv_rews"] ctxt)
      \<^term>\<open>eqs kK (pv (atm 720) (atm 722)) z\<close> (SOME e) conditions
  end;
\<close>

ML \<open>check_pv "the theory declares r1, r2: r2" \<^context> 2 []\<close>

text \<open>A declaration local to a proof: the variant noted there is the last declared there only.\<close>

notepad
begin

note pv_r1 [cong "eqs kK"]

ML_val \<open>check_pv "inside a proof that notes r1 again: r1" \<^context> 1 []\<close>

end

text \<open>The modifier \<open>cong:\<close> of simp: r1 for that call only (the proof fails if r2 is used: its
  right side would stay as it is).\<close>

lemma "eqs kK (pv (atm 720) (atm 722)) z \<longleftrightarrow> eqs kK (pv (atm 721) (atm 722)) z"
  by (simp add: pv_a pv_b cong: pv_r1)

ML \<open>check_pv "after the proof and the simp call: r2" \<^context> 2 []\<close>

declare pv_r2 [cong del "eqs kK"]

ML \<open>check_pv "r2 deleted at theory level: r1" \<^context> 1 [Extended_Cong_Test.eq_to "candidates" 2]\<close>


section \<open>A locale, bundles, interpretations\<close>

text \<open>The locale pl_locale declares pl_1; the theory declares pl_2 after it.\<close>

declare pl_2 [cong "eqs kK"]

ML \<open>check_variant "the theory: its own pl_2" \<^context> \<^Const>\<open>pl\<close> 2 []\<close>

context pl_locale
begin

ML \<open>check_variant "inside the locale: its pl_1, replayed last" \<^context> \<^Const>\<open>pl\<close> 1 []\<close>

end

ML \<open>check_variant "after the locale's context: pl_2" \<^context> \<^Const>\<open>pl\<close> 2 []\<close>

context
begin

unbundle pl_1_rule

ML \<open>check_variant "unbundle of pl_1: pl_1" \<^context> \<^Const>\<open>pl\<close> 1 []\<close>

end

context
begin

unbundle no pl_1_rule

ML \<open>
  check_variant "unbundle no of pl_1: the attribute adds it all the same" \<^context>
    \<^Const>\<open>pl\<close> 1 []
\<close>

end

interpretation pl_locale 0 .

ML \<open>check_variant "an interpretation after the theory's rule: pl_1" \<^context> \<^Const>\<open>pl\<close> 1 []\<close>

declare pl_2 [cong "eqs kK"]

interpretation pl_locale 0 .

ML \<open>
  check_variant "pl_2 declared again, then a redundant interpretation: pl_2" \<^context>
    \<^Const>\<open>pl\<close> 2 []
\<close>

end
