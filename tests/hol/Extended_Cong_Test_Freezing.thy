(* An argument that the chosen rule freezes, when a rewrite step moves it: freezing holds only at
   the position whose chosen rule freezes the argument; moved elsewhere, the argument is
   simplified as there.  Every head but zidf and zne is the constant 0, so every rule holds.  Most
   checks rewrite eqs kK t z, where the relation's own rule puts t at the position eqs kK; the
   last section starts at a position of \<equiv>.  In each, a second call leaves the result as it is.
   Any failing check fails the build. *)

theory Extended_Cong_Test_Freezing
  imports Extended_Cong_Test_Relations
begin

section \<open>Heads\<close>

definition zmu :: "mstr \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int" where "zmu G x y = 0"
definition ziv :: "mstr \<Rightarrow> int \<Rightarrow> int" where "ziv G x = 0"
definition zob :: "int \<Rightarrow> int" where "zob x = 0"
definition zobs :: "mstr \<Rightarrow> int" where "zobs G = 0"
definition zsw :: "int \<Rightarrow> int" where "zsw x = 0"
definition zsw2 :: "int \<Rightarrow> int" where "zsw2 x = 0"
definition zsw3 :: "int \<Rightarrow> int" where "zsw3 x = 0"
definition zobw :: "int \<Rightarrow> int" where "zobw x = 0"
definition zobv :: "int \<Rightarrow> int" where "zobv x = 0"
definition ztr :: "int \<Rightarrow> int" where "ztr x = 0"
definition zef :: "mstr \<Rightarrow> int \<Rightarrow> int" where "zef G x = 0"
definition zidf :: "int \<Rightarrow> int" where "zidf x = x"
definition zm2 :: "mstr \<Rightarrow> int \<Rightarrow> int" where "zm2 G x = 0"
definition zwk :: "int \<Rightarrow> int \<Rightarrow> int" where "zwk x y = 0"


section \<open>Cong rules\<close>

text \<open>\<open>zmu_Mf\<close>: M without the premise for the subscript, which it freezes.  \<open>zef_E\<close>: a rule
  concluding an equality that freezes the subscript; \<open>zef_B\<close> concludes the relation and does
  not.  \<open>zm2_A\<close> (concluding \<open>eqs kK\<close>) freezes the subscript, \<open>zm2_B\<close> (concluding \<open>ru kK\<close>)
  does not; neither relation entails the other.  \<open>zwk_weak\<close>: an ordinary rule that freezes
  the first argument.\<close>

lemma zmu_Mf: "eqs G x x' \<Longrightarrow> eqs G y y' \<Longrightarrow> eqs G (zmu G x y) (zmu G x' y')"
  and ziv_I: "G = G' \<Longrightarrow> eqs G x x' \<Longrightarrow> eqs G (ziv G x) (ziv G' x')"
  and zsw_S: "eqs kK x x' \<Longrightarrow> eqs kK (zsw x) (zsw x')"
  and zsw2_S: "eqs kK x x' \<Longrightarrow> eqs kK (zsw2 x) (zsw2 x')"
  and zsw3_S: "eqs kK x x' \<Longrightarrow> eqs kK (zsw3 x) (zsw3 x')"
  and ztr_T: "ru kK x x' \<Longrightarrow> eqs kK (ztr x) (ztr x')"
  and zef_E: "eqs kK x x' \<Longrightarrow> zef G x = zef G x'"
  and zef_B: "G = G' \<Longrightarrow> eqs kK x x' \<Longrightarrow> eqs kK (zef G x) (zef G' x')"
  and zm2_A: "eqs kK x x' \<Longrightarrow> eqs kK (zm2 G x) (zm2 G x')"
  and zm2_B: "G = G' \<Longrightarrow> ru kK x x' \<Longrightarrow> ru kK (zm2 G x) (zm2 G' x')"
  by (simp_all add: zmu_def ziv_def zsw_def zsw2_def zsw3_def ztr_def zef_def zm2_def eqs_def
    ru_def)

lemma zwk_weak: "y = y' \<Longrightarrow> zwk x y = zwk x y'"
  by simp


section \<open>Rewrite rules\<close>

lemma ziv_ob: "ziv G x = zob x"
  and ziv_obs: "ziv G (zmu H x y) = zobs H"
  and ziv_swap: "ziv G (zmu H x y) = zmu H y x"
  and zsw_sw2: "zsw x = zsw2 x"
  and zsw_tr: "zsw x = ztr x"
  and zsw_obw: "zsw x = zobw x"
  and zobw_sw2: "zobw x = zsw2 x"
  and zsw2_obv: "zsw2 x = zobv x"
  and zobv_sw3: "zobv x = zsw3 x"
  and zidf_id: "zidf x = x"
  and zwk_out: "zwk x y = zob x"
  by (simp_all add: ziv_def zob_def zobs_def zmu_def zsw_def zsw2_def zsw3_def ztr_def zobw_def
    zobv_def zidf_def zwk_def)


section \<open>Bundles: the rules of one check\<close>

bundle zmu_ziv = zmu_Mf [cong "eqs G"] ziv_I [cong "eqs G"]
bundle zmu_ziv_to_zob = zmu_Mf [cong "eqs G"] ziv_I [cong "eqs G"] ziv_ob [simp]
bundle zef_E_zidf = zef_E [cong "eqs kK"] zidf_id [simp]
bundle zef_E_B_zidf = zef_E [cong "eqs kK"] zef_B [cong "eqs kK"] zidf_id [simp]
bundle zef_E_zsw_to_zobw = zef_E [cong "eqs kK"] zsw_S [cong "eqs kK"] zsw_obw [simp]
bundle zm2_to_ru = zm2_A [cong "eqs kK"] zm2_B [cong "ru kK"] zsw_S [cong "eqs kK"]
  ztr_T [cong "eqs kK"] zsw_tr [simp]
bundle zmu_zsw_to_zsw2 = zmu_Mf [cong "eqs G"] zsw_S [cong "eqs kK"] zsw2_S [cong "eqs kK"]
  zsw_sw2 [simp]
bundle zmu_zsw = zmu_Mf [cong "eqs G"] zsw_S [cong "eqs kK"] zsw2_S [cong "eqs kK"]
bundle zmu_ziv_to_zobs = zmu_Mf [cong "eqs G"] ziv_I [cong "eqs G"] ziv_obs [simp]
bundle zmu_ziv_swap = zmu_Mf [cong "eqs G"] ziv_I [cong "eqs G"] ziv_swap [simp]
bundle zwk_weak_out = zwk_weak [cong] zidf_id [simp] zwk_out [simp]
bundle zwk_weak_only = zwk_weak [cong] zidf_id [simp]
bundle zmu_through_eq = zmu_Mf [cong "eqs G"] zsw_S [cong "eqs kK"] zsw2_S [cong "eqs kK"]
  zsw_obw [simp] zobw_sw2 [simp]
bundle zmu_round_trip = zmu_Mf [cong "eqs G"] zsw_S [cong "eqs kK"] zsw2_S [cong "eqs kK"]
  zsw3_S [cong "eqs kK"] zsw_obw [simp] zobw_sw2 [simp] zsw2_obv [simp] zobv_sw3 [simp]
bundle zmu_zsw123 = zmu_Mf [cong "eqs G"] zsw_S [cong "eqs kK"] zsw2_S [cong "eqs kK"]
  zsw3_S [cong "eqs kK"]


section \<open>The checks\<close>

ML \<open>
local
  open Extended_Cong_Test;
  val ctxt0 = \<^context>;
  fun ctx bs = include_bundles bs ctxt0;
  val sub = \<^term>\<open>fst (kK, hH)\<close>;
  fun tree G 0 = \<^term>\<open>atm 950\<close>
    | tree G d = \<^Const>\<open>zmu\<close> $ G $ tree G (d - 1) $ \<^term>\<open>atm 951\<close>;
  fun at_kK t = \<^Const>\<open>eqs\<close> $ \<^Const>\<open>kK\<close> $ t $ Free ("z", \<^Type>\<open>int\<close>);
  val c1_in = \<^term>\<open>eqs kK (ziv kK (zmu (fst (kK, hH)) (atm 901) (atm 902))) z\<close>;
  val c2_in = \<^term>\<open>eqs kK (zidf (zef (fst (kK, hH)) (atm 901))) z\<close>;
  val c8_kept = \<^term>\<open>eqs kK (zsw2 (zmu (fst (kK, hH)) (atm 901) (atm 902))) z\<close>;
in

val _ = probe "zmu_Mf at eqs kK, nothing moves: the subscript stays" (ctx ["zmu_ziv"]) c1_in
  (SOME c1_in) [];
val _ = probe "frozen at eqs kK, moved to a position of \<equiv>: simplified" (ctx ["zmu_ziv_to_zob"])
  c1_in (SOME \<^term>\<open>eqs kK (zob (zmu kK (atm 901) (atm 902))) z\<close>) [];
val _ = probe "the final term of the last from scratch" (ctx ["zmu_ziv_to_zob"])
  \<^term>\<open>eqs kK (zob (zmu (fst (kK, hH)) (atm 901) (atm 902))) z\<close>
  (SOME \<^term>\<open>eqs kK (zob (zmu kK (atm 901) (atm 902))) z\<close>) [];
val _ = probe "frozen at \<equiv> by zef_E, moved to eqs kK, zef_E chosen again: stays"
  (ctx ["zef_E_zidf"]) c2_in (SOME \<^term>\<open>eqs kK (zef (fst (kK, hH)) (atm 901)) z\<close>) [];
val _ = probe "the same, zef_B chosen at eqs kK: simplified" (ctx ["zef_E_B_zidf"])
  c2_in (SOME \<^term>\<open>eqs kK (zef kK (atm 901)) z\<close>) [];
val _ = probe "the term after the move, from scratch" (ctx ["zef_E_B_zidf"])
  \<^term>\<open>eqs kK (zef (fst (kK, hH)) (atm 901)) z\<close> (SOME \<^term>\<open>eqs kK (zef kK (atm 901)) z\<close>) [];
val _ = probe "zef_E chosen at eqs kK, moved to a position of \<equiv>: stays"
  (ctx ["zef_E_zsw_to_zobw"]) \<^term>\<open>eqs kK (zsw (zef (fst (kK, hH)) (atm 901))) z\<close>
  (SOME \<^term>\<open>eqs kK (zobw (zef (fst (kK, hH)) (atm 901))) z\<close>) [];
val _ = probe "frozen at eqs kK by zm2_A, moved to ru kK (zm2_B): simplified" (ctx ["zm2_to_ru"])
  \<^term>\<open>eqs kK (zsw (zm2 (fst (kK, hH)) (atm 901))) z\<close>
  (SOME \<^term>\<open>eqs kK (ztr (zm2 kK (atm 901))) z\<close>) [];
val _ = probe "a tree of 6 zmu under zsw, nothing moves" (ctx ["zmu_zsw"])
  (at_kK (\<^Const>\<open>zsw\<close> $ tree sub 6)) (SOME (at_kK (\<^Const>\<open>zsw\<close> $ tree sub 6)))
  [eq_to "visits" 201];
val _ = probe "the tree moved from zsw to zsw2 (both give eqs kK): skipped"
  (ctx ["zmu_zsw_to_zsw2"])
  (at_kK (\<^Const>\<open>zsw\<close> $ tree sub 6)) (SOME (at_kK (\<^Const>\<open>zsw2\<close> $ tree sub 6)))
  [eq_to "visits" 203, eq_to "recorded_skips" 1, eq_to "differences" 0];
val _ = probe "frozen subscript taken out to a position of \<equiv>: simplified"
  (ctx ["zmu_ziv_to_zobs"]) c1_in (SOME \<^term>\<open>eqs kK (zobs kK) z\<close>) [];
val _ = probe "frozen subscript put where zmu_Mf freezes it again: stays" (ctx ["zmu_ziv_swap"])
  c1_in (SOME \<^term>\<open>eqs kK (zmu (fst (kK, hH)) (atm 902) (atm 901)) z\<close>) [];
val _ = probe "an ordinary weak cong rule: the frozen argument taken out" (ctx ["zwk_weak_out"])
  \<^term>\<open>zwk (zidf (atm 901)) (atm 902)\<close> (SOME \<^term>\<open>zob (atm 901)\<close>) [];
val _ = probe "an ordinary weak cong rule: nothing moves" (ctx ["zwk_weak_only"])
  \<^term>\<open>zwk (zidf (atm 901)) (atm 902)\<close> (SOME \<^term>\<open>zwk (zidf (atm 901)) (atm 902)\<close>) [];
val _ = probe "frozen at eqs kK, through \<equiv>, back to eqs kK: simplified on the way"
  (ctx ["zmu_through_eq"]) \<^term>\<open>eqs kK (zsw (zmu (fst (kK, hH)) (atm 901) (atm 902))) z\<close>
  (SOME \<^term>\<open>eqs kK (zsw2 (zmu kK (atm 901) (atm 902))) z\<close>) [];
val _ = probe "the term under zsw2 from scratch: stays" (ctx ["zmu_through_eq"])
  c8_kept (SOME c8_kept) [];
val _ = probe "a tree of 6 zmu (subscript kK), nothing moves" (ctx ["zmu_zsw123"])
  (at_kK (\<^Const>\<open>zsw\<close> $ tree \<^Const>\<open>kK\<close> 6)) (SOME (at_kK (\<^Const>\<open>zsw\<close> $ tree \<^Const>\<open>kK\<close> 6)))
  [eq_to "visits" 193];
val _ = probe "the tree goes zsw, zobw, zsw2, zobv, zsw3" (ctx ["zmu_round_trip"])
  (at_kK (\<^Const>\<open>zsw\<close> $ tree \<^Const>\<open>kK\<close> 6))
  (SOME (at_kK (\<^Const>\<open>zsw3\<close> $ tree \<^Const>\<open>kK\<close> 6)))
  [eq_to "visits" 225, eq_to "differences" 6];
val _ = probe "a tree of 12 zmu, nothing moves" (ctx ["zmu_zsw123"])
  (at_kK (\<^Const>\<open>zsw\<close> $ tree \<^Const>\<open>kK\<close> 12))
  (SOME (at_kK (\<^Const>\<open>zsw\<close> $ tree \<^Const>\<open>kK\<close> 12))) [eq_to "visits" 355];
val _ = probe "the tree of 12 goes zsw, zobw, zsw2, zobv, zsw3" (ctx ["zmu_round_trip"])
  (at_kK (\<^Const>\<open>zsw\<close> $ tree \<^Const>\<open>kK\<close> 12))
  (SOME (at_kK (\<^Const>\<open>zsw3\<close> $ tree \<^Const>\<open>kK\<close> 12)))
  [eq_to "visits" 411, eq_to "differences" 12];

(*the weak list: only an ordinary rule that freezes an argument puts its head there*)
fun weak_names bs = map #2 (#weak_congs (Raw_Simplifier.dest_ss (simpset_of (ctx bs))));
val _ =
  check "zef not in the weak list with zef_E, an extended rule concluding an equality that \
    \freezes its subscript"
    (not (member (op =) (weak_names ["zef_E_zidf"]) \<^const_name>\<open>zef\<close>)) (K "in the list");
val _ =
  check "zwk in the weak list with zwk_weak, an ordinary rule that freezes an argument"
    (member (op =) (weak_names ["zwk_weak_only"]) \<^const_name>\<open>zwk\<close>) (K "not in the list");
val _ =
  check "zmu not in the weak list with zmu_Mf"
    (not (member (op =) (weak_names ["zmu_ziv"]) \<^const_name>\<open>zmu\<close>)) (K "in the list");

end
\<close>


section \<open>A rewrite whose left side reaches below a head with a rule concluding an equality\<close>

text \<open>At a position of \<open>\<equiv>\<close>, a rule concluding an equality freezes an argument; then a rewrite
  rule whose left side reaches below that head moves the frozen argument out of it.  Moved, the
  argument is simplified as where it lands.  \<open>eqs_Ef\<close> is the relation's own rule without
  \<open>G = G'\<close>; \<open>zef_weak\<close> is an ordinary rule that freezes the subscript, for comparison.\<close>

definition zpp :: "int \<Rightarrow> int" where "zpp x = 0"
definition zne :: "mstr \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where "zne G x y \<longleftrightarrow> \<not> eqs G x y"

lemma eqs_Ef: "eqs kK x x' \<Longrightarrow> eqs kK y y' \<Longrightarrow> eqs G x y = eqs G x' y'"
  by (simp add: eqs_def)

lemma zef_weak: "x = x' \<Longrightarrow> zef G x = zef G x'"
  by simp

lemma zpp_S: "eqs kK x x' \<Longrightarrow> eqs kK (zpp x) (zpp x')"
  and zpp_open: "zpp (zef G x) = zobs G"
  and zpp_keep: "zpp (zef G x) = zef G (zob x)"
  and not_eqs: "(\<not> eqs G x y) = zne G x y"
  by (simp_all add: zpp_def zobs_def zef_def zob_def zne_def eqs_def)

bundle zef_E_open = zef_E [cong "eqs kK"] zpp_open [simp]
bundle zef_E_open_at_kK = zef_E [cong "eqs kK"] zsw_S [cong "eqs kK"] zpp_S [cong "eqs kK"]
  zpp_open [simp]
bundle zef_E_keep = zef_E [cong "eqs kK"] zpp_keep [simp]
bundle zef_weak_open = zef_weak [cong] zpp_open [simp]
bundle eqs_Ef_only = eqs_Ef [cong "eqs kK"]
bundle eqs_Ef_not = eqs_Ef [cong "eqs kK"] not_eqs [simp]

ML \<open>
local
  open Extended_Cong_Test;
  val ctxt0 = \<^context>;
  fun ctx bs = include_bundles bs ctxt0;
  val e1_in = \<^term>\<open>zpp (zef (fst (kK, hH)) (atm 901))\<close>;
  val e4_in = \<^term>\<open>\<not> eqs (fst (kK, hH)) (atm 901) (atm 902)\<close>;
in

val _ = probe "zef_E at \<equiv> freezes the subscript, zpp_open moves it out: simplified"
  (ctx ["zef_E_open"]) e1_in (SOME \<^term>\<open>zobs kK\<close>) [];
val _ = probe "the term after zpp_open, from scratch" (ctx ["zef_E_open"])
  \<^term>\<open>zobs (fst (kK, hH))\<close> (SOME \<^term>\<open>zobs kK\<close>) [];
val _ = probe "the same, the subscript frozen by an ordinary weak cong rule"
  (ctx ["zef_weak_open"]) e1_in (SOME \<^term>\<open>zobs kK\<close>) [];
val _ = probe "the same at a position of eqs kK" (ctx ["zef_E_open_at_kK"])
  \<^term>\<open>eqs kK (zsw (zpp (zef (fst (kK, hH)) (atm 901)))) z\<close>
  (SOME \<^term>\<open>eqs kK (zsw (zobs kK)) z\<close>) [];
val _ = probe "zpp_keep puts the subscript where zef_E freezes it again: stays"
  (ctx ["zef_E_keep"]) e1_in (SOME \<^term>\<open>zef (fst (kK, hH)) (zob (atm 901))\<close>) [];
val _ = probe "the relation's own rule eqs_Ef at \<equiv>, nothing moves: the subscript stays"
  (ctx ["eqs_Ef_only"]) e4_in (SOME e4_in) [];
val _ = probe "eqs_Ef at \<equiv>, not_eqs moves the subscript out: simplified" (ctx ["eqs_Ef_not"])
  e4_in (SOME \<^term>\<open>zne kK (atm 901) (atm 902)\<close>) [];
val _ = probe "the term after not_eqs, from scratch" (ctx ["eqs_Ef_not"])
  \<^term>\<open>zne (fst (kK, hH)) (atm 901) (atm 902)\<close> (SOME \<^term>\<open>zne kK (atm 901) (atm 902)\<close>) [];

end
\<close>

end
