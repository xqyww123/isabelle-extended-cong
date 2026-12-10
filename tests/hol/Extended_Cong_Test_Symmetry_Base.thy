(* Relations with and without symmetry rules, registered after their [sym] rules, and rules of
   them, for the tests of symmetry rules, simp flip:, turned assumptions and transitivity rules
   found by their shape.  Every relation is congruence modulo 4; the structure is ignored. *)

theory Extended_Cong_Test_Symmetry_Base
  imports Extended_Cong_Test_Relations
begin

section \<open>Relations\<close>

text \<open>\<open>sa\<close>: a symmetry rule without conditions.  \<open>sb\<close>: everything under \<^term>\<open>mmon G\<close>,
  the symmetry rule with its premise first.  \<open>sc\<close>: the symmetry rule with its condition first.
  \<open>sd\<close>: the symmetry rule with conditions on the related terms.  \<open>se\<close>: two symmetry rules.
  \<open>sg\<close>: a symmetry rule for one instance only.  \<open>sh\<close>: no symmetry rule declared.\<close>

definition sa :: "mstr \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where "sa G x y \<longleftrightarrow> x mod 4 = y mod 4"
definition sb :: "mstr \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where "sb G x y \<longleftrightarrow> x mod 4 = y mod 4"
definition sc :: "mstr \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where "sc G x y \<longleftrightarrow> x mod 4 = y mod 4"
definition sd :: "mstr \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where "sd G x y \<longleftrightarrow> x mod 4 = y mod 4"
definition se :: "mstr \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where "se G x y \<longleftrightarrow> x mod 4 = y mod 4"
definition sg :: "mstr \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where "sg G x y \<longleftrightarrow> x mod 4 = y mod 4"
definition sh :: "mstr \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where "sh G x y \<longleftrightarrow> x mod 4 = y mod 4"

definition pls :: "int \<Rightarrow> int \<Rightarrow> int" where "pls x y = 0"
definition six :: "int \<Rightarrow> int" where "six x = 0"

lemma sa_refl: "sa G x x" and sc_refl: "sc G x x" and sd_refl: "sd G x x"
  and se_refl: "se G x x" and sg_refl: "sg G x x" and sh_refl: "sh G x x"
  by (simp_all add: sa_def sc_def sd_def se_def sg_def sh_def)

lemma sb_refl: "mmon G \<Longrightarrow> sb G x x"
  by (simp add: sb_def)

lemma sa_trans [trans]: "sa G x y \<Longrightarrow> sa G y z \<Longrightarrow> sa G x z"
  and sc_trans [trans]: "sc G x y \<Longrightarrow> sc G y z \<Longrightarrow> sc G x z"
  and sd_trans [trans]: "sd G x y \<Longrightarrow> sd G y z \<Longrightarrow> sd G x z"
  and se_trans [trans]: "se G x y \<Longrightarrow> se G y z \<Longrightarrow> se G x z"
  and sg_trans [trans]: "sg G x y \<Longrightarrow> sg G y z \<Longrightarrow> sg G x z"
  and sh_trans [trans]: "sh G x y \<Longrightarrow> sh G y z \<Longrightarrow> sh G x z"
  by (simp_all add: sa_def sc_def sd_def se_def sg_def sh_def)

lemma sb_trans [trans]: "mmon G \<Longrightarrow> sb G x y \<Longrightarrow> sb G y z \<Longrightarrow> sb G x z"
  by (simp add: sb_def)

lemma sa_sym [sym]: "sa G x y \<Longrightarrow> sa G y x"
  by (simp add: sa_def)

lemma sb_sym [sym]: "sb G x y \<Longrightarrow> mmon G \<Longrightarrow> sb G y x"
  by (simp add: sb_def)

lemma sc_sym [sym]: "mmon G \<Longrightarrow> sc G x y \<Longrightarrow> sc G y x"
  by (simp add: sc_def)

lemma sd_sym [sym]: "sd G x y \<Longrightarrow> okp x \<Longrightarrow> okp y \<Longrightarrow> sd G y x"
  by (simp add: sd_def)

lemma se_symA [sym]: "se G x y \<Longrightarrow> se G y x"
  by (simp add: se_def)

lemma se_symB [sym]: "se G x y \<Longrightarrow> pP 0 \<Longrightarrow> se G y x"
  by (simp add: se_def)

lemma sg_sym_kK [sym]: "sg kK x y \<Longrightarrow> sg kK y x"
  by (simp add: sg_def)

text \<open>Not declared here.\<close>

lemma sh_sym: "sh G x y \<Longrightarrow> sh G y x"
  by (simp add: sh_def)

lemma sa_cong: "G = G' \<Longrightarrow> sa G x x' \<Longrightarrow> sa G y y' \<Longrightarrow> sa G x y = sa G' x' y'"
  and sc_cong: "G = G' \<Longrightarrow> sc G x x' \<Longrightarrow> sc G y y' \<Longrightarrow> sc G x y = sc G' x' y'"
  and sd_cong: "G = G' \<Longrightarrow> sd G x x' \<Longrightarrow> sd G y y' \<Longrightarrow> sd G x y = sd G' x' y'"
  and se_cong: "G = G' \<Longrightarrow> se G x x' \<Longrightarrow> se G y y' \<Longrightarrow> se G x y = se G' x' y'"
  and sg_cong: "G = G' \<Longrightarrow> sg G x x' \<Longrightarrow> sg G y y' \<Longrightarrow> sg G x y = sg G' x' y'"
  and sh_cong: "G = G' \<Longrightarrow> sh G x x' \<Longrightarrow> sh G y y' \<Longrightarrow> sh G x y = sh G' x' y'"
  by (simp_all add: sa_def sc_def sd_def se_def sg_def sh_def)

lemma sb_cong:
  "mmon G \<Longrightarrow> G = G' \<Longrightarrow> sb G x x' \<Longrightarrow> sb G y y' \<Longrightarrow> sb G x y = sb G' x' y'"
  by (simp add: sb_def)


section \<open>Rules of the relations\<close>

lemma ca_sa: "sa kK (ca (Su n)) (cb n)" and c1_sa: "sa kK (c1 (Su n)) (c2 n)"
  and ex_sa: "sa kK (cq i (Su n)) (ca n)" and pls_sa: "sa kK (pls x y) (pls y x)"
  and z_ca_sa: "sa kK 0 (ca Zu)"
  and ca_sb: "sb kK (ca (Su n)) (cb n)"
  and ca_sd: "sd kK (ca (Su n)) (cb n)" and ex_sd: "sd kK (cq i (Su n)) (ca n)"
  and ca_sh: "sh kK (ca (Su n)) (cb n)" and c1_sh: "sh kK (c1 (Su n)) (c2 n)"
  by (simp_all add: sa_def sb_def sd_def sh_def ca_def cb_def c1_def c2_def cq_def pls_def)

lemma cj_sa: "sa kK (ca (Su n)) (cb n) \<and> sa kK (c1 (Su n)) (c2 n)"
  by (rule conjI [OF ca_sa c1_sa])

lemma mixed_sa: "sa kK (ca (Su n)) (cb n) \<and> c1 (Su n) = c2 n"
  by (rule conjI [OF ca_sa c1_eq])

lemma al_sa: "\<forall>n. sa kK (ca (Su n)) (cb n)"
  by (rule allI) (rule ca_sa)

lemma im_sa: "pP x \<longrightarrow> sa kK (ca (Su n)) (cb n)"
  by (rule impI) (rule ca_sa)

lemma mi_sa: "pP x \<Longrightarrow> sa kK (ca (Su n)) (cb n)"
  by (rule ca_sa)

lemma cj_sa_sh: "sa kK (ca (Su n)) (cb n) \<and> sh kK (c1 (Su n)) (c2 n)"
  by (rule conjI [OF ca_sa c1_sh])

lemma z_ca: "(0::int) = ca Zu"
  by (simp add: ca_def)


section \<open>Registration: every \<open>[sym]\<close> rule above is declared before it\<close>

declare sa_refl [cong "sa G"] sb_refl [cong "sb G"] sc_refl [cong "sc G"] sd_refl [cong "sd G"]
  se_refl [cong "se G"] sg_refl [cong "sg G"] sh_refl [cong "sh G"]

declare sa_cong [cong "sa G"] sb_cong [cong "sb G"] sc_cong [cong "sc G"] sd_cong [cong "sd G"]
  se_cong [cong "se G"] sg_cong [cong "sg G"] sh_cong [cong "sh G"]

text \<open>The text of a rule of a relation registered without a symmetry rule, which simp flip:
  refuses.\<close>

ML \<open>
val no_symmetry_text =
  "This rule of the relation \"sh kK\" cannot be flipped, since the relation was registered \
  \without a symmetry rule: declare the symmetry rule with [sym], then register the relation \
  \again:\n";
\<close>

end
