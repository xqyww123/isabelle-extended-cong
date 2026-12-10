(* Rules over a structure of a polymorphic record type, as an algebra library writes them: the
   relation ueq G, its own congruence rule, and those of mult, ainv and the carrier.  Every rule
   keeps the theorem's premise order, and its restart_reads are the arguments that the relations
   of its premises name (the structure).  Any failing check fails the build. *)

theory Extended_Cong_Test_Walk_Order_Algebra
  imports Extended_Cong_Test_Base
begin

record 'a alg =
  carrier :: "'a set"
  mult :: "'a \<Rightarrow> 'a \<Rightarrow> 'a"
  ainv :: "'a \<Rightarrow> 'a"

definition ueq :: "'a alg \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool" where "ueq G x y \<longleftrightarrow> x = y"

lemma ueq_reflexive: "ueq G x x"
  and ueq_transitive: "ueq G x y \<Longrightarrow> ueq G y z \<Longrightarrow> ueq G x z"
  and ueq_mult_cong: "G = G' \<Longrightarrow> ueq G x x' \<Longrightarrow> ueq G y y' \<Longrightarrow>
    ueq G (mult G x y) (mult G' x' y')"
  and ueq_inverse_cong: "G = G' \<Longrightarrow> ueq G x x' \<Longrightarrow> ueq G (ainv G x) (ainv G' x')"
  and ueq_eq_cong: "G = G' \<Longrightarrow> ueq G x x' \<Longrightarrow> ueq G y y' \<Longrightarrow> ueq G x y = ueq G' x' y'"
  and ueq_carrier_cong: "carrier G = S' \<Longrightarrow> ueq G x x' \<Longrightarrow> (x \<in> carrier G) = (x' \<in> S')"
  by (simp_all add: ueq_def)

declare ueq_transitive [trans]
declare ueq_reflexive [cong "ueq (G :: 'a alg)"]
declare ueq_mult_cong [cong "ueq (G :: 'a alg)"]
  and ueq_inverse_cong [cong "ueq (G :: 'a alg)"]
  and ueq_eq_cong [cong "ueq (G :: 'a alg)"]
  and ueq_carrier_cong [cong "ueq (G :: 'a alg)"]

ML \<open>
local
  open Extended_Cong_Test;
  val ctxt = \<^context>;
  val rules =
    maps #2 (#extended_congs (Raw_Simplifier.dest_extended (simpset_of ctxt)))
    |> map (Thm.transfer' ctxt);
  fun check_rule th =
    (case Simplifier.read_cong ctxt NONE th of
      Simplifier.Extended r =>
        let
          val walk = map #index (#premises r);
          val named =
            #premises r |> map #arg |> filter (fn k =>
              let val vs = Term.add_vars (nth (snd (strip_comb (#lhs r))) k) [] in
                exists (fn p: Raw_Simplifier.premise =>
                  exists (member (op =) vs) (Term.add_vars (#rel p) [])) (#premises r)
              end);
        in
          check ("the premise order and restart_reads of " ^ term_text ctxt (Thm.prop_of th))
            (walk = sort int_ord walk andalso #restart_reads r = sort int_ord named andalso
              not (null named))
            (fn () =>
              "premise places in the walk order " ^ ints walk ^ "; walk order (arguments) " ^
              ints (map #arg (#premises r)) ^ "; restart_reads " ^ ints (#restart_reads r) ^
              "; named by premise relations " ^ ints (sort int_ord named))
        end
    | _ => check ("an extended rule: " ^ term_text ctxt (Thm.prop_of th)) false (K "not one"));
in
  val _ = check "the four extended rules are found" (length rules = 4)
    (fn () => string_of_int (length rules));
  val _ = List.app check_rule rules;
end
\<close>

end
