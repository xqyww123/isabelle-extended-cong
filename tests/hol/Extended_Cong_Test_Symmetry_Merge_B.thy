(* A parent without a symmetry rule of sh. *)

theory Extended_Cong_Test_Symmetry_Merge_B
  imports Extended_Cong_Test_Symmetry_Base
begin

lemma merge_b: "sh G x x"
  by (rule sh_refl)

end
