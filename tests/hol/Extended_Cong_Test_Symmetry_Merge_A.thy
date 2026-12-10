(* A parent that gives sh a symmetry rule by registering it again. *)

theory Extended_Cong_Test_Symmetry_Merge_A
  imports Extended_Cong_Test_Symmetry_Base
begin

declare sh_sym [sym]
declare sh_refl [cong "sh G"]

end
