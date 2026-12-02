(* Uses the QCP array library's checked information-forgetting lemmas. *)
From SimpleC.SL Require Import Mem SeparationLogic.
Import Snaive_C_Rules64.
Local Open Scope sac.
Ltac forget_arrays_checked :=
 repeat first[
 multimatch goal with |- ?P |-- ?Q =>
  multimatch Q with context[UIntArray.undef_full ?p ?n] =>
   multimatch P with context[UIntArray.full p n ?V] =>
    sep_apply (UIntArray.full_to_undef_full p n V) end end end
 |multimatch goal with |- ?P |-- ?Q =>
  multimatch Q with context[FloatArray.undef_full ?p ?n] =>
   multimatch P with context[FloatArray.full p n ?V] =>
    sep_apply (FloatArray.full_to_undef_full p n V) end end end].
