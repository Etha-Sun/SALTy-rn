From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From ArgmaxPool Require Export NeonFrame.
Import Snaive_C_Rules64. Local Open Scope sac.
Ltac opaque_neon_data_rec l :=
 lazymatch l with
 | nil=>idtac
 | cons(norm_asrt ?v)?tail=>
 lazymatch v with
 | UIntArray.full _ _ ?xs=>opaque_list_data xs
 | UCharArray.full _ _ ?xs=>opaque_list_data xs
 | FloatArray.full _ _ ?xs=>opaque_list_data xs
 | FloatArray.mixed_full _ _ ?xs=>opaque_list_data xs
 | UIntArray.mixed_full _ _ ?xs=>opaque_list_data xs
 | PtrArray.full _ _ ?xs=>opaque_list_data xs
 | _=>idtac end;opaque_neon_data_rec tail
 | cons _ ?tail=>opaque_neon_data_rec tail
 end.
Ltac opaque_neon_data :=match goal with|-?P|--?Q=>let l:=All_listasrts P in opaque_neon_data_rec l end.
