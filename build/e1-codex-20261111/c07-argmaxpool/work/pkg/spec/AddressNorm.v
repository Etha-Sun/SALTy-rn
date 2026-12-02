From Coq Require Export ZArith List Lia.
From SimpleC.SL Require Export Mem SeparationLogic.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Ltac opaque_list_data xs :=
 tryif is_var xs then idtac else
 let X:=fresh "vector_data" in let H:=fresh "Edata" in remember xs as X eqn:H;clear H.
Ltac opaque_array_data_rec l :=
 lazymatch l with
 | nil=>idtac
 | cons (norm_asrt ?v) ?tail=>
   lazymatch v with
   | UIntArray.full _ _ ?xs=>opaque_list_data xs
   | UCharArray.full _ _ ?xs=>opaque_list_data xs
   | FloatArray.full _ _ ?xs=>opaque_list_data xs
   | FloatArray.mixed_full _ _ ?xs=>opaque_list_data xs
   | UIntArray.mixed_full _ _ ?xs=>opaque_list_data xs
   | PtrArray.full _ _ ?xs=>opaque_list_data xs
   | _=>idtac end;
   opaque_array_data_rec tail
 end.
Ltac opaque_array_data :=
 match goal with |-?P|--?Q=>let l:=All_listasrts P in opaque_array_data_rec l end.
