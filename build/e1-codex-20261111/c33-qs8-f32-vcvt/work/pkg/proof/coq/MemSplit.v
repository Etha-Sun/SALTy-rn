From Coq Require Import ZArith Lia.
From SimpleC.SL Require Import Mem SeparationLogic.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
Lemma split_shift : forall p k n m, 0 <= m <= n ->
 FloatArray.undef_full (p+k*4) n |--
 FloatArray.undef_full (p+k*4) m ** FloatArray.undef_full (p+(k+m)*4) (n-m).
Proof.
 intros p k n m H.
 pose proof (FloatArray.undef_full_split_to_undef_full (p+k*4) m n H) as S.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in S.
 replace (p+k*4+m*4) with (p+(k+m)*4) in S by ring. exact S.
Qed.
Print Assumptions split_shift.
