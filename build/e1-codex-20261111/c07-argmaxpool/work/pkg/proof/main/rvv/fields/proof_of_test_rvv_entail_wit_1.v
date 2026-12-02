From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From ArgmaxPool Require Import InitFacts FastFrame AddressNorm.
From MainRvv Require Import rvv128_goal.
Import Snaive_C_Rules64. Local Open Scope Z_scope. Local Open Scope sac.
Lemma checked : test_rvv_entail_wit_1.
Proof. unfold test_rvv_entail_wit_1;left;intros.
 subst. replace(env_pixels E-env_pixels E)with 0 by lia.
 destruct(initial_cursors E PreH4)as[HT[HF[HO HI]]].
 destruct(initial_prefix E PreH4)as[HOP HIP].
 rewrite HOP,HIP,HT,HF,HO,HI.
 opaque_arrays. entailer_with ltac:(lia||assumption).
Qed.
