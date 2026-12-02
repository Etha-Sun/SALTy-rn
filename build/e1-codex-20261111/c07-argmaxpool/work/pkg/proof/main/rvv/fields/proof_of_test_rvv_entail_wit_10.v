From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From ArgmaxPool Require Import InitFacts FrameSupport.
From MainRvv Require Import rvv128_goal.
Import Snaive_C_Rules64. Local Open Scope Z_scope. Local Open Scope sac.
Lemma checked : test_rvv_entail_wit_10.
Proof. unfold test_rvv_entail_wit_10;left;intros.
 destruct(prefix_zero E (env_pixels E-output_pixels)PreH3 ltac:(lia))as[HO HI].
 rewrite HO,HI. opaque_arrays. entailer_with ltac:(lia||assumption).
Qed.
