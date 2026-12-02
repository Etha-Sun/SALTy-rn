From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From ArgmaxPool Require Import InitFacts FrameSupport.
From MainRvv Require Import rvv128_goal.
Import Snaive_C_Rules64. Local Open Scope Z_scope. Local Open Scope sac.
Lemma checked : test_rvv_return_wit_1.
Proof. unfold test_rvv_return_wit_1;left;intros.
 subst output_pixels. rewrite Z.sub_0_r. apply derivable1_refl.
Qed.
