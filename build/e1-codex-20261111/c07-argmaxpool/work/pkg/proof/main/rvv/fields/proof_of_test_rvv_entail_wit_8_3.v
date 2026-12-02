From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From VektoRvv Require Import RvvModel.
From ArgmaxPool Require Import PoolEnv PoolFacts ScanSupport.
From MainRvv Require Import rvv128_goal.
Import Snaive_C_Rules64. Local Open Scope Z_scope. Local Open Scope sac.
Lemma checked : test_rvv_entail_wit_8_3.
Proof. unfold test_rvv_entail_wit_8_3;right;intros.
 assert(Hrows:pooling_elements=1)by lia. rewrite Hrows.
 pose proof(initialized_registers E (env_pixels E-output_pixels)c_offset vl V_2 T PreH29)as HM.
 entailer_with ltac:(assumption).
Qed.
