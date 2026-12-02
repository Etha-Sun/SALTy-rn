From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From VektoRvv Require Import RvvModel.
From ArgmaxPool Require Import PoolEnv PoolFacts ScanSupport.
From MainRvv Require Import rvv128_goal.
Import Snaive_C_Rules64. Local Open Scope Z_scope. Local Open Scope sac.
Lemma checked : test_rvv_entail_wit_8_2.
Proof. unfold test_rvv_entail_wit_8_2;right;intros.
 assert(Hk:k=1)by lia.
 opaque_subst. rewrite ?pool_u32_add. simplify_load_windows.
 entailer_with ltac:(first[assumption|prove_reg_match|lia]).
Qed.
