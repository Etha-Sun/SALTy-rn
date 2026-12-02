From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From VektoRvv Require Import RvvModel.
From ArgmaxPool Require Import PoolEnv PoolFacts ScanSupport.
From MainRvv Require Import rvv128_goal.
Import Snaive_C_Rules64. Local Open Scope Z_scope. Local Open Scope sac.
Lemma checked : test_rvv_entail_wit_7.
Proof. unfold test_rvv_entail_wit_7;right;intros.
 opaque_subst. normalize_row_cursors. rewrite ?pool_u32_add.
 simplify_load_windows.
 lazymatch goal with |-context[regs_match ?EE ?pix ?ch ?rows ?vvl ?VV ?II]=>
 assert(Hreg:regs_match EE pix ch rows vvl VV II)by(prove_reg_match)end.
 replace(env_rows E-(k-2))with(env_rows E-k+2)in * by lia.
 opaque_arrays. entailer_with ltac:(lia||assumption);try(repeat f_equal;lia).
Qed.
