From Coq Require Import ZArith List Lia String.
From SimpleC.SL Require Import Mem SeparationLogic.
From VektoRvv Require Import RvvModel.
From Qs8Rsum Require Import Model Math MemoryFacts RvvState RvvMath.
From RsumRvv128 Require Import flat_goal.
Import Snaive_C_Rules64 ListNotations.
Local Open Scope Z_scope. Local Open Scope sac.
Local Notation N := 32%Z.
Local Opaque CharArray.full UCharArray.full UIntArray.full UShortArray.full rs_rwide rs_rnarrow rs_prefix rv_vwadd16_tu_list rv_vwadd_wv_i32_list rv_vle_s8_list rv_vget_list rv_vadd_vv_u32_list rv_vmv_v_x_u32_list rv_vmv_v_x_u16_list rv_vredsum_val rv_vmv_x_s_s32.
Lemma proof_of_test_rvv_entail_wit_3_1 : test_rvv_entail_wit_3_1.
Proof.
 unfold test_rvv_entail_wit_3_1;right.
 intros params_pre output_pre input_pre batch_pre vf Init L retval T T_2 retval_2 T_3 T_4 A W vl i input vlmax batch;intros.
 Exists i 0.
 entailer!;try lia.
 rewrite Z.sub_0_r;assumption.
Qed.
Print Assumptions proof_of_test_rvv_entail_wit_3_1.
Lemma proof_of_test_rvv_entail_wit_3_2 : test_rvv_entail_wit_3_2.
Proof.
 unfold test_rvv_entail_wit_3_2;right.
 intros params_pre output_pre input_pre batch_pre vf Init L retval T T_2 retval_2 T_3 T_4 A W vl i input vlmax batch;intros.
 Exists i 0.
 entailer!;try lia.
 rewrite Z.sub_0_r;assumption.
Qed.
Print Assumptions proof_of_test_rvv_entail_wit_3_2.
Lemma proof_of_test_rvv_entail_wit_6_1 : test_rvv_entail_wit_6_1.
Proof.
 unfold test_rvv_entail_wit_6_1;right.
 intros params_pre output_pre input_pre batch_pre vf Init L retval T T_2 retval_2 T_3 T_4 A W vl i input vlmax batch T_7 A_4 W_4 vl_3 it_3 start_3 input_3 vlmax_3 batch_3 retval_3 T_8 T_9 T_10 start_4 T_11 A_5 W_5 vl_2 i_2 input_2 vlmax_2 batch_2;intros.
 Exists i_2 start_4.
 entailer!;try lia.
Qed.
Print Assumptions proof_of_test_rvv_entail_wit_6_1.
Lemma proof_of_test_rvv_entail_wit_6_2 : test_rvv_entail_wit_6_2.
Proof.
 unfold test_rvv_entail_wit_6_2;right.
 intros params_pre output_pre input_pre batch_pre vf Init L retval T T_2 retval_2 T_3 T_4 A W vl i input vlmax batch T_7 A_4 W_4 vl_3 it_3 start_3 input_3 vlmax_3 batch_3 retval_3 T_8 T_9 T_10 start_4 T_11 A_5 W_5 vl_2 i_2 input_2 vlmax_2 batch_2;intros.
 Exists i_2 start_4.
 entailer!;try lia.
Qed.
Print Assumptions proof_of_test_rvv_entail_wit_6_2.
Lemma proof_of_test_rvv_entail_wit_6_3 : test_rvv_entail_wit_6_3.
Proof.
 unfold test_rvv_entail_wit_6_3;right.
 intros params_pre output_pre input_pre batch_pre vf Init L retval T T_2 retval_2 T_3 T_4 A W vl i input vlmax batch T_7 A_4 W_4 vl_3 it_3 start_3 input_3 vlmax_3 batch_3 retval_3 T_8 T_9 T_10 start_4 T_11 A_5 W_5 vl_2 i_2 input_2 vlmax_2 batch_2;intros.
 Exists i_2 start_4.
 entailer!;try lia.
Qed.
Print Assumptions proof_of_test_rvv_entail_wit_6_3.
Lemma proof_of_test_rvv_entail_wit_6_4 : test_rvv_entail_wit_6_4.
Proof.
 unfold test_rvv_entail_wit_6_4;right.
 intros params_pre output_pre input_pre batch_pre vf Init L retval T T_2 retval_2 T_3 T_4 A W vl i input vlmax batch T_7 A_4 W_4 vl_3 it_3 start_3 input_3 vlmax_3 batch_3 retval_3 T_8 T_9 T_10 start_4 T_11 A_5 W_5 vl_2 i_2 input_2 vlmax_2 batch_2;intros.
 Exists i_2 start_4.
 entailer!;try lia.
Qed.
Print Assumptions proof_of_test_rvv_entail_wit_6_4.
