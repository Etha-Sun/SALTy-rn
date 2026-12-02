From Coq Require Import ZArith List Lia String.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic.
From VektoRvv Require Import RvvModel.
From Qs8Rdsum Require Import RvvState.
Require Import KernelFacts KernelMemoryFacts KernelVectorFacts.
From RdsumRvv128 Require Import flat_goal.
Import Snaive_C_Rules64.
Local Open Scope string_scope. Local Open Scope Z_scope. Local Open Scope sac.
Local Opaque rd_mem e1_v16 e1_v32 e1_prefix.
Lemma proof_of_test_rvv_entail_wit_25_1 : test_rvv_entail_wit_25_1.
Proof.
 unfold test_rvv_entail_wit_25_1;left;intros.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
 prop_apply(rd_mem_range M0). Intros_p HB.
 assert(CB:current_batch_2=0)by lia;subst current_batch_2.
 rewrite Z.sub_0_r in *.
 assert(Hin:e1_inputs M0 input_pre rows_pre channels_pre input_stride_pre)by assumption.
 rewrite(e1_v32_batch M0 input_pre input_stride_pre (channels_pre-channels_2) (rows_pre-r) batch_size vl TW_4 TN_2 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(intros j rr Hj Hrr;apply HB;replace(input_pre+((rows_pre-r)+rr)*input_stride_pre+((channels_pre-channels_2)+j))with(e1_row_address input_pre input_stride_pre ((rows_pre-r)+rr)((channels_pre-channels_2)+j))by(unfold e1_row_address;ring);apply Hin;lia))in *.
 replace(rows_pre-(r-batch_size))with((rows_pre-r)+batch_size)in * by lia.
 rexists T_3.
 andp_assoc_change.
 repeat(eapply coq_prop_andp_right;[|first[reflexivity|assumption|lia|solve[ring_simplify;lia]]]).
 sepcon_assoc_change;cancel.
Qed.
Print Assumptions proof_of_test_rvv_entail_wit_25_1.
Lemma proof_of_test_rvv_entail_wit_25_2 : test_rvv_entail_wit_25_2.
Proof.
 unfold test_rvv_entail_wit_25_2;left;intros.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
 prop_apply(rd_mem_range M0). Intros_p HB.
 assert(CB:current_batch_2=0)by lia;subst current_batch_2.
 rewrite Z.sub_0_r in *.
 assert(Hin:e1_inputs M0 input_pre rows_pre channels_pre input_stride_pre)by assumption.
 rewrite(e1_v32_batch M0 input_pre input_stride_pre (channels_pre-channels_2) (rows_pre-r) batch_size vl TW_4 TN_2 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(intros j rr Hj Hrr;apply HB;replace(input_pre+((rows_pre-r)+rr)*input_stride_pre+((channels_pre-channels_2)+j))with(e1_row_address input_pre input_stride_pre ((rows_pre-r)+rr)((channels_pre-channels_2)+j))by(unfold e1_row_address;ring);apply Hin;lia))in *.
 replace(rows_pre-(r-batch_size))with((rows_pre-r)+batch_size)in * by lia.
 rexists T_3.
 andp_assoc_change.
 repeat(eapply coq_prop_andp_right;[|first[reflexivity|assumption|lia|solve[ring_simplify;lia]]]).
 sepcon_assoc_change;cancel.
Qed.
Print Assumptions proof_of_test_rvv_entail_wit_25_2.
