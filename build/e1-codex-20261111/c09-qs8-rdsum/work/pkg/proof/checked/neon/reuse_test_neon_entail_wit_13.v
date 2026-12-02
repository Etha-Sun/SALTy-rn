From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import Mem SeparationLogic.
From Qs8Rdsum Require Import NeonState.
From NeonLib Require Import NeonLib.
Require Import KernelMemoryFacts NeonControlFacts NeonPointerFacts NeonIterationFacts NeonKernelFacts NeonGroupFacts.
From RdsumNeon Require Import flat_goal.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Local Opaque rd_mem e1_v16 e1_v32 e1_prefix e1_inputs e1_zero UIntArray.full IntArray.full UShortArray.full UCharArray.full CharArray.full.
Require Import NeonOutputFacts KernelOutputFacts.
From NeonLib Require Import NeonLib.
Local Transparent e1_inputs.
Lemma proof_of_test_neon_entail_wit_13 : test_neon_entail_wit_13.
Proof. unfold test_neon_entail_wit_13;left;intros.
cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
assert(Rzero:r=0)by lia;rewrite Rzero in *;repeat rewrite Z.sub_0_r in *.
prop_apply(rd_mem_range M0). Intros_p HB.
prop_apply(e1_mem_addresses M0). Intros_p HA.
assert(P:rd_present M0 (input+16)).
{ match goal with H:e1_inputs M0 input_pre rows_pre channels_pre input_stride_pre |- _=>
 pose proof H as HI;unfold e1_inputs in HI;pose proof(HI 0((channels_pre-channels)+16)ltac:(lia)ltac:(lia))as HP;
 unfold e1_row_address in HP;replace(input_pre+0*input_stride_pre+((channels_pre-channels)+16))with(input+16)in HP by lia;exact HP end. }
pose proof(HA (input+16) P)as Hinput.
assert(U:unsigned_last_nbits(unsigned_last_nbits input 64+16)64=input+16).
{ rewrite unsigned_unsigned_add_l by lia;apply unsigned_last_nbits_eq;change(0<=input+16<18446744073709551616);lia. }
assert(V0:n_vst1q_s32(n_vaddq_s32(n_vld1q_s32(win_get 0 4(sublist (channels_pre-channels) channels_pre Init)))(e1_v32 M0 input_pre input_stride_pre((channels_pre-channels)+0) rows_pre 4))=e1_block M0 input_pre rows_pre input_stride_pre((channels_pre-channels)+0)4 Init).
{ unfold n_vst1q_s32,n_vaddq_s32,n_vld1q_s32;apply(neon_store_block M0 input_pre rows_pre channels_pre input_stride_pre Init (channels_pre-channels) 0 4);assumption||lia. }
rewrite V0.
assert(V4:n_vst1q_s32(n_vaddq_s32(n_vld1q_s32(win_get 4 4(sublist (channels_pre-channels) channels_pre Init)))(e1_v32 M0 input_pre input_stride_pre((channels_pre-channels)+4) rows_pre 4))=e1_block M0 input_pre rows_pre input_stride_pre((channels_pre-channels)+4)4 Init).
{ unfold n_vst1q_s32,n_vaddq_s32,n_vld1q_s32;apply(neon_store_block M0 input_pre rows_pre channels_pre input_stride_pre Init (channels_pre-channels) 4 4);assumption||lia. }
rewrite V4.
assert(V8:n_vst1q_s32(n_vaddq_s32(n_vld1q_s32(win_get 8 4(sublist (channels_pre-channels) channels_pre Init)))(e1_v32 M0 input_pre input_stride_pre((channels_pre-channels)+8) rows_pre 4))=e1_block M0 input_pre rows_pre input_stride_pre((channels_pre-channels)+8)4 Init).
{ unfold n_vst1q_s32,n_vaddq_s32,n_vld1q_s32;apply(neon_store_block M0 input_pre rows_pre channels_pre input_stride_pre Init (channels_pre-channels) 8 4);assumption||lia. }
rewrite V8.
assert(V12:n_vst1q_s32(n_vaddq_s32(n_vld1q_s32(win_get 12 4(sublist (channels_pre-channels) channels_pre Init)))(e1_v32 M0 input_pre input_stride_pre((channels_pre-channels)+12) rows_pre 4))=e1_block M0 input_pre rows_pre input_stride_pre((channels_pre-channels)+12)4 Init).
{ unfold n_vst1q_s32,n_vaddq_s32,n_vld1q_s32;apply(neon_store_block M0 input_pre rows_pre channels_pre input_stride_pre Init (channels_pre-channels) 12 4);assumption||lia. }
rewrite V12.
repeat rewrite Z.add_0_r in *.
assert(A4:output+(4)*4=output_pre+((channels_pre-channels)+4)*4)by lia;rewrite A4.
assert(A8:output+(4+4)*4=output_pre+((channels_pre-channels)+8)*4)by lia;rewrite A8.
assert(A12:output+(4+4+4)*4=output_pre+((channels_pre-channels)+12)*4)by lia;rewrite A12.
assert(A16:output+(4+4+4+4)*4=output_pre+((channels_pre-channels)+16)*4)by lia;rewrite A16.
assert(A0:output=output_pre+(channels_pre-channels)*4)by lia;rewrite A0.
pose proof(IntArray.full_merge_to_full output_pre (channels_pre-channels) ((channels_pre-channels)+4) (e1_prefix M0 input_pre rows_pre input_stride_pre (channels_pre-channels) Init)(e1_block M0 input_pre rows_pre input_stride_pre (channels_pre-channels) 4 Init)ltac:(lia))as Merge0.
replace(((channels_pre-channels)+4)-(channels_pre-channels))with 4 in Merge0 by lia;unfold StoreIntAsElement.sizeA in Merge0;rewrite sizeof_int in Merge0.
sep_apply Merge0.
pose proof(e1_prefix_append M0 input_pre rows_pre input_stride_pre (channels_pre-channels) 4 Init ltac:(lia)ltac:(lia))as PE0.
replace((channels_pre-channels)+4)with ((channels_pre-channels)+4) in PE0 by lia;rewrite <-PE0.
pose proof(IntArray.full_merge_to_full output_pre ((channels_pre-channels)+4) ((channels_pre-channels)+8) (e1_prefix M0 input_pre rows_pre input_stride_pre ((channels_pre-channels)+4) Init)(e1_block M0 input_pre rows_pre input_stride_pre ((channels_pre-channels)+4) 4 Init)ltac:(lia))as Merge4.
replace(((channels_pre-channels)+8)-((channels_pre-channels)+4))with 4 in Merge4 by lia;unfold StoreIntAsElement.sizeA in Merge4;rewrite sizeof_int in Merge4.
sep_apply Merge4.
pose proof(e1_prefix_append M0 input_pre rows_pre input_stride_pre ((channels_pre-channels)+4) 4 Init ltac:(lia)ltac:(lia))as PE4.
replace(((channels_pre-channels)+4)+4)with ((channels_pre-channels)+8) in PE4 by lia;rewrite <-PE4.
pose proof(IntArray.full_merge_to_full output_pre ((channels_pre-channels)+8) ((channels_pre-channels)+12) (e1_prefix M0 input_pre rows_pre input_stride_pre ((channels_pre-channels)+8) Init)(e1_block M0 input_pre rows_pre input_stride_pre ((channels_pre-channels)+8) 4 Init)ltac:(lia))as Merge8.
replace(((channels_pre-channels)+12)-((channels_pre-channels)+8))with 4 in Merge8 by lia;unfold StoreIntAsElement.sizeA in Merge8;rewrite sizeof_int in Merge8.
sep_apply Merge8.
pose proof(e1_prefix_append M0 input_pre rows_pre input_stride_pre ((channels_pre-channels)+8) 4 Init ltac:(lia)ltac:(lia))as PE8.
replace(((channels_pre-channels)+8)+4)with ((channels_pre-channels)+12) in PE8 by lia;rewrite <-PE8.
pose proof(IntArray.full_merge_to_full output_pre ((channels_pre-channels)+12) ((channels_pre-channels)+16) (e1_prefix M0 input_pre rows_pre input_stride_pre ((channels_pre-channels)+12) Init)(e1_block M0 input_pre rows_pre input_stride_pre ((channels_pre-channels)+12) 4 Init)ltac:(lia))as Merge12.
replace(((channels_pre-channels)+16)-((channels_pre-channels)+12))with 4 in Merge12 by lia;unfold StoreIntAsElement.sizeA in Merge12;rewrite sizeof_int in Merge12.
sep_apply Merge12.
pose proof(e1_prefix_append M0 input_pre rows_pre input_stride_pre ((channels_pre-channels)+12) 4 Init ltac:(lia)ltac:(lia))as PE12.
replace(((channels_pre-channels)+12)+4)with ((channels_pre-channels)+16) in PE12 by lia;rewrite <-PE12.
repeat rewrite Zsublist_Zsublist by lia.
replace(channels_pre-(channels-16))with((channels_pre-channels)+16)by lia.
replace(channels-4-4-4-4)with(channels-16)by lia.
repeat match goal with |-context[sublist ?a ?b Init]=>assert_fails(unify b channels_pre);let E:=fresh in assert(E:b=channels_pre)by lia;rewrite E end.
repeat match goal with |-?lhs |-- ?rhs=>match lhs with context[IntArray.full ?p ?n ?L]=>match rhs with context[IntArray.full ?q ?m ?R]=>assert_fails(unify L R);let E:=fresh in assert(E:L=R)by(f_equal;lia);rewrite E end end end.
cbn [Z.mul] in U.
try rewrite U.
unfold e1_ptr_gate.
andp_assoc_change. repeat(eapply coq_prop_andp_right;[|first[reflexivity|assumption|solve[intuition lia]]]).
sepcon_assoc_change;cancel;entailer_with ltac:(lia).
all: try right.
all: rewrite !Z.mul_1_r.
all: rewrite U;lia.
Qed.
Print Assumptions proof_of_test_neon_entail_wit_13.
