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
Require Import NeonStoreFacts NeonScalarFacts.
Lemma proof_of_test_neon_entail_wit_34_9 : test_neon_entail_wit_34_9.
Proof. unfold test_neon_entail_wit_34_9;left;intros.
cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
assert(B4:b4=1)by lia;assert(B2:b2=1)by lia;assert(B1:b1=1)by lia.
rewrite B4,B2,B1 in *.
assert(C:channels=7)by lia;rewrite C in *.
repeat match goal with |-context[Z.land ?a ?b]=>let v:=eval vm_compute in(Z.land a b)in let E:=fresh in assert(E:Z.land a b=v)by reflexivity;rewrite E end.
prop_apply(rd_mem_range M0). Intros_p HB.
assert(V4:n_vst1q_s32(n_vaddq_s32(n_vld1q_s32(win_get 0 4(sublist (channels_pre-7) channels_pre Init)))(e1_v32 M0 input_pre input_stride_pre((channels_pre-7)+0) rows_pre 4))=e1_block M0 input_pre rows_pre input_stride_pre((channels_pre-7)+0)4 Init).
{ unfold n_vst1q_s32,n_vaddq_s32,n_vld1q_s32;apply(neon_store_block M0 input_pre rows_pre channels_pre input_stride_pre Init (channels_pre-7) 0 4);assumption||lia. }
rewrite V4.
repeat rewrite Z.add_0_r in *.
rewrite(neon_store_low2 M0 input_pre rows_pre channels_pre input_stride_pre Init ((channels_pre-7)+4))by(assumption||lia).
match goal with H:retval = ?E |- _=>rewrite H end.
rewrite(neon_v32_ext2_lane0 M0 input_pre rows_pre channels_pre input_stride_pre ((channels_pre-7)+4))by(assumption||lia).
match goal with |-context[IntArray.full ?p ?n (replace_Znth 0 ?v ?L)]=>
 prop_apply(IntArray.full_Zlength p n (replace_Znth 0 v L));let HL:=fresh in Intros_p HL;
 repeat rewrite Zlength_replace_Znth in HL;
 rewrite(replace_zero_one L v ltac:(repeat rewrite Zlength_replace_Znth;lia)) end.
rewrite !Znth_sublist by(rewrite ?Zlength_sublist by lia;lia).
repeat rewrite Z.add_0_r.
assert(SC:(((channels_pre-7)+4)+2)=(channels_pre-7)+6)by lia.
try rewrite SC.
repeat match goal with |-context[Znth ?j Init 0]=>assert_fails(unify j ((channels_pre-7)+6));let E:=fresh in assert(E:j=(channels_pre-7)+6)by lia;rewrite E end.
rewrite <-e1_block_one.
repeat rewrite Z.add_0_r in *.
match goal with |-context[IntArray.full ?p ?n (e1_block M0 input_pre rows_pre input_stride_pre (channels_pre-7) 4 Init)]=>
 let E:=fresh in assert(E:p=output_pre+(channels_pre-7)*4)by lia;try rewrite E end.
pose proof(IntArray.full_merge_to_full output_pre (channels_pre-7) ((channels_pre-7)+4)(e1_prefix M0 input_pre rows_pre input_stride_pre (channels_pre-7) Init)(e1_block M0 input_pre rows_pre input_stride_pre (channels_pre-7) 4 Init)ltac:(lia))as Merge0.
replace(((channels_pre-7)+4)-(channels_pre-7))with 4 in Merge0 by lia;unfold StoreIntAsElement.sizeA in Merge0;rewrite sizeof_int in Merge0.
sep_apply Merge0.
pose proof(e1_prefix_append M0 input_pre rows_pre input_stride_pre (channels_pre-7) 4 Init ltac:(lia)ltac:(lia))as PE0.
replace((channels_pre-7)+4)with ((channels_pre-7)+4) in PE0 by lia;rewrite <-PE0.
match goal with |-context[IntArray.full ?p ?n (e1_block M0 input_pre rows_pre input_stride_pre ((channels_pre-7)+4) 2 Init)]=>
 let E:=fresh in assert(E:p=output_pre+((channels_pre-7)+4)*4)by lia;try rewrite E end.
pose proof(IntArray.full_merge_to_full output_pre ((channels_pre-7)+4) ((channels_pre-7)+6)(e1_prefix M0 input_pre rows_pre input_stride_pre ((channels_pre-7)+4) Init)(e1_block M0 input_pre rows_pre input_stride_pre ((channels_pre-7)+4) 2 Init)ltac:(lia))as Merge4.
replace(((channels_pre-7)+6)-((channels_pre-7)+4))with 2 in Merge4 by lia;unfold StoreIntAsElement.sizeA in Merge4;rewrite sizeof_int in Merge4.
sep_apply Merge4.
pose proof(e1_prefix_append M0 input_pre rows_pre input_stride_pre ((channels_pre-7)+4) 2 Init ltac:(lia)ltac:(lia))as PE4.
replace(((channels_pre-7)+4)+2)with ((channels_pre-7)+6) in PE4 by lia;rewrite <-PE4.
match goal with |-context[IntArray.full ?p ?n (e1_block M0 input_pre rows_pre input_stride_pre ((channels_pre-7)+6) 1 Init)]=>
 let E:=fresh in assert(E:p=output_pre+((channels_pre-7)+6)*4)by lia;try rewrite E end.
pose proof(IntArray.full_merge_to_full output_pre ((channels_pre-7)+6) ((channels_pre-7)+7)(e1_prefix M0 input_pre rows_pre input_stride_pre ((channels_pre-7)+6) Init)(e1_block M0 input_pre rows_pre input_stride_pre ((channels_pre-7)+6) 1 Init)ltac:(lia))as Merge6.
replace(((channels_pre-7)+7)-((channels_pre-7)+6))with 1 in Merge6 by lia;unfold StoreIntAsElement.sizeA in Merge6;rewrite sizeof_int in Merge6.
sep_apply Merge6.
pose proof(e1_prefix_append M0 input_pre rows_pre input_stride_pre ((channels_pre-7)+6) 1 Init ltac:(lia)ltac:(lia))as PE6.
replace(((channels_pre-7)+6)+1)with ((channels_pre-7)+7) in PE6 by lia;rewrite <-PE6.
replace((channels_pre-7)+7)with channels_pre by lia.
repeat rewrite Z.sub_0_r.
rewrite(Zsublist_nil Init channels_pre channels_pre ltac:(lia)).
rewrite IntArray.full_empty.
unfold e1_ptr_gate;andp_assoc_change.
repeat(eapply coq_prop_andp_right;[|solve[intuition lia]]).
sepcon_assoc_change;cancel;entailer_with ltac:(lia).
Qed.
Print Assumptions proof_of_test_neon_entail_wit_34_9.
