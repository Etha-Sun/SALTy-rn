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
Lemma proof_of_test_neon_entail_wit_34_12 : test_neon_entail_wit_34_12.
Proof. unfold test_neon_entail_wit_34_12;left;intros.
cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
assert(B4:b4=0)by lia;assert(B2:b2=0)by lia;assert(B1:b1=1)by lia.
rewrite B4,B2,B1 in *.
assert(C:channels=1)by lia;rewrite C in *.
repeat match goal with |-context[Z.land ?a ?b]=>let v:=eval vm_compute in(Z.land a b)in let E:=fresh in assert(E:Z.land a b=v)by reflexivity;rewrite E end.
prop_apply(rd_mem_range M0). Intros_p HB.
repeat rewrite Z.add_0_r in *.
match goal with H:retval = ?E |- _=>rewrite H end.
rewrite(neon_v32_lane M0 input_pre rows_pre channels_pre input_stride_pre (channels_pre-1) 0)by(assumption||lia).
repeat rewrite replace_zero_one by(rewrite ?Zlength_replace_Znth;repeat rewrite Zlength_sublist by lia;lia).
rewrite !Znth_sublist by(rewrite ?Zlength_sublist by lia;lia).
repeat rewrite Z.add_0_r.
assert(SC:(channels_pre-1)=(channels_pre-1)+0)by lia.
rewrite SC.
repeat match goal with |-context[Znth ?j Init 0]=>assert_fails(unify j ((channels_pre-1)+0));let E:=fresh in assert(E:j=(channels_pre-1)+0)by lia;rewrite E end.
rewrite <-e1_block_one.
repeat rewrite Z.add_0_r in *.
repeat match goal with |-context[IntArray.full ?p 1 (e1_block M0 input_pre rows_pre input_stride_pre (channels_pre-1) 1 Init)]=>
 assert_fails(unify p (output_pre+(channels_pre-1)*4));let E:=fresh in assert(E:p=output_pre+(channels_pre-1)*4)by lia;rewrite E end.
pose proof(IntArray.full_merge_to_full output_pre (channels_pre-1) ((channels_pre-1)+1)(e1_prefix M0 input_pre rows_pre input_stride_pre (channels_pre-1) Init)(e1_block M0 input_pre rows_pre input_stride_pre (channels_pre-1) 1 Init)ltac:(lia))as Merge0.
replace(((channels_pre-1)+1)-(channels_pre-1))with 1 in Merge0 by lia;unfold StoreIntAsElement.sizeA in Merge0;rewrite sizeof_int in Merge0.
sep_apply Merge0.
pose proof(e1_prefix_append M0 input_pre rows_pre input_stride_pre (channels_pre-1) 1 Init ltac:(lia)ltac:(lia))as PE0.
replace((channels_pre-1)+1)with ((channels_pre-1)+1) in PE0 by lia;rewrite <-PE0.
replace((channels_pre-1)+1)with channels_pre by lia.
repeat rewrite Z.sub_0_r.
rewrite(Zsublist_nil Init channels_pre channels_pre ltac:(lia)).
rewrite IntArray.full_empty.
unfold e1_ptr_gate;andp_assoc_change.
repeat(eapply coq_prop_andp_right;[|solve[intuition lia]]).
sepcon_assoc_change;cancel;entailer_with ltac:(lia).
Qed.
Print Assumptions proof_of_test_neon_entail_wit_34_12.
