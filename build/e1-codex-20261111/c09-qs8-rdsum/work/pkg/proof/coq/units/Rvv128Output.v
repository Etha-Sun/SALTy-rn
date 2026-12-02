From Coq Require Import ZArith List Lia String.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic.
From Qs8Rdsum Require Import RvvState.
Require Import KernelFacts KernelMemoryFacts KernelOutputFacts.
From RdsumRvv128 Require Import flat_goal.
Import Snaive_C_Rules64.
Local Open Scope string_scope. Local Open Scope Z_scope. Local Open Scope sac.
Local Opaque rd_mem e1_v16 e1_v32 e1_prefix e1_block.
Lemma proof_of_test_rvv_entail_wit_26 : test_rvv_entail_wit_26.
Proof.
 unfold test_rvv_entail_wit_26;left;intros.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
 assert(Rzero:r=0)by lia;subst r.
 rewrite Z.sub_0_r in *.
 replace(output-output)with 0 in * by lia.
 cbn [Z.quot Z.div Z.modulo] in *. assert(Q0:(0 ÷ 4)=0)by(vm_compute;reflexivity);rewrite Q0 in *.
 assert(Len:Zlength(sublist(channels_pre-channels)channels_pre Init)=channels).
 { rewrite Zlength_sublist by lia;lia. }
 rewrite(sublist_self (sublist(channels_pre-channels)channels_pre Init)channels ltac:(lia))in *.
 prop_apply(rd_mem_range M0). Intros_p HB.
 rewrite(e1_block_store M0 input_pre rows_pre channels_pre input_stride_pre Init (channels_pre-channels) vl T_2 TW T_3 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(assumption) ltac:(assumption) ltac:(assumption) HB)in *.
 assert(Pos:output=output_pre+(channels_pre-channels)*4)by lia.
 rewrite Pos in *.
 assert(Suffix:sublist vl channels(sublist(channels_pre-channels)channels_pre Init)=sublist((channels_pre-channels)+vl)channels_pre Init).
 { pose proof(e1_suffix_sublist Init (channels_pre-channels) vl channels_pre ltac:(lia) ltac:(lia) ltac:(lia) ltac:(assumption))as E.
   replace(channels_pre-(channels_pre-channels))with channels in E by lia;exact E. }
 rewrite Suffix in *.
 pose proof(IntArray.full_merge_to_full output_pre (channels_pre-channels) ((channels_pre-channels)+vl)
 (e1_prefix M0 input_pre rows_pre input_stride_pre (channels_pre-channels) Init)
 (e1_block M0 input_pre rows_pre input_stride_pre (channels_pre-channels) vl Init) ltac:(lia))as Merge.
 replace((channels_pre-channels)+vl-(channels_pre-channels))with vl in Merge by lia.
 unfold StoreIntAsElement.sizeA in Merge;rewrite sizeof_int in Merge.
 sepcon_assoc_change;sep_apply Merge.
 rewrite<-(e1_prefix_append M0 input_pre rows_pre input_stride_pre (channels_pre-channels) vl Init ltac:(lia) ltac:(lia))in *.
 replace(channels_pre-(channels-vl))with((channels_pre-channels)+vl)in * by lia.
 andp_assoc_change.
 repeat(eapply coq_prop_andp_right;[|first[reflexivity|assumption|lia|solve[ring_simplify;lia]]]).
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size];rewrite ?sizeof_int,?sizeof_char.
 sepcon_assoc_change;cancel.
Qed.
Print Assumptions proof_of_test_rvv_entail_wit_26.
