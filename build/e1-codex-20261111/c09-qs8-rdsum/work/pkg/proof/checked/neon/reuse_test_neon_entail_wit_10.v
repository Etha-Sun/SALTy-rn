From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import Mem SeparationLogic.
From Qs8Rdsum Require Import NeonState.
Require Import KernelFacts KernelMemoryFacts NeonMemoryFacts NeonControlFacts.
From RdsumNeon Require Import flat_goal.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Local Opaque rd_mem e1_v16 e1_v32 e1_prefix e1_inputs e1_zero IntArray.full UIntArray.full UShortArray.full.
Lemma proof_of_test_neon_entail_wit_10 : test_neon_entail_wit_10.
Proof. unfold test_neon_entail_wit_10;left;intros.
cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
rewrite ?local_field_address.
prop_apply(e1_mem_addresses M0). Intros_p HA.
replace input with(input_pre+(channels_pre-channels))in * by lia.
assert(ZW:16<=Z.max 8(Z.min 32 channels_pre)).
{ apply Z.le_trans with(Z.min 32 channels_pre);[apply Z.min_glb;lia|apply Z.le_max_r]. }
pose proof PreH22 as Progress. rewrite Z.rem_mod_nonneg in Progress by lia.
pose proof PreH25 as Step. rewrite Z.rem_mod_nonneg in Step by lia.
assert(S0:e1_selected current_batch 0 ip0 (e1_u64(input_pre+(channels_pre-channels)+(rows_pre-r+(e1_min252 r-current_batch)+0)*input_stride_pre)) zero_pre).
{ unfold e1_selected;left;split;[lia|].
 pose proof PreH26 as HG;unfold e1_inner_gate in HG;destruct HG as[[Hdead HC]|E];[lia|exact E]. }
pose proof(e1_selected_row M0 input_pre rows_pre channels_pre input_stride_pre(channels_pre-channels)r current_batch 0 ip0 zero_pre 16
 HA ltac:(assumption) ltac:(assumption) ltac:(lia) ltac:(lia) ltac:(lia)
 ltac:(assumption) ltac:(assumption) ltac:(lia) ltac:(lia) ltac:(lia) ZW ltac:(assumption))as W0.
destruct W0 as[HW0 _].
pose proof(e1_selected_row M0 input_pre rows_pre channels_pre input_stride_pre(channels_pre-channels)r current_batch 1 ip1 zero_pre 16
 HA ltac:(assumption) ltac:(assumption) ltac:(lia) ltac:(lia) ltac:(lia)
 ltac:(assumption) ltac:(assumption) ltac:(lia) ltac:(lia) ltac:(lia) ZW ltac:(assumption))as W1.
destruct W1 as[HW1 _].
pose proof(e1_selected_row M0 input_pre rows_pre channels_pre input_stride_pre(channels_pre-channels)r current_batch 2 ip2 zero_pre 16
 HA ltac:(assumption) ltac:(assumption) ltac:(lia) ltac:(lia) ltac:(lia)
 ltac:(assumption) ltac:(assumption) ltac:(lia) ltac:(lia) ltac:(lia) ZW ltac:(assumption))as W2.
destruct W2 as[HW2 _].
pose proof(e1_selected_row M0 input_pre rows_pre channels_pre input_stride_pre(channels_pre-channels)r current_batch 3 ip3 zero_pre 16
 HA ltac:(assumption) ltac:(assumption) ltac:(lia) ltac:(lia) ltac:(lia)
 ltac:(assumption) ltac:(assumption) ltac:(lia) ltac:(lia) ltac:(lia) ZW ltac:(assumption))as W3.
destruct W3 as[HW3 _].
pose proof(e1_selected_row M0 input_pre rows_pre channels_pre input_stride_pre(channels_pre-channels)r current_batch 4 ip4 zero_pre 16
 HA ltac:(assumption) ltac:(assumption) ltac:(lia) ltac:(lia) ltac:(lia)
 ltac:(assumption) ltac:(assumption) ltac:(lia) ltac:(lia) ltac:(lia) ZW ltac:(assumption))as W4.
destruct W4 as[HW4 _].
pose proof(e1_selected_row M0 input_pre rows_pre channels_pre input_stride_pre(channels_pre-channels)r current_batch 5 ip5 zero_pre 16
 HA ltac:(assumption) ltac:(assumption) ltac:(lia) ltac:(lia) ltac:(lia)
 ltac:(assumption) ltac:(assumption) ltac:(lia) ltac:(lia) ltac:(lia) ZW ltac:(assumption))as W5.
destruct W5 as[HW5 _].
pose proof(e1_selected_row M0 input_pre rows_pre channels_pre input_stride_pre(channels_pre-channels)r current_batch 6 ip6 zero_pre 16
 HA ltac:(assumption) ltac:(assumption) ltac:(lia) ltac:(lia) ltac:(lia)
 ltac:(assumption) ltac:(assumption) ltac:(lia) ltac:(lia) ltac:(lia) ZW ltac:(assumption))as W6.
destruct W6 as[HW6 _].
andp_assoc_change. repeat(eapply coq_prop_andp_right;[|first[reflexivity|assumption|lia]]). sepcon_assoc_change;cancel;entailer!.
Qed.
Print Assumptions proof_of_test_neon_entail_wit_10.
