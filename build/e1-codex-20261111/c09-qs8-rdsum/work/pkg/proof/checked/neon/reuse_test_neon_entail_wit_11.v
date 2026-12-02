From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import Mem SeparationLogic.
From Qs8Rdsum Require Import NeonState.
From NeonLib Require Import NeonLib.
Require Import KernelMemoryFacts NeonControlFacts NeonPointerFacts NeonIterationFacts NeonKernelFacts NeonGroupFacts.
From RdsumNeon Require Import flat_goal.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Local Opaque rd_mem e1_v16 e1_v32 e1_prefix e1_inputs e1_zero UIntArray.full IntArray.full UShortArray.full UCharArray.full CharArray.full.
Lemma proof_of_test_neon_entail_wit_11 : test_neon_entail_wit_11.
Proof.
unfold test_neon_entail_wit_11;left;intros.
match goal with H:e1_inputs ?m _ _ _ _ |- _=>rename m into MemData end.
cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *;rewrite ?local_field_address.
try(repeat match goal with |- context[rd_rest MemData ?p ?n]=>sep_apply(rd_read_close MemData p n)end).
prop_apply(e1_mem_addresses MemData). Intros_p HA.
prop_apply(rd_mem_range MemData). Intros_p HB.
replace input with(input_pre+(channels_pre-channels))in * by lia.
assert(P252:Z.modulo(rows_pre-r)252=0).
{ match goal with H:Z.rem(rows_pre-r)252=0 |- _=>rewrite Z.rem_mod_nonneg in H by lia;exact H end. }
assert(P7:Z.modulo(e1_min252 r-current_batch)7=0).
{ match goal with H:Z.rem(e1_min252 r-current_batch)7=0 |- _=>rewrite Z.rem_mod_nonneg in H by lia;exact H end. }
assert(S0:e1_selected current_batch 0 ip0(e1_u64(input_pre+(channels_pre-channels)+(rows_pre-r+(e1_min252 r-current_batch)+0)*input_stride_pre))zero_pre).
{ unfold e1_selected;left;split;[lia|].
 match goal with H:e1_inner_gate r current_batch ip0 _ |- _=>
 unfold e1_inner_gate in H;destruct H as[[? ?]|E];[lia|exact E]end. }
assert(ZW:16<=Z.max 8(Z.min 32 channels_pre)).
{ apply Z.le_trans with(Z.min 32 channels_pre);[apply Z.min_glb;lia|apply Z.le_max_r]. }
pose proof(neon_iteration_values MemData input_pre rows_pre channels_pre input_stride_pre(channels_pre-channels)r current_batch ip0 ip1 ip2 ip3 ip4 ip5 ip6 zero_pre 16 0
 ltac:(assumption) ltac:(assumption) ltac:(lia) ltac:(lia) P252 P7
 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ZW HA HB S0
 ltac:(assumption) ltac:(assumption) ltac:(assumption) ltac:(assumption) ltac:(assumption) ltac:(assumption))as V0.
cbn [fold_left] in V0;rewrite V0.
pose proof(neon_iteration_values MemData input_pre rows_pre channels_pre input_stride_pre(channels_pre-channels)r current_batch ip0 ip1 ip2 ip3 ip4 ip5 ip6 zero_pre 16 8
 ltac:(assumption) ltac:(assumption) ltac:(lia) ltac:(lia) P252 P7
 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ZW HA HB S0
 ltac:(assumption) ltac:(assumption) ltac:(assumption) ltac:(assumption) ltac:(assumption) ltac:(assumption))as V8.
cbn [fold_left] in V8;rewrite V8.
subst input_increment. fold e1_u64.
assert(P0:e1_inner_gate r(current_batch-7)(e1_u64(e1_u64 ip0+e1_u64(7*input_stride_pre)))
 (e1_u64(input_pre+(channels_pre-channels)+(rows_pre-r+(e1_min252 r-(current_batch-7))+0)*input_stride_pre))).
{ replace(input_pre+(channels_pre-channels)+(rows_pre-r+(e1_min252 r-(current_batch-7))+0)*input_stride_pre)with
 ((input_pre+(channels_pre-channels)+(rows_pre-r+(e1_min252 r-current_batch))*input_stride_pre)+(0+7)*input_stride_pre)by ring.
 apply(neon_selected_advance r current_batch 0 ip0(input_pre+(channels_pre-channels)+(rows_pre-r+(e1_min252 r-current_batch))*input_stride_pre)input_stride_pre zero_pre);[lia|exact P7|lia|].
 replace(input_pre+(channels_pre-channels)+(rows_pre-r+(e1_min252 r-current_batch))*input_stride_pre+0*input_stride_pre)with
 (input_pre+(channels_pre-channels)+(rows_pre-r+(e1_min252 r-current_batch)+0)*input_stride_pre)by ring.
 exact S0. }
assert(P1:e1_inner_gate r(current_batch-7)(e1_u64(e1_u64 ip1+e1_u64(7*input_stride_pre)))
 (e1_u64(input_pre+(channels_pre-channels)+(rows_pre-r+(e1_min252 r-(current_batch-7))+1)*input_stride_pre))).
{ replace(input_pre+(channels_pre-channels)+(rows_pre-r+(e1_min252 r-(current_batch-7))+1)*input_stride_pre)with
 ((input_pre+(channels_pre-channels)+(rows_pre-r+(e1_min252 r-current_batch))*input_stride_pre)+(1+7)*input_stride_pre)by ring.
 apply(neon_selected_advance r current_batch 1 ip1(input_pre+(channels_pre-channels)+(rows_pre-r+(e1_min252 r-current_batch))*input_stride_pre)input_stride_pre zero_pre);[lia|exact P7|lia|].
 replace(input_pre+(channels_pre-channels)+(rows_pre-r+(e1_min252 r-current_batch))*input_stride_pre+1*input_stride_pre)with
 (input_pre+(channels_pre-channels)+(rows_pre-r+(e1_min252 r-current_batch)+1)*input_stride_pre)by ring.
 assumption. }
assert(P2:e1_inner_gate r(current_batch-7)(e1_u64(e1_u64 ip2+e1_u64(7*input_stride_pre)))
 (e1_u64(input_pre+(channels_pre-channels)+(rows_pre-r+(e1_min252 r-(current_batch-7))+2)*input_stride_pre))).
{ replace(input_pre+(channels_pre-channels)+(rows_pre-r+(e1_min252 r-(current_batch-7))+2)*input_stride_pre)with
 ((input_pre+(channels_pre-channels)+(rows_pre-r+(e1_min252 r-current_batch))*input_stride_pre)+(2+7)*input_stride_pre)by ring.
 apply(neon_selected_advance r current_batch 2 ip2(input_pre+(channels_pre-channels)+(rows_pre-r+(e1_min252 r-current_batch))*input_stride_pre)input_stride_pre zero_pre);[lia|exact P7|lia|].
 replace(input_pre+(channels_pre-channels)+(rows_pre-r+(e1_min252 r-current_batch))*input_stride_pre+2*input_stride_pre)with
 (input_pre+(channels_pre-channels)+(rows_pre-r+(e1_min252 r-current_batch)+2)*input_stride_pre)by ring.
 assumption. }
assert(P3:e1_inner_gate r(current_batch-7)(e1_u64(e1_u64 ip3+e1_u64(7*input_stride_pre)))
 (e1_u64(input_pre+(channels_pre-channels)+(rows_pre-r+(e1_min252 r-(current_batch-7))+3)*input_stride_pre))).
{ replace(input_pre+(channels_pre-channels)+(rows_pre-r+(e1_min252 r-(current_batch-7))+3)*input_stride_pre)with
 ((input_pre+(channels_pre-channels)+(rows_pre-r+(e1_min252 r-current_batch))*input_stride_pre)+(3+7)*input_stride_pre)by ring.
 apply(neon_selected_advance r current_batch 3 ip3(input_pre+(channels_pre-channels)+(rows_pre-r+(e1_min252 r-current_batch))*input_stride_pre)input_stride_pre zero_pre);[lia|exact P7|lia|].
 replace(input_pre+(channels_pre-channels)+(rows_pre-r+(e1_min252 r-current_batch))*input_stride_pre+3*input_stride_pre)with
 (input_pre+(channels_pre-channels)+(rows_pre-r+(e1_min252 r-current_batch)+3)*input_stride_pre)by ring.
 assumption. }
assert(P4:e1_inner_gate r(current_batch-7)(e1_u64(e1_u64 ip4+e1_u64(7*input_stride_pre)))
 (e1_u64(input_pre+(channels_pre-channels)+(rows_pre-r+(e1_min252 r-(current_batch-7))+4)*input_stride_pre))).
{ replace(input_pre+(channels_pre-channels)+(rows_pre-r+(e1_min252 r-(current_batch-7))+4)*input_stride_pre)with
 ((input_pre+(channels_pre-channels)+(rows_pre-r+(e1_min252 r-current_batch))*input_stride_pre)+(4+7)*input_stride_pre)by ring.
 apply(neon_selected_advance r current_batch 4 ip4(input_pre+(channels_pre-channels)+(rows_pre-r+(e1_min252 r-current_batch))*input_stride_pre)input_stride_pre zero_pre);[lia|exact P7|lia|].
 replace(input_pre+(channels_pre-channels)+(rows_pre-r+(e1_min252 r-current_batch))*input_stride_pre+4*input_stride_pre)with
 (input_pre+(channels_pre-channels)+(rows_pre-r+(e1_min252 r-current_batch)+4)*input_stride_pre)by ring.
 assumption. }
assert(P5:e1_inner_gate r(current_batch-7)(e1_u64(e1_u64 ip5+e1_u64(7*input_stride_pre)))
 (e1_u64(input_pre+(channels_pre-channels)+(rows_pre-r+(e1_min252 r-(current_batch-7))+5)*input_stride_pre))).
{ replace(input_pre+(channels_pre-channels)+(rows_pre-r+(e1_min252 r-(current_batch-7))+5)*input_stride_pre)with
 ((input_pre+(channels_pre-channels)+(rows_pre-r+(e1_min252 r-current_batch))*input_stride_pre)+(5+7)*input_stride_pre)by ring.
 apply(neon_selected_advance r current_batch 5 ip5(input_pre+(channels_pre-channels)+(rows_pre-r+(e1_min252 r-current_batch))*input_stride_pre)input_stride_pre zero_pre);[lia|exact P7|lia|].
 replace(input_pre+(channels_pre-channels)+(rows_pre-r+(e1_min252 r-current_batch))*input_stride_pre+5*input_stride_pre)with
 (input_pre+(channels_pre-channels)+(rows_pre-r+(e1_min252 r-current_batch)+5)*input_stride_pre)by ring.
 assumption. }
assert(P6:e1_inner_gate r(current_batch-7)(e1_u64(e1_u64 ip6+e1_u64(7*input_stride_pre)))
 (e1_u64(input_pre+(channels_pre-channels)+(rows_pre-r+(e1_min252 r-(current_batch-7))+6)*input_stride_pre))).
{ replace(input_pre+(channels_pre-channels)+(rows_pre-r+(e1_min252 r-(current_batch-7))+6)*input_stride_pre)with
 ((input_pre+(channels_pre-channels)+(rows_pre-r+(e1_min252 r-current_batch))*input_stride_pre)+(6+7)*input_stride_pre)by ring.
 apply(neon_selected_advance r current_batch 6 ip6(input_pre+(channels_pre-channels)+(rows_pre-r+(e1_min252 r-current_batch))*input_stride_pre)input_stride_pre zero_pre);[lia|exact P7|lia|].
 replace(input_pre+(channels_pre-channels)+(rows_pre-r+(e1_min252 r-current_batch))*input_stride_pre+6*input_stride_pre)with
 (input_pre+(channels_pre-channels)+(rows_pre-r+(e1_min252 r-current_batch)+6)*input_stride_pre)by ring.
 assumption. }
assert(Next:Z.rem(e1_min252 r-(current_batch-7))7=0).
{ rewrite Z.rem_mod_nonneg by lia.
 replace(e1_min252 r-(current_batch-7))with((e1_min252 r-current_batch)+7)by lia.
 rewrite Z.add_mod by lia;rewrite P7;reflexivity. }
andp_assoc_change. repeat(eapply coq_prop_andp_right;[|first[reflexivity|assumption|lia]]).
sepcon_assoc_change;cancel;entailer_with ltac:(lia).
Qed.
Print Assumptions proof_of_test_neon_entail_wit_11.
