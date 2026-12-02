From Coq Require Import ZArith List Lia String.
From SimpleC.SL Require Import Mem SeparationLogic.
From Qs8Rdsum Require Import RvvState.
Require Import KernelFacts KernelMemoryFacts KernelVectorFacts.
From RdsumRvv128 Require Import flat_goal.
Import Snaive_C_Rules64.
Local Open Scope string_scope. Local Open Scope Z_scope. Local Open Scope sac.
Local Opaque rd_mem e1_v16 e1_v32 e1_prefix.
Lemma proof_of_test_rvv_entail_wit_17 : test_rvv_entail_wit_17.
Proof. unfold test_rvv_entail_wit_17;left;intros.
cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
prop_apply (rd_mem_range M0). Intros_p HB.
replace (i_ptr-i_ptr) with 0 in * by lia.
rewrite (sublist_self (rd_read M0 i_ptr vl) vl ltac:(rewrite rd_read_length by lia;reflexivity)) in *.
assert(Addr:i_ptr=input_pre+((rows_pre-r)+((batch_size-current_batch)+12))*input_stride_pre+(channels_pre-channels))by lia.
rewrite Addr in *.
assert(HW:rd_window M0 (input_pre+((rows_pre-r)+((batch_size-current_batch)+12))*input_stride_pre+(channels_pre-channels)) vl)by assumption.
rewrite(e1_v16_read_step M0 input_pre input_stride_pre (channels_pre-channels) (rows_pre-r) ((batch_size-current_batch)+12) vl TN_2 T ltac:(lia) ltac:(lia) ltac:(intros j Hj;apply HB;apply HW;assumption)) in *.
replace (((batch_size-current_batch)+12)+1) with ((batch_size-current_batch)+13) in * by lia.
rexists T_2. rexists TW_2.
assert(Hnext:rd_window M0 (input_pre+(((rows_pre-r)+((batch_size-current_batch)+12))+1)*input_stride_pre+(channels_pre-channels)) vl).
{ apply (e1_inputs_window M0 input_pre rows_pre channels_pre input_stride_pre (((rows_pre-r)+((batch_size-current_batch)+12))+1) (channels_pre-channels) vl);try assumption;lia. }
replace ((input_pre+((rows_pre-r)+((batch_size-current_batch)+12))*input_stride_pre+(channels_pre-channels))+input_stride_pre*1) with (input_pre+(((rows_pre-r)+((batch_size-current_batch)+12))+1)*input_stride_pre+(channels_pre-channels)) in * by ring.
rewrite !logic_equiv_andp_assoc.
repeat(eapply coq_prop_andp_right;[|first[assumption|lia]]).
repeat match goal with |- ?lhs |-- ?rhs => match rhs with context[UCharArray.undef_full ?p ?n] => match lhs with context[UCharArray.full p n ?L] => sep_apply(UCharArray.full_to_undef_full p n L) end end end.
repeat match goal with |- ?lhs |-- ?rhs => match rhs with context[UShortArray.undef_full ?p ?n] => match lhs with context[UShortArray.full p n ?L] => sep_apply(UShortArray.full_to_undef_full p n L) end end end.
sepcon_assoc_change;cancel.
Qed.
Print Assumptions proof_of_test_rvv_entail_wit_17.
