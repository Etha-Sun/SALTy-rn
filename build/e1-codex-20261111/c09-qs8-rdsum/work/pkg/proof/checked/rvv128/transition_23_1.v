From Coq Require Import ZArith List Lia String.
From SimpleC.SL Require Import Mem SeparationLogic.
From Qs8Rdsum Require Import RvvState.
Require Import KernelFacts KernelMemoryFacts.
From RdsumRvv128 Require Import flat_goal.
Import Snaive_C_Rules64.
Local Open Scope string_scope. Local Open Scope Z_scope. Local Open Scope sac.
Local Opaque rd_mem e1_v16 e1_v32 e1_prefix.
Lemma proof_of_test_rvv_entail_wit_23_1 : test_rvv_entail_wit_23_1.
Proof. unfold test_rvv_entail_wit_23_1;left;intros. cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *. rexists TN_3. rexists TW_4.
assert(Addr:i_ptr=input_pre+((rows_pre-r)+(batch_size-current_batch))*input_stride_pre+(channels_pre-channels))by lia.
assert(HW:rd_window M0 i_ptr vl).
{ rewrite Addr;apply(e1_inputs_window M0 input_pre rows_pre channels_pre input_stride_pre ((rows_pre-r)+(batch_size-current_batch)) (channels_pre-channels) vl);try assumption;lia. }
andp_assoc_change. repeat(eapply coq_prop_andp_right;[|first[assumption|lia]]). sepcon_assoc_change;cancel.
Qed.
Print Assumptions proof_of_test_rvv_entail_wit_23_1.
