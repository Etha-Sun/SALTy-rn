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
Lemma proof_of_test_rvv_entail_wit_24 : test_rvv_entail_wit_24.
Proof.
 unfold test_rvv_entail_wit_24;intros.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
 prop_apply(rd_mem_range M0). Intros_p HB.
 replace(i_ptr_3-i_ptr_3)with 0 in * by lia.
 rewrite(sublist_self (rd_read M0 i_ptr_3 vl_3) vl_3 ltac:(rewrite rd_read_length by lia;reflexivity))in *.
 assert(Addr:i_ptr_3=input_pre+((rows_pre-r_3)+(batch_size_2-current_batch_2))*input_stride_pre+(channels_pre-channels_4))by lia.
 rewrite Addr in *.
 assert(HW:rd_window M0 (input_pre+((rows_pre-r_3)+(batch_size_2-current_batch_2))*input_stride_pre+(channels_pre-channels_4)) vl_3)by assumption.
 rewrite(e1_v16_read_step M0 input_pre input_stride_pre (channels_pre-channels_4) (rows_pre-r_3) (batch_size_2-current_batch_2) vl_3 TN_5 T_3 ltac:(lia) ltac:(lia) ltac:(intros j Hj;apply HB;apply HW;assumption))in *.
 replace(batch_size_2-(current_batch_2-1))with((batch_size_2-current_batch_2)+1)in * by lia.
 assert(VF1:vf 1=1).
 { match goal with H:vsl_ok 32 vf |- _ =>pose proof(H 1 ltac:(lia))as H1 end.
   unfold vsetvl_rel in H1;destruct H1 as[[? ?]|[[? [? [? ?]]]|[? ?]]];lia. }
 assert(PadLen:Zlength(repeat 0 31%nat)=31)by reflexivity.
 assert(PL:Zlength(e1_prefix M0 input_pre rows_pre input_stride_pre (channels_pre-1) Init)=channels_pre-1).
 { apply e1_prefix_length;lia. }
 assert(SL:Zlength(sublist(channels_pre-1) channels_pre Init)=1).
 { rewrite Zlength_sublist by lia;lia. }
 assert(AL:Zlength(app(e1_v32 M0 input_pre input_stride_pre (channels_pre-1) (rows_pre-1) 1)(repeat 0 31%nat))=32).
 { rewrite Zlength_app,e1_v32_length by lia;rewrite PadLen;lia. }
 eapply derivable1_trans;[|apply derivable1_orp_intros1].
 rexists T_4.
 rexists TW_6.
 rexists (input_pre+(channels_pre-1)+rows_pre*input_stride_pre).
 rexists (repeat 0 31%nat).
 rexists (repeat 0 31%nat).
 rexists 0.
 rexists 1.
 rexists 1.
 rexists 1.
 rexists (output_pre+(channels_pre-1)*4).
 rexists (input_pre+(channels_pre-1)).
 rexists 1.
 rexists (repeat 0 31%nat).
 rexists (input_pre+(channels_pre-1)+(rows_pre-1)*input_stride_pre).
 rexists (repeat 0 31%nat).
 rexists 1.
 rexists 1.
 rexists (output_pre+(channels_pre-1)*4).
 rexists (input_pre+(channels_pre-1)).
 rexists 1.
 rexists (repeat 0 31%nat).
 rexists 1.
 rexists (output_pre+(channels_pre-1)*4).
 rexists (input_pre+(channels_pre-1)).
 rexists 1.
 unfold vsl_app;rewrite VF1.
 andp_assoc_change.
 repeat(eapply coq_prop_andp_right;[|first[reflexivity|assumption|lia|solve[ring_simplify;lia]]]).
 sepcon_assoc_change;cancel.
Qed.
Print Assumptions proof_of_test_rvv_entail_wit_24.
