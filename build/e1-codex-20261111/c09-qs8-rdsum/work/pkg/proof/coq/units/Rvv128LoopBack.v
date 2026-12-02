From Coq Require Import ZArith List Lia String.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic.
From VektoRvv Require Import RvvModel.
From Qs8Rdsum Require Import RvvState.
Require Import KernelFacts KernelMemoryFacts.
From RdsumRvv128 Require Import flat_goal.
Import Snaive_C_Rules64.
Local Open Scope string_scope. Local Open Scope Z_scope. Local Open Scope sac.
Local Opaque rd_mem e1_v16 e1_v32 e1_prefix.
Lemma proof_of_test_rvv_entail_wit_21 : test_rvv_entail_wit_21.
Proof.
 unfold test_rvv_entail_wit_21;intros.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
 replace(batch_size-(current_batch-16))with((batch_size-current_batch)+16)in * by lia.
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
 rexists TN_3. rexists TW_4.
 rexists (repeat 0 31%nat).
 rexists (input_pre+(channels_pre-1)+(rows_pre-1)*input_stride_pre).
 rexists (repeat 0 31%nat).
 rexists 1. rexists 1.
 rexists (output_pre+(channels_pre-1)*4).
 rexists (input_pre+(channels_pre-1)). rexists 1.
 rexists (repeat 0 31%nat). rexists 1.
 rexists (output_pre+(channels_pre-1)*4).
 rexists (input_pre+(channels_pre-1)). rexists 1.
 unfold vsl_app;rewrite VF1.
 rewrite !logic_equiv_andp_assoc.
 repeat(eapply coq_prop_andp_right;[|first[assumption|lia]]).
 sepcon_assoc_change;cancel.
Qed.
Print Assumptions proof_of_test_rvv_entail_wit_21.
