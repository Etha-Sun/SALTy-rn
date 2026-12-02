From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import Mem SeparationLogic.
From Qs8Rdsum Require Import NeonState.
Require Import KernelFacts KernelMemoryFacts NeonInitFacts NeonControlFacts.
From RdsumNeon Require Import flat_goal.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Local Opaque rd_mem IntArray.full UIntArray.full e1_prefix e1_v32 e1_zero.
Require Import NeonR53Facts.
Lemma proof_of_test_neon_entail_wit_14 : test_neon_entail_wit_14.
Proof. unfold test_neon_entail_wit_14;left;intros.
cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *;rewrite ?local_field_address.
repeat match goal with H:e1_ptr_gate channels ?p ?q |- _=>
 let E:=fresh in assert(E:p=q)by(unfold e1_ptr_gate in H;destruct H;lia);clear H end.
prop_apply(e1_mem_addresses M0). Intros_p HA.
assert(P:rd_present M0 input).
{ match goal with H:e1_inputs M0 input_pre rows_pre channels_pre input_stride_pre |- _=>
 unfold e1_inputs in H;pose proof(H 0(channels_pre-channels)ltac:(lia)ltac:(lia))as HP;
 unfold e1_row_address in HP;replace(input_pre+0*input_stride_pre+(channels_pre-channels))with input in HP by lia;exact HP end. }
pose proof(HA input P)as Hinput.
assert(U:unsigned_last_nbits input 64=input).
{ apply unsigned_last_nbits_eq;change(0<=input<18446744073709551616);lia. }
rewrite PreH2,neon_r53_signed_batches by lia.
pose proof(neon_r53_quotient rows_pre ltac:(lia)).
rewrite neon_r53_ceil by lia.
rewrite !Z.sub_diag,!neon_v32_zero.
unfold e1_ptr_gate,e1_progress,e1_u64.
rewrite !unsigned_unsigned_add_l,!unsigned_unsigned_add_r by lia.
repeat rewrite Z.add_0_l. repeat rewrite Z.mul_0_l. repeat rewrite Z.add_0_r. repeat rewrite Z.sub_diag. repeat rewrite Z.mod_0_l by lia.
rewrite U.
andp_assoc_change.
pose proof(e1_ceil252_bounds rows_pre ltac:(lia)).
repeat(eapply coq_prop_andp_right;[|first[reflexivity|assumption|solve[intuition lia]]]).
sepcon_assoc_change;cancel;entailer!.
Qed.
Print Assumptions proof_of_test_neon_entail_wit_14.
