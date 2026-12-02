From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import Mem SeparationLogic.
From Qs8Rdsum Require Import NeonState.
From NeonLib Require Import NeonLib.
Require Import KernelMemoryFacts NeonControlFacts NeonPointerFacts NeonIterationFacts NeonKernelFacts NeonGroupFacts.
From RdsumNeon Require Import flat_goal.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Local Opaque rd_mem e1_v16 e1_v32 e1_prefix e1_inputs e1_zero UIntArray.full IntArray.full UShortArray.full UCharArray.full CharArray.full.
Require Import NeonScalarFacts KernelOutputFacts.
Local Transparent e1_inputs.
Lemma proof_of_test_neon_safety_wit_222 : test_neon_safety_wit_222.
Proof. unfold test_neon_safety_wit_222;left;intros.
cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
prop_apply(rd_mem_range M0). Intros_p HB.
rewrite PreH1.
rewrite (neon_v32_ext2_lane0 M0 input_pre rows_pre channels_pre input_stride_pre (channels_pre-channels+0)) by (assumption||lia).
rewrite !Znth_sublist by (rewrite ?Zlength_sublist by lia;lia).
pose proof(e1_result_bounds M0 input_pre rows_pre channels_pre input_stride_pre Init ((channels_pre-channels+0)+2) ltac:(lia) ltac:(assumption) ltac:(assumption) ltac:(assumption) ltac:(lia) HB) as Bounds.
repeat match goal with H:Z.land channels ?mask = ?v |-context[Z.land channels ?mask]=>rewrite H end.
repeat match goal with |-context[Znth ?j Init 0]=>
 assert_fails(unify j ((channels_pre-channels+0)+2));let E:=fresh in assert(E:j=(channels_pre-channels+0)+2)by lia;rewrite E end.
repeat rewrite Z.add_0_r in *.

entailer_with ltac:(lia).
Qed.
Print Assumptions proof_of_test_neon_safety_wit_222.
