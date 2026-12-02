From Coq Require Import ZArith Lia List.
From SimpleC.SL Require Import SeparationLogic.
From NeonCore Require Import Model.
From NeonStrategy Require Import kernel_neon_array_strategy_goal.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
Lemma kernel_neon_array_strategy1_correctness : kernel_neon_array_strategy1.
Proof.
 unfold kernel_neon_array_strategy1;intros p L0 n;Intros.
 sep_apply(UIntArray.full_to_mixed_full p n L0).
 entailer!.
 Intros_R. apply_sepcon_adjoint. Intros. subst.
 unfold n_some;entailer!.
Qed.
Lemma kernel_neon_array_strategy2_correctness : kernel_neon_array_strategy2.
Proof.
 unfold kernel_neon_array_strategy2;intros p L0 n;Intros.
 unfold n_some;sep_apply(UIntArray.mixed_full_to_full p n L0).
 entailer!. apply_sepcon_adjoint;entailer!.
Qed.
Print Assumptions kernel_neon_array_strategy1_correctness.
Print Assumptions kernel_neon_array_strategy2_correctness.
Lemma kernel_neon_array_strategy3_correctness : kernel_neon_array_strategy3.
Proof.
 unfold kernel_neon_array_strategy3;intros k m n b L0;Intros.
 sep_apply(n_uint_split3 b n k m L0 ltac:(lia) ltac:(lia) ltac:(lia)).
 sep_apply(UIntArray.full_to_undef_full (b+k*sizeof(UINT)) m (sublist k (k+m) L0)).
 entailer!.
 apply_sepcon_adjoint;entailer!.
Qed.
Print Assumptions kernel_neon_array_strategy3_correctness.
Lemma kernel_neon_array_strategy4_correctness : kernel_neon_array_strategy4.
Proof.
 unfold kernel_neon_array_strategy4;intros k m n b p L0;Intros;subst p.
 sep_apply(n_uint_split3 b n k m L0 ltac:(lia) ltac:(lia) ltac:(lia)).
 sep_apply(UIntArray.full_to_undef_full (b+k*sizeof(UINT)) m (sublist k (k+m) L0)).
 entailer!.
 apply_sepcon_adjoint;entailer!.
Qed.
Print Assumptions kernel_neon_array_strategy4_correctness.
Lemma kernel_neon_array_strategy5_correctness : kernel_neon_array_strategy5.
Proof.
 unfold kernel_neon_array_strategy5;intros k d m n b p L0;Intros;subst p.
 replace(b+k*sizeof(UINT)+d*sizeof(UINT)) with(b+(k+d)*sizeof(UINT)) by ring.
 replace(n-k-d-m) with(n-(k+d)-m) by ring.
 sep_apply(n_uint_split3 b n (k+d) m L0 ltac:(lia) ltac:(lia) ltac:(lia)).
 sep_apply(UIntArray.full_to_undef_full (b+(k+d)*sizeof(UINT)) m (sublist (k+d) (k+d+m) L0)).
 entailer!.
 apply_sepcon_adjoint;entailer!.
Qed.
Print Assumptions kernel_neon_array_strategy5_correctness.
Lemma kernel_neon_array_strategy6_correctness : kernel_neon_array_strategy6.
Proof.
 unfold kernel_neon_array_strategy6;intros p k b d;Intros;subst p.
 replace(b+(k+d)*sizeof(UINT)) with(b+k*sizeof(UINT)+d*sizeof(UINT)) by ring.
 entailer!;apply_sepcon_adjoint;entailer!.
Qed.
Print Assumptions kernel_neon_array_strategy6_correctness.
Lemma kernel_neon_array_strategy7_correctness : kernel_neon_array_strategy7.
Proof.
 unfold kernel_neon_array_strategy7;intros c;Intros.
 pose proof(n_bit4_nonzero c ltac:(lia) ltac:(assumption)) as [HB HC].
 entailer!;apply_sepcon_adjoint;entailer!.
Qed.
Lemma kernel_neon_array_strategy8_correctness : kernel_neon_array_strategy8.
Proof.
 unfold kernel_neon_array_strategy8;intros c;Intros.
 pose proof(n_bit2_nonzero c ltac:(lia) ltac:(assumption)) as [HB HC].
 entailer!;apply_sepcon_adjoint;entailer!.
Qed.
Print Assumptions kernel_neon_array_strategy7_correctness.
Print Assumptions kernel_neon_array_strategy8_correctness.
