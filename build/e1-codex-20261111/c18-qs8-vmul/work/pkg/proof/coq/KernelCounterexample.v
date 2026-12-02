From Coq Require Import ZArith List Lia.
From NeonLib Require Import NeonLib.
From Qs8Model Require Import KernelModel ComparatorModel.
Import ListNotations.
Local Open Scope Z_scope.
Definition qs8_witness_scale := NeonLib.of32 1056964608.
Lemma qs8_neon_model_witness : qs8_neon_list 0 0 qs8_witness_scale 1 (-128) 127 [1] [1]=[1].
Proof. vm_compute;reflexivity. Qed.
Lemma qs8_rvv_model_witness : qs8_rvv_list 0 0 qs8_witness_scale 1 (-128) 127 [1] [1]=[2].
Proof. vm_compute;reflexivity. Qed.
Theorem qs8_comparator_witness :
 qs8_cmp_result 0 (qs8_neon_list 0 0 qs8_witness_scale 1 (-128) 127 [1] [1])
 (qs8_rvv_list 0 0 qs8_witness_scale 1 (-128) 127 [1] [1]).
Proof.
 rewrite qs8_neon_model_witness,qs8_rvv_model_witness.
 unfold qs8_cmp_result. right. split;[reflexivity|discriminate].
Qed.
Theorem qs8_strict_model_failure :
 qs8_neon_list 0 0 qs8_witness_scale 1 (-128) 127 [1] [1]<>
 qs8_rvv_list 0 0 qs8_witness_scale 1 (-128) 127 [1] [1].
Proof. rewrite qs8_neon_model_witness,qs8_rvv_model_witness;discriminate. Qed.
Print Assumptions qs8_comparator_witness.
Print Assumptions qs8_strict_model_failure.
