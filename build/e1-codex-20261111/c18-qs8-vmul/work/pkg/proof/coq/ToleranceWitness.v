From Coq Require Import ZArith Reals Lia Lra.
From Qs8Model Require Import ModelTolerance ReadWitness KernelCounterexample.
From NeonLib Require Import NeonLib.
Local Open Scope Z_scope.
Lemma qs8_tolerance_witness_domain : qs8_tolerance_domain qs8_witness_scale 1.
Proof.
 unfold qs8_tolerance_domain,qs8_witness_scale. split;[reflexivity|]. split;[|lia].
 change(/65536<=8388608*/16777216<256)%R. split;lra.
Qed.
Theorem qs8_tolerance_witness_exists : exists sc oz,
 qs8_tolerance_domain sc oz /\ sc=qs8_witness_scale /\oz=1.
Proof. exists qs8_witness_scale,1. split;[exact qs8_tolerance_witness_domain|split;reflexivity]. Qed.
Print Assumptions qs8_tolerance_witness_domain.
Print Assumptions qs8_tolerance_witness_exists.
