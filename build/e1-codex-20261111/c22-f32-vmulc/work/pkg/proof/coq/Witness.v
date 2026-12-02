From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import FloatLib.
From VektoRvv Require Import RvvModel RvvNan.
From C22 Require Import Model Observation.
Import ListNotations.
Local Open Scope Z_scope.
Definition Winput : list fp32 := [of32 0].
Definition Wvf (N a : Z) := Z.min N a.
Lemma witness_vsl_ok : forall N, 0 < N -> vsl_ok N (Wvf N).
Proof.
 intros N HN a Ha. unfold Wvf,vsetvl_rel.
 destruct (Z_le_dec a N).
 - rewrite Z.min_r by lia. left;auto.
 - rewrite Z.min_l by lia. destruct (Z_lt_dec a (2*N));[right;left|right;right];lia.
Qed.
Theorem spec_witness : forall N, 0<N ->
 0<4 /\ Z.rem 4 4=0 /\ (4096<>0) /\ (8192<>0) /\ (12288<>0) /\ (16384<>0) /\
 Zlength Winput=Z.quot 4 4 /\ vsl_ok N (Wvf N) /\
 outputs_related 1 (mul_values 1 Winput (of32 0)) (mul_values 1 Winput (of32 0)).
Proof.
 intros N HN. split;[lia|]. split;[reflexivity|].
 split;[lia|]. split;[lia|]. split;[lia|]. split;[lia|].
 split;[reflexivity|]. split;[apply witness_vsl_ok;assumption|].
 unfold outputs_related. split;[apply mul_values_length;lia|].
 split;[apply mul_values_length;lia|]. intros i Hi. apply nan_eqv_refl.
Qed.
Print Assumptions spec_witness.
