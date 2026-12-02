From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import FloatLib.
From VektoRvv Require Import RvvModel.
From C26 Require Import RvvLane KernelModel Observation.
Import ListNotations.
Local Open Scope Z_scope.
Definition Winput : list fp32 := [of32 0].
Definition Wvf (N a:Z):Z := Z.min N a.
Lemma witness_vsl_ok : forall N,0<N ->vsl_ok N (Wvf N).
Proof.
 intros N HN a Ha;unfold Wvf,vsetvl_rel.
 destruct (Z_le_dec a N).
 - rewrite Z.min_r by lia;left;auto.
 - rewrite Z.min_l by lia;destruct (Z_lt_dec a (2*N));[right;left|right;right];lia.
Qed.
Theorem spec_witness : forall N,0<N ->
 0<4 /\ Z.rem 4 4=0 /\ 4096<>0 /\ 8192<>0 /\ 12288<>0 /\ 16384<>0 /\
 vsl_ok N (Wvf N) /\ no_nan Winput /\ Zlength Winput=Z.quot 4 4 /\
 outputs_related 1 (neon_min_values 1 1 Winput Winput) (min_values 1 Winput Winput).
Proof.
 intros N HN;repeat split;try lia;try reflexivity.
 - apply witness_vsl_ok;assumption.
 - intros j Hj;change (0<=j<1) in Hj;assert (j=0) by lia;subst;reflexivity.
 - intros j Hj;change (0<=j<1) in Hj;assert (j=0) by lia;subst;left;reflexivity.
Qed.
Print Assumptions spec_witness.
