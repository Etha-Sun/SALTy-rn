From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import FloatLib.
From VektoRvv Require Import RvvModel.
From C14 Require Import RvvLane NeonLane Observation.
Import ListNotations.
Local Open Scope Z_scope.
Definition Winput : list fp32 := [of32 0].
Definition Woutput : list fp32 := [of32 0].
Definition Wvf (N a : Z) := Z.min N a.
Lemma witness_vsl_ok : forall N, 0 < N -> vsl_ok N (Wvf N).
Proof.
  intros N HN a Ha. unfold Wvf, vsetvl_rel.
  destruct (Z_le_dec a N).
  - rewrite Z.min_r by lia. left. auto.
  - rewrite Z.min_l by lia. destruct (Z_lt_dec a (2*N)); [right; left | right; right]; lia.
Qed.
Theorem spec_witness : forall N,
  0 < N ->
  0 < 4 /\ Z.rem 4 4 = 0 /\ (4096<>0) /\ (8192<>0) /\ (12288<>0) /\
  vsl_ok N (Wvf N) /\ Zlength Winput=Z.quot 4 4 /\
  neon_values (Z.quot 4 4) Winput Woutput /\
  rnd_rvv_values (Z.quot 4 4) Winput=Woutput /\
  outputs_related (Z.quot 4 4) Woutput Woutput.
Proof.
  intros N HN.
  split; [lia|]. split; [reflexivity|].
  split; [lia|]. split; [lia|]. split; [lia|].
  split; [apply witness_vsl_ok; assumption|].
  split; [reflexivity|].
  split.
  - unfold neon_values. split; [reflexivity|].
    intros j Hj. change (0 <= j < 1) in Hj.
    assert (j=0) by lia. subst j. exists false. vm_compute. reflexivity.
  - split; [vm_compute; reflexivity|].
    unfold outputs_related. split; [reflexivity|]. split; [reflexivity|].
    intros j Hj. change (0 <= j < 1) in Hj.
    assert (j=0) by lia. subst j. left. reflexivity.
Qed.
