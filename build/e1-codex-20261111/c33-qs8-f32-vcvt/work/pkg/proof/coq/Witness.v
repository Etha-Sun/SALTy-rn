From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import FloatLib.
From VektoRvv Require Import RvvModel.
From C33 Require Import Model NeonLane Observation.
Import ListNotations.
Local Open Scope Z_scope.
Definition Winput : list Z := repeat 0 8.
Definition Wscale : fp32 := of32 1065353216.
Definition Woutput : list fp32 := [of32 0].
Theorem require_witness : forall N, 0 < N ->
 0<1 /\ 1<=4611686018427387903 /\ Z.rem 1 1=0 /\
 Zlength Winput=1+7 /\ -128<=0<=127 /\
 vsl0_ok N (fun a => Z.min a N).
Proof. intros N HN. split; [lia|]. split; [lia|]. split; [reflexivity|].
 split; [reflexivity|]. split; [lia|]. apply vsl0_nonempty; assumption. Qed.
Theorem output_witness :
 cvt_values 1 Winput 0 Wscale = Woutput /\ cvt_neon_rel 1 Winput 0 Wscale Woutput /\
 outputs_related 1 Woutput Woutput.
Proof.
 split; [vm_compute; reflexivity|]. split.
 - split; [reflexivity|]. intros j Hj. assert (j=0) by lia. subst j. exists false. vm_compute; reflexivity.
 - split; [reflexivity|]. split; [reflexivity|]. intros j Hj. assert(j=0) by lia. subst j. left; reflexivity.
Qed.
Print Assumptions require_witness.
Print Assumptions output_witness.
