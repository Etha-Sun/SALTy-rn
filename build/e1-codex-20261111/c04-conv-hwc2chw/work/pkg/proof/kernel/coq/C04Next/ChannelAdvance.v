(* The latch advances an existing, live lane by four byte channel strides. *)
From Coq Require Import ZArith Lia Ring.
From C04Join Require Import JoinModel.
Local Open Scope Z_scope.
Lemma advance_channel_lane : forall base cs cn block lane,
 0<=lane<=3 -> 4*block<cn ->
 0<=base+(4*block+lane)*cs<2^64 ->
 c04_u64 (c04_channel (base+4*(block-1)*cs) cs (cn-4*(block-1)) lane+4*cs)
 =base+(4*block+lane)*cs.
Proof.
 intros base cs cn block lane Hl Hb Hr.
 unfold c04_channel; rewrite Z.min_l by lia.
 unfold c04_u64.
 replace (base+4*(block-1)*cs+cs*lane+4*cs) with (base+(4*block+lane)*cs) by ring.
 apply Z.mod_small; assumption.
Qed.
Print Assumptions advance_channel_lane.
