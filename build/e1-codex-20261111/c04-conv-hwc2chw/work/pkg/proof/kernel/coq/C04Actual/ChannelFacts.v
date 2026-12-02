(* Address bounds for live output rows and existing channel lanes. *)
From Coq Require Import ZArith Lia.
From C04Spec Require Import Model.
From C04Join Require Import JoinModel.
Local Open Scope Z_scope.
Lemma channel_address_range : forall output hs cs h n cn finish y ch,
 output_layout output hs cs h n cn finish ->
 0<n -> 0<cn -> 0<=y<finish -> 0<=ch<cn ->
 0<=output+hs*y+ch*cs<2^64.
Proof.
 intros output hs cs h n cn finish y ch HL Hn Hcn Hy Hch.
 unfold output_layout in HL; decompose [and] HL.
 assert (1<=(n+1)/2) by (apply Z.div_le_lower_bound;lia).
 assert (0<hs) by nia. assert (0<cs) by nia.
 split; nia.
Qed.
Lemma channel_address1_range : forall output hs cs h n cn finish y ch,
 output_layout output hs cs h n cn finish ->
 0<n -> 0<cn -> 0<=y<finish -> 0<=ch<cn ->
 0<=c04_output1 output hs y finish+ch*cs<2^64.
Proof.
 intros; unfold c04_output1; destruct (Z.ltb_spec finish (y+2));
 eapply channel_address_range; eassumption || lia.
Qed.
Print Assumptions channel_address_range.
Print Assumptions channel_address1_range.
