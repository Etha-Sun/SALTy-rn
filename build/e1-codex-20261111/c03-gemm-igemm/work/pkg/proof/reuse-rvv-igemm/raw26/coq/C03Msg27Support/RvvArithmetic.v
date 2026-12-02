From Coq Require Import ZArith Lia.
Require Import C03Msg27Support.EntryFacts.
Local Open Scope Z_scope.
Lemma exact_quot_shift : forall delta stride off,
 stride<>0 ->Z.rem delta stride=0 ->
 Z.quot (delta+stride*off) stride=Z.quot delta stride+off.
Proof.
 intros delta stride off HS HR.
 pose proof(Z.quot_rem delta stride HS)as HD.
 replace(delta+stride*off)with((Z.quot delta stride+off)*stride)by nia.
 rewrite Z.quot_mul by assumption. reflexivity.
Qed.
Lemma packed_address_group : forall bw g off,
 Z.quot((bw+32*g)+4*(8*off)-bw)32=g+off.
Proof.
 intros. replace((bw+32*g)+4*(8*off)-bw)with((g+off)*32)by ring.
 rewrite Z.quot_mul by lia. reflexivity.
Qed.
Lemma unroll_four_bounds : forall k q,
 0<=k ->0<=q ->Z.rem q 4=0 ->q<Z.land k(Z.lnot 3) ->q+4<=k.
Proof.
 intros k q HK HQ HR HB. rewrite align_depth_four in HB.
 pose proof(Z.quot_rem q 4 ltac:(lia))as HD.
 pose proof(Z.div_mod k 4 ltac:(lia))as KD.
 pose proof(Z.mod_pos_bound k 4 ltac:(lia))as KR. lia.
Qed.
Lemma unroll_four_exit : forall k q,
 0<=k ->0<=q<=k ->Z.rem q 4=0 ->Z.land k(Z.lnot 3)<=q ->
 q=Z.land k(Z.lnot 3).
Proof.
 intros k q HK HQ HR HB. rewrite align_depth_four in *.
 pose proof(Z.quot_rem q 4 ltac:(lia))as HD.
 pose proof(Z.div_mod k 4 ltac:(lia))as KD.
 pose proof(Z.mod_pos_bound k 4 ltac:(lia))as KR. lia.
Qed.
Print Assumptions exact_quot_shift.
Print Assumptions packed_address_group.
Print Assumptions unroll_four_bounds.
Print Assumptions unroll_four_exit.
