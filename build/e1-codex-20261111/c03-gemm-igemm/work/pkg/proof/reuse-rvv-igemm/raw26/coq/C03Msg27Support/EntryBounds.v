From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Lemma zero_length_tail : forall A (T:list A),Zlength T=0 ->T=nil.
Proof. intros. apply length_zero_iff_nil. rewrite Zlength_correct in H. lia. Qed.
Lemma packed_tile_bounds : forall n k e bw,
 0<n ->0<=k ->0<=e ->0<bw ->
 bw+4*((8*((n+7) ÷ 8))*(e*k+1))<=UINT64_MAX ->
 0<=e*k /\ 0<=1+e*k /\ 0<=8*(1+e*k)<=UINT64_MAX.
Proof.
 intros n k e bw Hn Hk He Hbw Hspan.
 pose proof(Z.quot_le_lower_bound (n+7) 8 1 ltac:(lia) ltac:(lia)) as HP.
 assert(Hmul:0<=e*k)by nia.
 assert(Hmore:e*k+1<=((n+7) ÷ 8)*(e*k+1))by nia.
 repeat split;nia.
Qed.
Print Assumptions packed_tile_bounds.
