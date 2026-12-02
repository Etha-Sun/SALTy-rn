Require Import C03Msg35Support.Math C03Msg35Support.WeightBounds C03Msg35Support.GroupTail.
From Coq Require Import ZArith Lia.
Local Open Scope Z_scope.
Lemma group_bias_bounds n c ks kc:
 0<c<=n ->8<=ks ->4<=kc ->
 0<=(n-c)÷8*(ks÷8*(kc÷4)+1)<(n+7)÷8*(ks÷8*(kc÷4)+1).
Proof.
 intros HC HS HK.
 assert(0<=ks÷8)by(apply Z.quot_pos;lia).
 assert(0<=kc÷4)by(apply Z.quot_pos;lia).
 pose proof(group_segment_bounds n c (ks÷8*(kc÷4)) 0 HC ltac:(nia) ltac:(nia));lia.
Qed.
Lemma group_pair_bounds n c ks kc p k:
 0<c<=n ->8<=ks ->4<=kc ->Z.rem ks 8=0 ->0<p<=ks ->Z.rem p 8=0 ->
 Z.rem kc 4=0 ->8<=k<=kc ->Z.rem k 4=0 ->
 let b:=(n-c)÷8*(ks÷8*(kc÷4)+1)+1+(ks-p)÷8*(kc÷4)+(kc-k)÷4 in
 0<=b /\ b+1<(n+7)÷8*(ks÷8*(kc÷4)+1).
Proof.
 intros HC HS HK HSR HP HPR HKR Hkk Hkr;cbn zeta.
 pose proof(entry_bounds ks p HS HSR ltac:(lia) HPR ltac:(lia))as HE.
 pose proof(remaining_geometry kc k 2 HKR ltac:(lia) Hkr ltac:(lia) ltac:(lia))as HQ.
 assert(HKpos:0<kc÷4)by(rewrite Z.quot_div_nonneg by lia;apply Z.div_str_pos;lia).
 assert(HEpos:0<=ks÷8)by(apply Z.quot_pos;lia).
 pose proof(group_weight_bounds n c (ks÷8)(kc÷4)((ks-p)÷8)((kc-k)÷4) HC HEpos HKpos HE ltac:(lia))as H0.
 pose proof(group_weight_bounds n c (ks÷8)(kc÷4)((ks-p)÷8)((kc-k)÷4+1) HC HEpos HKpos HE ltac:(lia))as H1;lia.
Qed.
