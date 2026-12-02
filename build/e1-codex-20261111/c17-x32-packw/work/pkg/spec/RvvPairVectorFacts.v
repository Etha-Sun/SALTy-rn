From Coq Require Import ZArith List Lia Ring Bool.
From AUXLib Require Import ListLib.
From VektoRvv Require Import RvvModel.
Local Open Scope Z_scope.
Lemma c17_rvv_pair_fields : forall N T A B j,
 0<N -> Zlength T=2*N -> 0<=j<N ->
 let R:=rv_vset_list N 1(rv_vset_list N 0 T A)B in
 Znth j R 0=Znth j A 0 /\ Znth(N+j)R 0=Znth j B 0.
Proof.
 intros N T A B j HN HT Hj. cbv zeta. split.
 - rewrite rv_vset_lane by(rewrite Zlength_vset,HT;lia).
   assert(Hout:(1*N<=?j)=false)by(apply Z.leb_gt;lia).
   rewrite Hout. cbn[andb].
   rewrite rv_vset_lane by(rewrite HT;lia).
   assert(Hlo:(0*N<=?j)=true)by(apply Z.leb_le;lia).
   assert(Hhi:(j<?(0+1)*N)=true)by(apply Z.ltb_lt;lia).
   rewrite Hlo,Hhi. cbn[andb]. f_equal;ring.
 - rewrite rv_vset_lane by(rewrite Zlength_vset,HT;lia).
   assert(Hlo:(1*N<=?N+j)=true)by(apply Z.leb_le;lia).
   assert(Hhi:(N+j<?(1+1)*N)=true)by(apply Z.ltb_lt;lia).
   rewrite Hlo,Hhi. cbn[andb]. f_equal;ring.
Qed.
Lemma c17_rvv_pair_store_lanes : forall N vl T A B j,
 0<N -> 0<=vl<=N -> Zlength T=2*N -> 0<=j<vl ->
 let R:=rv_vset_list N 1(rv_vset_list N 0 T A)B in
 Znth(2*j)(rv_vsseg_list 2 N vl R)0=Znth j A 0 /\
 Znth(2*j+1)(rv_vsseg_list 2 N vl R)0=Znth j B 0.
Proof.
 intros N vl T A B j HN Hvl HT Hj. cbv zeta.
 pose proof(c17_rvv_pair_fields N T A B j HN HT ltac:(lia))as[Ha Hb].
 split;rewrite rv_vsseg_lane by lia.
 - replace(2*j)with(0+j*2)by ring.
   rewrite Z.mod_add,Z.div_add by lia.
   replace(0 mod 2)with 0 by reflexivity. replace(0/2)with 0 by reflexivity.
   replace(0*N+(0+j))with j by ring;exact Ha.
 - replace(2*j+1)with(1+j*2)by ring.
   rewrite Z.mod_add,Z.div_add by lia.
   replace(1 mod 2)with 1 by reflexivity. replace(1/2)with 0 by reflexivity.
   replace(1*N+(0+j))with(N+j)by ring;exact Hb.
Qed.
Print Assumptions c17_rvv_pair_fields.
Print Assumptions c17_rvv_pair_store_lanes.
