From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
Require Export KernelInit.
Require Import VektoRvv.RvvModel QC4W.NibbleModel.
Local Open Scope Z_scope.
Lemma byte_weight_pair : forall p k j,
 0<=k -> k mod 2=0 ->
 byte_weight p k j=rv_sll8 (u8(Znth (16*(k/2)+j) (weights p) 0)) 4 /\
 byte_weight p (k+1) j=rv_and8 (u8(Znth (16*(k/2)+j) (weights p) 0)) (-16).
Proof.
 intros p k j Hk HE;unfold byte_weight;rewrite HE.
 assert (HD:(k+1)/2=k/2).
 { pose proof(Z.div_mod k 2 ltac:(lia));pose proof(Z.div_mod (k+1) 2 ltac:(lia));pose proof(Z.mod_pos_bound (k+1) 2 ltac:(lia));lia. }
 assert (HO:(k+1) mod 2=1).
 { pose proof(Z.div_mod k 2 ltac:(lia));pose proof(Z.div_mod (k+1) 2 ltac:(lia));lia. }
 rewrite HD,HO;split;reflexivity.
Qed.
Lemma wmul_u8_scalar : forall a x,rv_wmul8_16 a (u8 x)=rv_wmul8_16 a x.
Proof. intros;unfold rv_wmul8_16,s8,u8;rewrite Z.mod_mod by lia;reflexivity. Qed.
Lemma acc_pair_point : forall K d p zp A j,
 0<K ->0<=d<rounded_depth K ->d mod 2=0 ->
 acc_prefix (d+2) p zp j A=
 rv_wadd32_16
 (rv_wadd32_16 (acc_prefix d p zp j A)
 (rv_wmul8_16 (rv_sll8 (u8(Znth (16*loaded_pair (rounded_depth K) d+j) (weights p) 0)) 4) (Znth d A 0)))
 (rv_wmul8_16 (rv_and8 (u8(Znth (16*loaded_pair (rounded_depth K) d+j) (weights p) 0)) (-16)) (Znth (d+1) A 0)).
Proof.
 intros;rewrite loaded_pair_current by (try assumption;pose proof(rounded_depth_covers K ltac:(lia));tauto).
 rewrite acc_two_step by lia.
 destruct(byte_weight_pair p d j ltac:(lia) ltac:(lia)) as [HL HH].
 rewrite HL,HH,!wmul_u8_scalar;reflexivity.
Qed.
Print Assumptions byte_weight_pair.
Print Assumptions wmul_u8_scalar.
Print Assumptions acc_pair_point.
Lemma acc_pair_vectors : forall K d vl p zp A TA TW TL TM TH TN TI,
 0<K ->0<=d<rounded_depth K ->d mod 2=0 ->0<=vl ->
 rv_vwadd_wv_i32_list vl
 (app (rv_vwadd_wv_i32_list vl (app (vacc_model d vl p zp A) TA)
   (app (rv_vwmul_vx_i8_list vl
     (app (rv_vsll_vx_i8_list vl (app (wb_model K d vl p) TW) 4) TL)
     (Znth d A 0)) TM)) TI)
 (app (rv_vwmul_vx_i8_list vl
     (app (rv_vand_vx_i8_list vl (app (wb_model K d vl p) TW) (-16)) TH)
     (Znth (d+1) A 0)) TN)=vacc_model (d+2) vl p zp A.
Proof.
 intros;unfold rv_vwadd_wv_i32_list,rv_vwmul_vx_i8_list,
 rv_vsll_vx_i8_list,rv_vand_vx_i8_list,vmap1,vmap2,vacc_model,wb_model.
 apply(proj2(list_eq_ext _ _ 0));split.
 - rewrite !Zlength_vgen by lia;reflexivity.
 - intros j Hj;rewrite Zlength_vgen in Hj by lia.
   repeat first [rewrite Znth_vgen by lia|rewrite Znth_app_vgen by lia].
   symmetry;apply acc_pair_point;assumption.
Qed.
Print Assumptions acc_pair_vectors.
Lemma next_pair_cursor : forall K d,
 0<K ->0<=d ->d mod 2=0 ->d+2<rounded_depth K ->
 weight_cursor (rounded_depth K) d=16*loaded_pair (rounded_depth K) (d+2).
Proof.
 intros K d HK Hd HE Hnext.
 pose proof(rounded_depth_covers K HK) as [_ EK].
 assert (HE2:(d+2) mod 2=0) by (rewrite Z.add_mod by lia;rewrite HE;reflexivity).
 rewrite loaded_pair_current by lia;rewrite pair_div_step.
 unfold weight_cursor;rewrite Z.min_l;[reflexivity|].
 pose proof(Z.div_mod (rounded_depth K) 2 ltac:(lia));
 pose proof(Z.div_mod d 2 ltac:(lia));lia.
Qed.
Lemma prefetched_weights : forall K d vl p,
 0<K ->0<=d ->d mod 2=0 ->d+2<rounded_depth K ->0<=vl<=16 ->
 rv_vle_s8_list vl
 (sublist (weight_cursor (rounded_depth K) d) (8*rounded_depth K) (weights p))=
 wb_model K (d+2) vl p.
Proof.
 intros K d vl p HK Hd HE Hnext Hvl.
 pose proof(rounded_depth_covers K HK) as [_ EK].
 pose proof(rounded_depth_positive K HK) as HP.
 pose proof(prefetch_read_bound (rounded_depth K) d HP EK ltac:(lia) HE Hnext) as HB.
 pose proof(cursor_within_weights (rounded_depth K) d HP ltac:(lia)) as HC.
 unfold rv_vle_s8_list,wb_model.
 apply(proj2(list_eq_ext _ _ 0));split.
 - rewrite !Zlength_vgen by lia;reflexivity.
 - intros j Hj;rewrite Zlength_vgen in Hj by lia.
   rewrite !Znth_vgen by lia;rewrite Znth_sublist by lia.
   rewrite <-next_pair_cursor by assumption.
   replace (j+weight_cursor (rounded_depth K) d) with (weight_cursor (rounded_depth K) d+j) by ring.
   reflexivity.
Qed.
Lemma retained_weights : forall K d vl p,
 0<K ->0<=d<rounded_depth K ->d mod 2=0 ->rounded_depth K<=d+2 ->
 wb_model K (d+2) vl p=wb_model K d vl p.
Proof.
 intros K d vl p HK Hd HE Hlast.
 pose proof(rounded_depth_covers K HK) as [_ EK].
 pose proof(rounded_depth_positive K HK) as HP.
 destruct(prefetch_step (rounded_depth K) d HP EK Hd HE) as [_ [_ HS]].
 destruct(HS Hlast) as [HL HC].
 unfold wb_model;rewrite HL;reflexivity.
Qed.
Print Assumptions next_pair_cursor.
Print Assumptions prefetched_weights.
Print Assumptions retained_weights.
