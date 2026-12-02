From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From VektoRvv Require Import RvvModel.
From Qs8Rdsum Require Import RvvState.
Require Import KernelMemoryFacts RvvLane.
Local Open Scope Z_scope.
Lemma e1_v16_read_step : forall M b s col start count vl TA TB,
 0<=vl -> 0<=count ->
 (forall j,0<=j<vl -> -128<=rd_get M(b+(start+count)*s+col+j)<=127) ->
 rv_vwadd_wv_i16_list vl (e1_v16 M b s col start count vl ++ TA)
 (rv_vle_s8_list vl (rd_read M (b+(start+count)*s+col) vl) ++ TB)=
 e1_v16 M b s col start (count+1) vl.
Proof.
 intros M b s col start count vl TA TB Hvl Hcount Hbytes.
 unfold rv_vwadd_wv_i16_list,vmap2,e1_v16,rv_vle_s8_list.
 apply (proj2 (list_eq_ext _ _ 0));split.
 - rewrite !Zlength_vgen by lia;reflexivity.
 - intros j Hj;rewrite Zlength_vgen in Hj by lia.
   rewrite !Znth_vgen by lia.
   rewrite !app_Znth1 by (rewrite Zlength_vgen by lia;lia).
   rewrite !Znth_vgen by lia.
   rewrite rd_read_nth by lia.
   rewrite read_byte_exact by (apply Hbytes;lia).
   rewrite e1_range_step by lia.
   replace (b+(start+count)*s+col+j) with (b+(start+count)*s+(col+j)) by ring.
   unfold u16;rewrite Zplus_mod_idemp_l;reflexivity.
Qed.
Print Assumptions e1_v16_read_step.
Lemma e1_v32_batch : forall M b s col rows batch vl TW TN,
 0<=vl ->0<=rows ->0<=batch<=240 ->
 (forall j r,0<=j<vl ->0<=r<batch ->-128<=rd_get M(b+(rows+r)*s+(col+j))<=127) ->
 rv_vwadd_wv_i32_list vl (e1_v32 M b s col rows vl ++ TW)
 (e1_v16 M b s col rows batch vl ++ TN)=e1_v32 M b s col (rows+batch) vl.
Proof.
 intros M b s col rows batch vl TW TN Hvl Hrows Hbatch Hbyte.
 unfold rv_vwadd_wv_i32_list,vmap2,e1_v32,e1_v16.
 apply(proj2(list_eq_ext _ _ 0));split.
 - rewrite !Zlength_vgen by lia;reflexivity.
 - intros j Hj;rewrite Zlength_vgen in Hj by lia.
   rewrite !Znth_vgen by lia.
   rewrite !app_Znth1 by(rewrite Zlength_vgen by lia;lia).
   rewrite !Znth_vgen by lia.
   unfold rv_wadd32_16.
   rewrite s16_u16_small.
   + rewrite(e1_range_append M b s (col+j) 0 rows batch)by lia.
     replace(0+rows)with rows by lia.
     unfold u32;rewrite Zplus_mod_idemp_l;reflexivity.
   + pose proof(e1_range_bound M b s (col+j) rows batch (-128) 127 ltac:(lia))as E.
     specialize(E ltac:(intros;apply Hbyte;lia));lia.
Qed.
Print Assumptions e1_v32_batch.
