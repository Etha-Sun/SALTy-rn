From Coq Require Import ZArith Lia List.
From AUXLib Require Import ListLib.
From Qu8Rdsum Require Import BoptModel RowFacts.
From VektoRvv Require Import RvvModel.
From BoptVCs Require Import BoptFacts.
Import ListNotations.
Local Open Scope Z_scope.

Lemma b_nth_map_seq : forall (f:Z->Z) vl j,
 0<=j<vl -> Znth j (map (fun k=>f (Z.of_nat k)) (seq 0 (Z.to_nat vl))) 0=f j.
Proof.
 intros f vl j Hj;unfold Znth.
 assert (HL:(Z.to_nat j<length (map (fun k=>f(Z.of_nat k)) (seq 0 (Z.to_nat vl))))%nat)
 by (rewrite length_map,length_seq;lia).
 rewrite (nth_indep _ 0 (f 0) HL).
 etransitivity;[exact (map_nth (fun k=>f(Z.of_nat k)) (seq 0 (Z.to_nat vl)) 0%nat (Z.to_nat j))|].
 rewrite seq_nth by lia. cbn. rewrite Z2Nat.id by lia. reflexivity.
Qed.
Lemma b_reg32_nth : forall M base stride col done vl j,0<=j<vl ->
 Znth j (b_reg32 M base stride col done vl) 0=rs_u32(rd_column M base done stride (col+j)).
Proof. intros;unfold b_reg32;exact (b_nth_map_seq (fun x=>rs_u32(rd_column M base done stride (col+x))) vl j H). Qed.
Lemma b_reg16_nth : forall M base stride col start done vl j,0<=j<vl ->
 Znth j (b_reg16 M base stride col start done vl) 0=rs_u16(rd_column M (base+start*stride) done stride (col+j)).
Proof. intros;unfold b_reg16;exact (b_nth_map_seq (fun x=>rs_u16(rd_column M (base+start*stride) done stride (col+x))) vl j H). Qed.
Lemma b_list_ext : forall (A B:list Z), Zlength A=Zlength B ->
 (forall j,0<=j<Zlength A -> Znth j A 0=Znth j B 0) -> A=B.
Proof.
 intros A B HL HN;apply (nth_ext _ _ 0 0).
 - rewrite !Zlength_correct in HL;lia.
 - intros n Hn. specialize(HN (Z.of_nat n)).
   unfold Znth in HN;rewrite Nat2Z.id in HN;apply HN;rewrite Zlength_correct;lia.
Qed.
Lemma b_load_nth : forall M p vl j,0<=j<vl ->
 Znth j (rv_vle_u8_list vl (sublist 0 vl (rd_read M p vl))) 0=rd_get M(p+j).
Proof.
 intros;unfold rv_vle_u8_list;rewrite Znth_vgen by lia.
 rewrite Znth_sublist0 by lia. apply rd_read_nth;lia.
Qed.
Lemma b_vmap1_nth : forall f vl A j,0<=j<vl ->
 Znth j (vmap1 f vl A) 0=f(Znth j A 0).
Proof. intros;unfold vmap1;rewrite Znth_vgen by lia;reflexivity. Qed.
Lemma b_vmap2_nth : forall f vl A B j,0<=j<vl ->
 Znth j (vmap2 f vl A B) 0=f(Znth j A 0)(Znth j B 0).
Proof. intros;unfold vmap2;rewrite Znth_vgen by lia;reflexivity. Qed.
Lemma b_column_succ : forall M base stride col done,0<=done ->
 rd_column M base (done+1) stride col=rd_column M base done stride col+rd_get M(base+done*stride+col).
Proof.
 intros;rewrite rd_column_append by lia.
 change (rd_column M base done stride col + (0+rd_get M(rd_row_address (base+done*stride) stride 0 col)) = rd_column M base done stride col+rd_get M(base+done*stride+col)).
 unfold rd_row_address;rewrite Z.mul_0_l,Z.add_0_r,Z.add_0_l;reflexivity.
Qed.
Lemma b_u8_exact : forall x,0<=x<=255 -> u8 x=x.
Proof. intros;unfold u8;apply Z.mod_small;lia. Qed.
Lemma b_tail_lane : forall M base rows channels stride col done vl j,
 (forall p,rd_present M p ->0<=rd_get M p<=255) ->
 rd_inputs M base rows channels stride ->
 0<=done<rows -> 0<=col ->col+vl<=channels -> 0<=j<vl ->
 u32 (rs_u32(rd_column M base done stride (col+j))+
      u16(u8(rd_get M(base+col+done*stride+j))))=
 rs_u32(rd_column M base (done+1) stride (col+j)).
Proof.
 intros M base rows channels stride col done vl j HR HI Hd Hc Hcv Hj.
 assert(HB:0<=rd_get M(base+col+done*stride+j)<=255).
 { apply HR;replace(base+col+done*stride+j) with(rd_row_address base stride done (col+j)) by (unfold rd_row_address;ring);apply HI;lia. }
 rewrite b_u8_exact by assumption.
 unfold u16;rewrite Z.mod_small by lia.
 change (rs_u32(rs_u32(rd_column M base done stride (col+j))+rd_get M(base+col+done*stride+j))=rs_u32(rd_column M base (done+1) stride (col+j))).
 rewrite rs_u32_add_l,b_column_succ by lia.
 f_equal;f_equal;f_equal;ring.
Qed.
Print Assumptions b_reg32_nth.
Print Assumptions b_reg16_nth.
Print Assumptions b_tail_lane.
Lemma b_tail_vector : forall M base rows channels stride col done vl TA TB TC,
 (forall p,rd_present M p ->0<=rd_get M p<=255) ->
 rd_inputs M base rows channels stride ->
 0<=done<rows -> 0<=col ->col+vl<=channels ->0<=vl ->
 rv_vwaddu32_16_list vl
  (b_reg32 M base stride col done vl++TA)
  (rv_vzext8_list vl (rv_vle_u8_list vl
    (sublist 0 vl (rd_read M (base+col+done*stride) vl))++TB)++TC)=
 b_reg32 M base stride col (done+1) vl.
Proof.
 intros M base rows channels stride col done vl TA TB TC HR HI Hd Hcol Hcv Hvl.
 apply b_list_ext.
 - unfold rv_vwaddu32_16_list;rewrite Zlength_vmap2,b_reg32_length by lia;reflexivity.
 - intros j Hj;unfold rv_vwaddu32_16_list in *;rewrite Zlength_vmap2 in Hj by lia.
   rewrite b_vmap2_nth by lia.
   rewrite app_Znth1 by (rewrite b_reg32_length by lia;lia).
   rewrite b_reg32_nth by lia.
   rewrite app_Znth1 by (unfold rv_vzext8_list;rewrite Zlength_vmap1 by lia;lia).
   unfold rv_vzext8_list;rewrite b_vmap1_nth by lia.
   rewrite app_Znth1 by (rewrite Zlength_vle_u8 by lia;lia).
   rewrite b_load_nth,b_reg32_nth by lia.
   apply b_tail_lane with(rows:=rows)(channels:=channels)(vl:=vl);assumption.
Qed.
Print Assumptions b_tail_vector.
Lemma b_pair16 : forall a b,0<=a<=255 ->0<=b<=255 ->
 u16(u8 a+u8 b)=a+b.
Proof. intros;rewrite !b_u8_exact by lia;unfold u16;apply Z.mod_small;lia. Qed.
Lemma b_tree16_scalar : forall acc a b c d e f g h,
 0<=a<=255 ->0<=b<=255 ->0<=c<=255 ->0<=d<=255 ->
 0<=e<=255 ->0<=f<=255 ->0<=g<=255 ->0<=h<=255 ->
 u16(rs_u16 acc+u16(u16(u16(u8 a+u8 b)+u16(u8 c+u8 d))+
                         u16(u16(u8 e+u8 f)+u16(u8 g+u8 h))))=
 rs_u16(acc+a+b+c+d+e+f+g+h).
Proof.
 intros. rewrite !b_pair16 by lia.
 unfold u16.
 rewrite (Z.mod_small (a+b+(c+d)) 65536) by lia.
 rewrite (Z.mod_small (e+f+(g+h)) 65536) by lia.
 rewrite (Z.mod_small (a+b+(c+d)+(e+f+(g+h))) 65536) by lia.
 unfold rs_u16,unsigned_last_nbits;change (2^16) with 65536.
 rewrite Z.add_mod_idemp_l by lia.
 f_equal;ring.
Qed.
Lemma b_column_eight : forall M base stride col done,0<=done ->
 rd_column M base (done+8) stride col=
 rd_column M base done stride col+
 rd_get M(base+(done+0)*stride+col)+rd_get M(base+(done+1)*stride+col)+
 rd_get M(base+(done+2)*stride+col)+rd_get M(base+(done+3)*stride+col)+
 rd_get M(base+(done+4)*stride+col)+rd_get M(base+(done+5)*stride+col)+
 rd_get M(base+(done+6)*stride+col)+rd_get M(base+(done+7)*stride+col).
Proof.
 intros.
 replace (done+8) with ((done+7)+1) by ring.
 rewrite (b_column_succ M base stride col (done+7)) by lia.
 replace (done+7) with ((done+6)+1) by ring.
 rewrite (b_column_succ M base stride col (done+6)) by lia.
 replace (done+6) with ((done+5)+1) by ring.
 rewrite (b_column_succ M base stride col (done+5)) by lia.
 replace (done+5) with ((done+4)+1) by ring.
 rewrite (b_column_succ M base stride col (done+4)) by lia.
 replace (done+4) with ((done+3)+1) by ring.
 rewrite (b_column_succ M base stride col (done+3)) by lia.
 replace (done+3) with ((done+2)+1) by ring.
 rewrite (b_column_succ M base stride col (done+2)) by lia.
 replace (done+2) with ((done+1)+1) by ring.
 rewrite (b_column_succ M base stride col (done+1)) by lia.
 replace (done+1) with ((done+0)+1) by ring.
 rewrite (b_column_succ M base stride col (done+0)) by lia.
 rewrite !Z.add_0_r. ring.
Qed.
Lemma b_reg16_exact : forall M base rows channels stride col start done j,
 (forall p,rd_present M p ->0<=rd_get M p<=255) ->
 rd_inputs M base rows channels stride ->0<=start ->0<=done<=256 ->start+done<=rows ->
 0<=col+j<channels ->
 rs_u16(rd_column M (base+start*stride) done stride (col+j))=
 rd_column M (base+start*stride) done stride (col+j).
Proof.
 intros M base rows channels stride col start done j HR HI Hstart Hdone Hend Hj.
 assert(HB:0<=rd_column M (base+start*stride) done stride (col+j)<=255*done).
 { pose proof(rd_column_bound M (base+start*stride) stride (col+j) done 0 255 ltac:(lia)) as HH.
   cbn in HH;apply HH;intros i Hi;apply HR.
   replace(rd_row_address (base+start*stride) stride i (col+j)) with(rd_row_address base stride (start+i)(col+j)) by(unfold rd_row_address;ring).
   apply HI;lia. }
 unfold rs_u16;apply unsigned_last_nbits_eq;cbn;lia.
Qed.
Print Assumptions b_tree16_scalar.
Print Assumptions b_column_eight.
Print Assumptions b_reg16_exact.
Lemma b_inner_lane : forall M base rows channels stride col start count j,
 (forall p,rd_present M p ->0<=rd_get M p<=255) ->
 rd_inputs M base rows channels stride ->
 0<=start ->0<=count ->start+count+8<=rows ->0<=col+j<channels ->
 let v:=fun k=>rd_get M(base+col+(start+count+k)*stride+j) in
 u16(rs_u16(rd_column M (base+start*stride) count stride (col+j))+
 u16(u16(u16(u8(v 0)+u8(v 1))+u16(u8(v 2)+u8(v 3)))+
     u16(u16(u8(v 4)+u8(v 5))+u16(u8(v 6)+u8(v 7)))))=
 rs_u16(rd_column M (base+start*stride)(count+8)stride(col+j)).
Proof.
 intros M base rows channels stride col start count j HR HI HS HC HE HJ v.
 assert(HB:forall k,0<=k<8 ->0<=v k<=255).
 { intros k HK;unfold v;apply HR.
   replace(base+col+(start+count+k)*stride+j) with(rd_row_address base stride (start+count+k)(col+j)) by(unfold rd_row_address;ring).
   apply HI;lia. }
 rewrite b_tree16_scalar by (apply HB;lia).
 rewrite b_column_eight by lia.
 unfold v;f_equal.
 repeat match goal with |- context [rd_get M (?p+(count+?k)*stride+(col+j))] =>
 replace (p+(count+k)*stride+(col+j)) with(base+col+(start+count+k)*stride+j) by ring end.
 ring.
Qed.
Ltac b_lane_normalize :=
 unfold rv_vadd_vv_u16_list,rv_vwaddu8_16_list,rv_vwaddu32_16_list,rv_vzext8_list,rv_vle_u8_list,vmap1,vmap2 in *;
 repeat first [
  rewrite app_Znth1 by (first [rewrite Zlength_vgen by lia|rewrite b_reg16_length by lia|rewrite b_reg32_length by lia];lia)
 |rewrite Znth_vgen by lia
 |rewrite b_reg16_nth by lia
 |rewrite b_reg32_nth by lia
 |rewrite Znth_sublist0 by lia
 |rewrite rd_read_nth by lia].
Print Assumptions b_inner_lane.
Lemma b_promote_vector : forall M base rows channels stride col done batch vl TA TB,
 (forall p,rd_present M p ->0<=rd_get M p<=255) ->
 rd_inputs M base rows channels stride ->0<=done ->0<=batch<=256 ->done+batch<=rows ->
 0<=col ->col+vl<=channels ->0<=vl ->
 rv_vwaddu32_16_list vl (b_reg32 M base stride col done vl++TA)
  (b_reg16 M base stride col done batch vl++TB)=
 b_reg32 M base stride col (done+batch) vl.
Proof.
 intros M base rows channels stride col done batch vl TA TB HR HI HD HB HE HC HCV HV.
 apply b_list_ext.
 - unfold rv_vwaddu32_16_list;rewrite Zlength_vmap2,b_reg32_length by lia;reflexivity.
 - intros j HJ;unfold rv_vwaddu32_16_list in *;rewrite Zlength_vmap2 in HJ by lia.
   rewrite b_vmap2_nth by lia.
   rewrite app_Znth1 by(rewrite b_reg32_length by lia;lia).
   rewrite app_Znth1 by(rewrite b_reg16_length by lia;lia).
   rewrite b_reg32_nth,b_reg16_nth,b_reg32_nth by lia.
   rewrite b_reg16_exact with(rows:=rows)(channels:=channels) by (try assumption;lia).
   assert(Hrange:0<=rd_column M (base+done*stride) batch stride (col+j)<=255*batch).
   { pose proof(rd_column_bound M (base+done*stride) stride (col+j) batch 0 255 ltac:(lia)) as HH.
     cbn in HH;apply HH;intros i Hi;apply HR.
     replace(rd_row_address (base+done*stride) stride i (col+j)) with(rd_row_address base stride (done+i)(col+j)) by(unfold rd_row_address;ring).
     apply HI;lia. }
   unfold u16;rewrite Z.mod_small by lia.
   change(rs_u32(rs_u32(rd_column M base done stride(col+j))+rd_column M(base+done*stride)batch stride(col+j))=rs_u32(rd_column M base (done+batch) stride(col+j))).
   rewrite rs_u32_add_l,rd_column_append by lia;reflexivity.
Qed.
Print Assumptions b_promote_vector.
