From Coq Require Import ZArith Lia List.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic.
From Qu8Rdsum Require Import IntegerFacts.
From NeonCore Require Import Model.
From NeonLib Require Import NeonLib NeonLibFacts.
From NeonReuse Require Import NeonVectorFacts NeonLaneStep NeonBatchFacts.
From BoptVCs Require Import BoptOutputFacts.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.

Lemma n_gen4 : forall (f:Z->Z),
 ngen 4 f=n_list4(f 0)(f 1)(f 2)(f 3).
Proof. intros;reflexivity. Qed.
Lemma n_gen8 : forall (f:Z->Z),
 ngen 8 f=n_list8(f 0)(f 1)(f 2)(f 3)(f 4)(f 5)(f 6)(f 7).
Proof. intros;reflexivity. Qed.

Lemma n_read8 : forall M p,
 (forall q,rd_present M q ->0<=rd_get M q<=255) ->rd_window M p 8 ->
 n_vld1_u8(sublist 0 8(rd_read M p 8))=
 ngen 8(fun i=>rd_read_lane M p i 8).
Proof.
 intros M p HM HW;change (ngen 8(fun j=>w8(Znth j(sublist 0 8(rd_read M p 8))0))=
  ngen 8(fun i=>rd_read_lane M p i 8)).
 apply n_read_bytes;try assumption;lia.
Qed.

Lemma n_low_read8 : forall M p,
 (forall q,rd_present M q ->0<=rd_get M q<=255) ->rd_window M p 16 ->
 n_vget_low_u8(n_vld1q_u8(sublist 0 16(rd_read M p 16)))=
 ngen 8(fun i=>rd_read_lane M p i 8).
Proof.
 intros M p HM HW;unfold n_vget_low_u8,n_vget_low_s8,n_vld1q_u8,n_vld1q_s8.
 apply n_ngen_ext;[lia|].
 intros j Hj;unfold NeonLib.NeonLib.lane;rewrite Znth_ngen by lia.
 rewrite Znth_sublist0 by lia;rewrite rd_read_nth by lia.
 unfold rd_read_lane;rewrite (proj2(Z.ltb_lt j 8)ltac:(lia)).
 unfold w8;apply Z.mod_small;pose proof(HM (p+j)(HW j ltac:(lia)));lia.
Qed.

Lemma n_partial_length : forall M base rows channels stride k Init,
 0<=k<=channels ->Zlength Init=channels ->
 Zlength(rd_partial M base rows channels stride k Init)=channels.
Proof. intros M base rows channels stride k Init Hk HL;change(Zlength(b_partial M base rows channels stride k Init)=channels);apply b_partial_length;assumption. Qed.

Lemma n_result_chunk4 : forall M base rows channels stride k Init,
 0<=k ->k+4<=channels ->
 ngen 4(fun j=>rd_result_lane M base rows stride(k+j)Init)=
 sublist k(k+4)(rd_results M base rows channels stride Init).
Proof.
 intros M base rows channels stride k Init Hk Hspan.
 pose proof(rd_results_length M base rows channels stride Init ltac:(lia))as HR.
 apply n_list_ext.
 - rewrite Zlength_ngen by lia;rewrite Zlength_sublist by lia;lia.
 - intros j Hj;rewrite Zlength_ngen in Hj by lia.
   rewrite Znth_ngen by lia;rewrite Znth_sublist by lia.
   rewrite b_results_nth by lia;unfold rd_result_lane.
   replace (j+k) with (k+j) by lia;reflexivity.
Qed.

Print Assumptions n_gen4.
Print Assumptions n_gen8.
Print Assumptions n_read8.
Print Assumptions n_low_read8.
Print Assumptions n_partial_length.
Print Assumptions n_result_chunk4.

Definition n_a16 M base stride col start count :=
 ngen 8(fun i=>rd_acc16 M base stride col start count i 8).
Definition n_r8 M p := ngen 8(fun i=>rd_read_lane M p i 8).
Definition n_a32 M base stride col count :=
 ngen 4(fun i=>rd_acc32 M base stride col count i 4).

Lemma n_list_a16 : forall M base stride col start count,
 n_list8(rd_acc16 M base stride col start count 0 8)
 (rd_acc16 M base stride col start count 1 8)
 (rd_acc16 M base stride col start count 2 8)
 (rd_acc16 M base stride col start count 3 8)
 (rd_acc16 M base stride col start count 4 8)
 (rd_acc16 M base stride col start count 5 8)
 (rd_acc16 M base stride col start count 6 8)
 (rd_acc16 M base stride col start count 7 8)=n_a16 M base stride col start count.
Proof. intros;reflexivity. Qed.
Lemma n_list_a32 : forall M base stride col count,
 n_list4(rd_acc32 M base stride col count 0 4)
 (rd_acc32 M base stride col count 1 4)
 (rd_acc32 M base stride col count 2 4)
 (rd_acc32 M base stride col count 3 4)=n_a32 M base stride col count.
Proof. intros;reflexivity. Qed.

Lemma n_chain_selected8 : forall M base rows channels stride col r cb zero off,
 (forall q,rd_present M q ->0<=q<=18446744073709551615) ->
 rd_inputs M base rows channels stride ->rd_zero_condition M zero rows channels ->
 0<=col ->0<r ->r<=rows ->0<cb<=rd_min252 r ->
 Z.rem(rd_min252 r-cb)7=0 ->rd_mod252(rows-r)=0 ->
 0<=off ->col+off+8<=channels+8 ->off+8<=rd_zero_size channels ->
 n_vaddw_u8(n_vaddw_u8(n_vaddw_u8(n_vaddw_u8(n_vaddw_u8(n_vaddw_u8(n_vaddw_u8
 (n_a16 M base stride(col+off)(rows-r)(rd_done r cb))
 (n_r8 M(rd_u64(base+col+(rows-r+(rd_min252 r-cb))*stride)+off)))
 (n_r8 M(rd_select_ptr cb 1(rd_u64(base+col+(rows-r+(rd_min252 r-cb)+1)*stride))zero+off)))
 (n_r8 M(rd_select_ptr cb 2(rd_u64(base+col+(rows-r+(rd_min252 r-cb)+2)*stride))zero+off)))
 (n_r8 M(rd_select_ptr cb 3(rd_u64(base+col+(rows-r+(rd_min252 r-cb)+3)*stride))zero+off)))
 (n_r8 M(rd_select_ptr cb 4(rd_u64(base+col+(rows-r+(rd_min252 r-cb)+4)*stride))zero+off)))
 (n_r8 M(rd_select_ptr cb 5(rd_u64(base+col+(rows-r+(rd_min252 r-cb)+5)*stride))zero+off)))
 (n_r8 M(rd_select_ptr cb 6(rd_u64(base+col+(rows-r+(rd_min252 r-cb)+6)*stride))zero+off))=
 n_a16 M base stride(col+off)(rows-r)(rd_done r(cb-7)).
Proof.
 intros M base rows channels stride col r cb zero off HA Hin Hz Hcol Hr Hrows Hcb Hstep Hprogress Hoff Hspan Hzero.
 unfold n_a16,n_r8;apply n_chain8.
 intros i Hi;unfold NeonLib.NeonLib.lane;rewrite !Znth_ngen by lia.
 apply (rd_selected_plain16_step M base rows channels stride col r cb zero off i);
 try assumption;lia.
Qed.

Lemma n_store4 : forall a b c d,
 n_vst1q_u32(n_list4 a b c d)=n_list4 a b c d.
Proof. intros;reflexivity. Qed.
Lemma n_rotate2 : forall a b c d,
 n_vextq_u32(n_list4 a b c d)(n_list4 a b c d)2=n_list4 c d a b.
Proof. intros;reflexivity. Qed.

Lemma n_store_progress4 : forall M base rows channels stride k Init p,
 0<=k ->k+4<=channels ->Zlength Init=channels ->
 UIntArray.full p k(sublist 0 k(rd_partial M base rows channels stride k Init)) **
 UIntArray.full(p+k*sizeof(UINT))4(sublist k(k+4)(rd_results M base rows channels stride Init)) **
 UIntArray.full(p+(k+4)*sizeof(UINT))(channels-k-4)
  (sublist(k+4)channels(rd_partial M base rows channels stride k Init)) |--
 UIntArray.full p channels(rd_partial M base rows channels stride(k+4)Init).
Proof.
 intros M base rows channels stride k Init p Hk Hspan HL.
 pose proof(b_partial_splice M base rows channels stride k 4 Init Hk ltac:(lia) Hspan HL)as E.
 change(sublist 0 k(rd_partial M base rows channels stride k Init) ++
 sublist k(k+4)(rd_results M base rows channels stride Init) ++
 sublist(k+4)channels(rd_partial M base rows channels stride k Init)=
 rd_partial M base rows channels stride(k+4)Init)in E.
 sep_apply(b_uint_join3 p k 4 channels
 (sublist 0 k(rd_partial M base rows channels stride k Init))
 (sublist k(k+4)(rd_results M base rows channels stride Init))
 (sublist(k+4)channels(rd_partial M base rows channels stride k Init)) Hk ltac:(lia) Hspan).
 rewrite E;apply derivable1_refl.
Qed.

Print Assumptions n_chain_selected8.
Print Assumptions n_store4.
Print Assumptions n_rotate2.
Print Assumptions n_store_progress4.

Lemma n_mix_read4 : forall M base rows channels stride done k Init R,
 0<=done<=k ->0<=k ->k+4<=channels ->Zlength Init=channels ->
 n_vld1q_u32_mix_rel k(n_some(rd_partial M base rows channels stride done Init))R ->
 R=n_vld1q_u32(NeonLib.NeonLib.win_get k 4(rd_partial M base rows channels stride done Init)).
Proof.
 intros M base rows channels stride done k Init R HD Hk Hspan HL HR.
 apply ld1q_u32_mix_implies_old;try assumption;try lia.
 rewrite n_partial_length by lia;lia.
Qed.

Lemma n_output4 : forall M base rows channels stride done k Init,
 0<=done<=k ->0<=k ->k+4<=channels ->Zlength Init=channels ->
 n_vaddq_u32
 (n_vld1q_u32(NeonLib.NeonLib.win_get k 4(rd_partial M base rows channels stride done Init)))
 (n_a32 M base stride k rows)=
 ngen 4(fun j=>rd_result_lane M base rows stride(k+j)Init).
Proof.
 intros M base rows channels stride done k Init HD Hk Hspan HL.
 pose proof(n_partial_length M base rows channels stride done Init ltac:(lia) HL)as Hlen.
 unfold n_vaddq_u32,map2,n_vld1q_u32,n_vld1q_s32,n_a32,NeonLib.NeonLib.win_get.
 apply n_ngen_ext;[lia|].
 intros j Hj;unfold NeonLib.NeonLib.lane;rewrite !Znth_ngen by lia.
 rewrite Znth_sublist by lia.
 change(rs_u32(rs_u32(Znth(j+k)(b_partial M base rows channels stride done Init)0)+
   rd_acc32 M base stride k rows j 4)=rd_result_lane M base rows stride(k+j)Init).
 rewrite rs_u32_add_l;rewrite b_partial_after by lia.
 unfold rd_acc32;rewrite (proj2(Z.ltb_lt j 4)ltac:(lia)).
 rewrite rs_u32_add_r;unfold rd_result_lane.
 replace(j+k)with(k+j)by lia;reflexivity.
Qed.

Print Assumptions n_mix_read4.
Print Assumptions n_output4.

Lemma n_result_list4 : forall M base rows channels stride k Init,
 0<=k ->k+4<=channels ->
 n_list4(rd_result_lane M base rows stride k Init)
 (rd_result_lane M base rows stride(k+1)Init)
 (rd_result_lane M base rows stride(k+2)Init)
 (rd_result_lane M base rows stride(k+3)Init)=
 sublist k(k+4)(rd_results M base rows channels stride Init).
Proof.
 intros M base rows channels stride k Init Hk Hspan.
 pose proof(n_result_chunk4 M base rows channels stride k Init Hk Hspan)as H.
 rewrite n_gen4 in H;rewrite Z.add_0_r in H;exact H.
Qed.
Print Assumptions n_result_list4.

Lemma n_initial4 : forall M base rows channels stride done k Init,
 0<=done<=k ->0<=k ->k+4<=channels ->Zlength Init=channels ->rd_init_range Init ->
 n_vld1q_u32(NeonLib.NeonLib.win_get k 4(rd_partial M base rows channels stride done Init))=
 n_list4(Znth k Init 0)(Znth(k+1)Init 0)(Znth(k+2)Init 0)(Znth(k+3)Init 0).
Proof.
 intros M base rows channels stride done k Init HD Hk Hspan HL HI.
 pose proof(n_partial_length M base rows channels stride done Init ltac:(lia) HL)as Hlen.
 replace (n_list4(Znth k Init 0)(Znth(k+1)Init 0)(Znth(k+2)Init 0)(Znth(k+3)Init 0))
  with (ngen 4(fun j=>Znth(k+j)Init 0)) by (rewrite n_gen4,Z.add_0_r;reflexivity).
 unfold n_vld1q_u32,NeonLib.NeonLib.win_get.
 apply n_ngen_ext;[lia|].
 intros j Hj;rewrite Znth_sublist by lia.
 change(rs_u32(Znth(j+k)(b_partial M base rows channels stride done Init)0)=Znth(k+j)Init 0).
 rewrite b_partial_after by lia;replace(j+k)with(k+j)by lia.
 apply rs_u32_in_range;apply HI;lia.
Qed.
Print Assumptions n_initial4.

Lemma n_batch_low4 : forall M base rows channels stride col r cb,
 (forall q,rd_present M q ->0<=rd_get M q<=255) ->
 rd_inputs M base rows channels stride ->0<r<=rows ->cb<=0 ->
 0<=col ->col+8<=channels+8 ->
 n_vaddw_u16 (n_a32 M base stride col (rows-r))
  (n_vget_low_u16(n_a16 M base stride col (rows-r)(rd_done r cb))) =
 n_a32 M base stride col (rows-Z.max 0(r-252)).
Proof.
 intros M base rows channels stride col r cb HM HI Hr Hcb Hcol Hspan.
 unfold n_a32,n_a16;apply n_promote_low4;intros i Hi.
 rewrite <-rs_add_u32_wrap by (pose proof(rd_acc32_range M base stride col (rows-r) i 4);pose proof(rd_acc16_range M base stride col (rows-r)(rd_done r cb)i 8);lia).
 eapply rd_neon_acc32_batch_step;eauto;lia.
Qed.
Lemma n_batch_high4 : forall M base rows channels stride col r cb,
 (forall q,rd_present M q ->0<=rd_get M q<=255) ->
 rd_inputs M base rows channels stride ->0<r<=rows ->cb<=0 ->
 0<=col ->col+8<=channels+8 ->
 n_vaddw_u16 (n_a32 M base stride (col+4) (rows-r))
  (n_vget_high_u16(n_a16 M base stride col (rows-r)(rd_done r cb))) =
 n_a32 M base stride (col+4) (rows-Z.max 0(r-252)).
Proof.
 intros M base rows channels stride col r cb HM HI Hr Hcb Hcol Hspan.
 unfold n_a32,n_a16;apply n_promote_high4;intros i Hi.
 rewrite <-rs_add_u32_wrap by (pose proof(rd_acc32_range M base stride (col+4) (rows-r) i 4);pose proof(rd_acc16_range M base stride col (rows-r)(rd_done r cb)(i+4) 8);lia).
 eapply rd_neon_acc32_batch_step;eauto;lia.
Qed.
Print Assumptions n_batch_low4.
Print Assumptions n_batch_high4.

Lemma n_high_read8 : forall M p,
 (forall q,rd_present M q ->0<=rd_get M q<=255) ->rd_window M p 16 ->
 n_vget_high_u8(n_vld1q_u8(sublist 0 16(rd_read M p 16)))=
 ngen 8(fun i=>rd_read_lane M (p+8) i 8).
Proof.
 intros M p HM HW;unfold n_vget_high_u8,n_vget_high_s8,n_vld1q_u8,n_vld1q_s8.
 apply n_ngen_ext;[lia|].
 intros j Hj;unfold NeonLib.NeonLib.lane;rewrite Znth_ngen by lia.
 rewrite Znth_sublist0 by lia;rewrite rd_read_nth by lia.
 unfold rd_read_lane;rewrite (proj2(Z.ltb_lt j 8)ltac:(lia)).
 replace (p+8+j) with (p+(j+8)) by ring.
 unfold w8;apply Z.mod_small;pose proof(HM (p+(j+8))(HW (j+8) ltac:(lia)));lia.
Qed.
Print Assumptions n_high_read8.

Lemma n_store_progress2 : forall M base rows channels stride k Init p,
 0<=k ->k+2<=channels ->Zlength Init=channels ->
 UIntArray.full p k(sublist 0 k(rd_partial M base rows channels stride k Init)) **
 UIntArray.full(p+k*sizeof(UINT))2(sublist k(k+2)(rd_results M base rows channels stride Init)) **
 UIntArray.full(p+(k+2)*sizeof(UINT))(channels-k-2)
  (sublist(k+2)channels(rd_partial M base rows channels stride k Init)) |--
 UIntArray.full p channels(rd_partial M base rows channels stride(k+2)Init).
Proof.
 intros M base rows channels stride k Init p Hk Hspan HL.
 pose proof(b_partial_splice M base rows channels stride k 2 Init Hk ltac:(lia) Hspan HL)as E.
 change(sublist 0 k(rd_partial M base rows channels stride k Init) ++
 sublist k(k+2)(rd_results M base rows channels stride Init) ++
 sublist(k+2)channels(rd_partial M base rows channels stride k Init)=
 rd_partial M base rows channels stride(k+2)Init)in E.
 sep_apply(b_uint_join3 p k 2 channels
 (sublist 0 k(rd_partial M base rows channels stride k Init))
 (sublist k(k+2)(rd_results M base rows channels stride Init))
 (sublist(k+2)channels(rd_partial M base rows channels stride k Init)) Hk ltac:(lia) Hspan).
 rewrite E;apply derivable1_refl.
Qed.
Lemma n_result_chunk2 : forall M base rows channels stride k Init,
 0<=k ->k+2<=channels ->
 ngen 2(fun j=>rd_result_lane M base rows stride(k+j)Init)=
 sublist k(k+2)(rd_results M base rows channels stride Init).
Proof.
 intros M base rows channels stride k Init Hk Hspan.
 pose proof(rd_results_length M base rows channels stride Init ltac:(lia))as HR.
 apply n_list_ext.
 - rewrite Zlength_ngen by lia;rewrite Zlength_sublist by lia;lia.
 - intros j Hj;rewrite Zlength_ngen in Hj by lia.
   rewrite Znth_ngen by lia;rewrite Znth_sublist by lia.
   rewrite b_results_nth by lia;unfold rd_result_lane.
   replace (j+k) with (k+j) by lia;reflexivity.
Qed.
Lemma n_output2 : forall M base rows channels stride k Init,
 0<=k ->k+2<=channels ->Zlength Init=channels ->
 n_vst1_u32(n_vadd_u32
 (n_vld1_u32(NeonLib.NeonLib.win_get k 2(rd_partial M base rows channels stride k Init)))
 (n_vget_low_u32(n_a32 M base stride k rows)))=
 ngen 2(fun j=>rd_result_lane M base rows stride(k+j)Init).
Proof.
 intros M base rows channels stride k Init Hk Hspan HL.
 pose proof(n_partial_length M base rows channels stride k Init ltac:(lia) HL)as Hlen.
 unfold n_vst1_u32,n_vadd_u32,map2,n_vld1_u32,n_vget_low_u32,n_a32,NeonLib.NeonLib.win_get.
 apply n_ngen_ext;[lia|].
 intros j Hj;unfold NeonLib.NeonLib.lane;rewrite !Znth_ngen by lia.
 rewrite Znth_sublist by lia.
 change(rs_u32(rs_u32(Znth(j+k)(b_partial M base rows channels stride k Init)0)+
   rd_acc32 M base stride k rows j 4)=rd_result_lane M base rows stride(k+j)Init).
 rewrite rs_u32_add_l;rewrite b_partial_after by lia.
 unfold rd_acc32;rewrite (proj2(Z.ltb_lt j 4)ltac:(lia)).
 rewrite rs_u32_add_r;unfold rd_result_lane.
 replace(j+k)with(k+j)by lia;reflexivity.
Qed.
Print Assumptions n_store_progress2.
Print Assumptions n_result_chunk2.
Print Assumptions n_output2.

Lemma n_last_replace : forall M base rows channels stride k Init,
 0<=k -> k+1=channels -> Zlength Init=channels ->
 replace_Znth k (rd_result_lane M base rows stride k Init)
 (rd_partial M base rows channels stride k Init)=
 rd_results M base rows channels stride Init.
Proof.
 intros M base rows channels stride k Init Hk Hlast HL.
 pose proof(n_partial_length M base rows channels stride k Init ltac:(lia) HL)as HP.
 pose proof(rd_results_length M base rows channels stride Init ltac:(lia))as HR.
 apply n_list_ext.
 - rewrite Zlength_replace_Znth;lia.
 - intros j Hj;rewrite Zlength_replace_Znth,HP in Hj.
   destruct(Z.eq_dec k j)as[Heq|Hne].
   + subst j;rewrite Znth_replace_Znth_Same by lia.
     rewrite b_results_nth by lia;reflexivity.
   + rewrite Znth_replace_Znth_Diff by lia.
     change(Znth j(b_partial M base rows channels stride k Init)0=Znth j(rd_results M base rows channels stride Init)0).
     apply b_partial_before;lia.
Qed.
Lemma n_last_store : forall M base rows channels stride k Init p,
 0<=k -> k+1=channels -> Zlength Init=channels ->
 UIntArray.missing_i p k 0 channels(rd_partial M base rows channels stride k Init) **
 (p+k*sizeof(UINT)) # UInt |-> rd_result_lane M base rows stride k Init |--
 UIntArray.full p channels(rd_results M base rows channels stride Init).
Proof.
 intros M base rows channels stride k Init p Hk Hlast HL.
 sep_apply(UIntArray.missing_i_merge_to_full p k channels
 (rd_result_lane M base rows stride k Init)
 (rd_partial M base rows channels stride k Init) ltac:(lia)).
 rewrite n_last_replace by assumption;entailer!.
Qed.
Print Assumptions n_last_replace.
Print Assumptions n_last_store.
Lemma n_last_value : forall M base rows channels stride k Init,
 0<=k<channels -> Zlength Init=channels ->
 unsigned_last_nbits
 (Znth k(rd_partial M base rows channels stride k Init)0+
 rs_u32(rd_column M base rows stride k))32=
 rd_result_lane M base rows stride k Init.
Proof.
 intros M base rows channels stride k Init Hk HL.
 change(rs_u32(Znth k(b_partial M base rows channels stride k Init)0+
 rs_u32(rd_column M base rows stride k))=rd_result_lane M base rows stride k Init).
 rewrite b_partial_after by lia;rewrite rs_u32_add_r;reflexivity.
Qed.
Print Assumptions n_last_value.
Lemma n_last_lane_value : forall M base rows channels stride col Init c,
 0<=col -> col+rd_bit2 c<channels -> Zlength Init=channels ->
 0<=rd_bit2 c<4 ->
 unsigned_last_nbits
 (Znth(col+rd_bit2 c)(rd_partial M base rows channels stride(col+rd_bit2 c)Init)0+
 n_vgetq_lane_u32(n_list4
 (rd_acc32 M base stride col rows(rd_tail_lane 0 c)4)
 (rd_acc32 M base stride col rows(rd_tail_lane 1 c)4)
 (rd_acc32 M base stride col rows(rd_tail_lane 2 c)4)
 (rd_acc32 M base stride col rows(rd_tail_lane 3 c)4))0)32=
 rd_result_lane M base rows stride(col+rd_bit2 c)Init.
Proof.
 intros M base rows channels stride col Init c Hcol Hspan HL Hbit.
 unfold n_vgetq_lane_u32,NeonLib.NeonLib.lane,n_list4.
 cbn [Znth nth Z.to_nat].
 unfold rd_tail_lane;rewrite Z.add_0_l,Z.mod_small by lia.
 unfold rd_acc32;rewrite (proj2(Z.ltb_lt(rd_bit2 c)4)ltac:(lia)).
 apply n_last_value;lia.
Qed.
Print Assumptions n_last_lane_value.
