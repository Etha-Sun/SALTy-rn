From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From NeonLib Require Import NeonLib NeonLibFacts.
From ArgmaxPool Require Export NeonPrefix.
From ArgmaxPool Require Import VectorLanes ByteWindow.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Definition a_store_values V first count := N.ngen count(fun j=>N.of32(N.lane(first+j)V)).
Definition a_store_indices I first count := N.ngen count(fun j=>N.lane(first+j)I).
Lemma a_store_result_values : forall E pix base ch active V I first count,
 0<=first->0<=count->first+count<=active->a_regs E pix base ch 9 active V I ->
 a_store_values V first count=result_values E pix(a_rows E base)(ch+first)count.
Proof.
 intros E pix base ch active V I first count HF HC HB HR.
 apply list_eq_Znth with(d:=N.of32 0).
 - unfold a_store_values,N.ngen;rewrite Zlength_correct,length_map,length_zseq,result_values_length by lia;lia.
 - intros j Hj. unfold a_store_values,N.ngen in Hj. rewrite Zlength_correct,length_map,length_zseq in Hj.
   unfold a_store_values,N.ngen,result_values;rewrite !nth_zgen by lia.
   pose proof(f_equal fst(HR(first+j)ltac:(lia)))as H. cbn[fst]in H.
   change(N.of32(N.lane(first+(0+j))V)=N.of32(fst(pool_value E pix(ch+first+j)(a_rows E base)))).
   replace(ch+first+j)with(ch+(first+j))by lia. rewrite Z.add_0_l,H;reflexivity.
Qed.
Lemma a_store_result_indices : forall E pix base ch active V I first count,
 0<=first->0<=count->first+count<=active->a_regs E pix base ch 9 active V I ->
 a_store_indices I first count=result_indices E pix(a_rows E base)(ch+first)count.
Proof.
 intros E pix base ch active V I first count HF HC HB HR.
 apply list_eq_Znth with(d:=0).
 - unfold a_store_indices,N.ngen;rewrite Zlength_correct,length_map,length_zseq,result_indices_length by lia;lia.
 - intros j Hj. unfold a_store_indices,N.ngen in Hj. rewrite Zlength_correct,length_map,length_zseq in Hj.
   unfold a_store_indices,N.ngen,result_indices;rewrite !nth_zgen by lia.
   pose proof(f_equal snd(HR(first+j)ltac:(lia)))as H. cbn[snd]in H.
   replace(ch+first+j)with(ch+(first+j))by lia. rewrite Z.add_0_l;exact H.
Qed.
Lemma a_store_quad_float : forall V,N.n_vst1q_f32 V=a_store_values V 0 4.
Proof. intros;reflexivity. Qed.
Lemma a_store_quad_index : forall I,N.n_vst1q_u32 I=a_store_indices I 0 4.
Proof. intros;reflexivity. Qed.
Lemma a_store_low_float : forall V,N.n_vst1_f32(N.n_vget_low_f32 V)=a_store_values V 0 2.
Proof. intros;unfold N.n_vst1_f32,N.n_vget_low_f32,a_store_values;apply ngen_ext;intros j Hj. unfold N.lane;rewrite Znth_ngen by lia;reflexivity. Qed.
Lemma a_store_low_index : forall I,N.n_vst1_u32(N.n_vget_low_u32 I)=a_store_indices I 0 2.
Proof. intros;unfold N.n_vst1_u32,N.n_vget_low_u32,a_store_indices;apply ngen_ext;intros j Hj. unfold N.lane;rewrite Znth_ngen by lia;reflexivity. Qed.
Lemma a_half_lane : forall V c j,0<=j<2 ->N.lane j(a_half V c)=N.lane(a_tail2 c+j)V.
Proof.
 intros V c j HJ;unfold a_half,a_tail2.
 destruct(Z.land c 2 =? 0);unfold N.n_vget_low_f32,N.n_vget_high_f32,N.lane;rewrite Znth_ngen by lia;f_equal;lia.
Qed.
Lemma a_store_one_float : forall V c,N.n_vst1_lane_f32(a_half V c)0=a_store_values V(a_tail2 c)1.
Proof.
 intros V c;unfold N.n_vst1_lane_f32.
 rewrite a_half_lane by lia. unfold a_store_values,N.ngen. change(Z.to_nat 1)with 1%nat.
 cbn[Zseq map]. rewrite !Z.add_0_r;reflexivity.
Qed.
Lemma a_store_one_index : forall I first,a_store_indices I first 1=[N.lane first I].
Proof. intros;unfold a_store_indices,N.ngen;change(Z.to_nat 1)with 1%nat;cbn[Zseq map];rewrite Z.add_0_r;reflexivity. Qed.
Lemma a_store_one_bytes : forall I c,N.n_vst1_lane_u32(a_half I c)0=ByteWindow.word_bytes(N.lane(a_tail2 c)I).
Proof. intros;unfold N.n_vst1_lane_u32;rewrite a_half_lane by lia;rewrite Z.add_0_r;apply ByteWindow.neon_word_bytes. Qed.
