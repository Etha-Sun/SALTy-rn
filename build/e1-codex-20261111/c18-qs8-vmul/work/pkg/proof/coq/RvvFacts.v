From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From VektoRvv Require Import RvvModel.
From AUXLib Require Import ListLib.
From Qs8Model Require Import KernelModel FpCompute.
Import ListNotations.
Local Open Scope Z_scope.
Lemma qs8_signed_mod : forall z m h,
 0 < h -> m=2*h -> -h <= z < h ->
 (if z mod m <? h then z mod m else z mod m-m)=z.
Proof.
 intros z m h Hh Hm Hz. destruct (Z_lt_dec z 0).
 - assert (E:z mod m=z+m).
   { symmetry. apply Z.mod_unique with (q:= -1); lia. }
   rewrite E. destruct (z+m <? h) eqn:C; [apply Z.ltb_lt in C|apply Z.ltb_ge in C];lia.
 - rewrite Z.mod_small by lia. destruct (z <? h) eqn:C; [reflexivity|apply Z.ltb_ge in C;lia].
Qed.
Lemma qs8_s8_id : forall z, -128 <= z <= 127 -> RvvModel.s8 z=z.
Proof. intros. unfold RvvModel.s8. apply (qs8_signed_mod z 256 128);lia. Qed.
Lemma qs8_s8_u8 : forall z, RvvModel.s8 (u8 z)=RvvModel.s8 z.
Proof. intro z. unfold RvvModel.s8,u8. now rewrite Z.mod_mod by lia. Qed.
Lemma qs8_s32_u32 : forall z, -2147483648 <= z <= 2147483647 -> s32(u32 z)=z.
Proof. intros. unfold RvvModel.s32,u32. rewrite Z.mod_mod by lia. apply (qs8_signed_mod z 4294967296 2147483648);lia. Qed.
Lemma qs8_fcvt_z : forall z, -2147483648 <= z <= 2147483647 -> rv_fcvt_f_x(u32 z)=RvvModel.bits32(Z_to_fp32 z).
Proof. intros. unfold rv_fcvt_f_x. rewrite qs8_s32_u32 by assumption. unfold Z_to_fp32. rewrite fp32_of_Z_normalize by assumption. reflexivity. Qed.
Lemma qs8_vgen_ext : forall n (f g:Z->Z),
 (forall j,0<=j<n -> f j=g j) -> vgen n f=vgen n g.
Proof.
 intros n f g H. unfold vgen. apply map_ext_in. intros j Hj.
 apply In_nth with (d:=0) in Hj. destruct Hj as [k [Hk E]].
 rewrite Zseq_length in Hk. rewrite Zseq_nth in E by lia. subst j. apply H. lia.
Qed.
Lemma qs8_vgen_eq : forall n (f:Z->Z) L,
 0<=n -> Zlength L=n ->
 (forall j,0<=j<n -> f j=Znth j L 0) -> vgen n f=L.
Proof.
 intros n f L Hn HL H. apply (list_eq_nth Z _ _ 0).
 - apply Nat2Z.inj. rewrite <- !Zlength_correct. rewrite Zlength_vgen by lia. exact (eq_sym HL).
 - intros k Hk. assert (Hj:0<=Z.of_nat k<n).
   { pose proof (Zlength_vgen n f Hn) as HV. rewrite Zlength_correct in HV. lia. }
   pose proof (H (Z.of_nat k) Hj) as E.
   rewrite <- (Znth_vgen n f (Z.of_nat k) 0 Hj) in E.
   unfold Znth in E. rewrite !Nat2Z.id in E. exact E.
Qed.
Print Assumptions qs8_fcvt_z.
Print Assumptions qs8_vgen_eq.
Lemma qs8_lane_pipeline : forall a b az bz sc oz lo hi,
 -128<=a<=127 -> -128<=b<=127 -> -128<=az<=127 -> -128<=bz<=127 ->
 -32768<=oz<=32767 -> -128<=lo<=127 -> -128<=hi<=127 ->
 let pa := u16 (RvvModel.s8(u8 a)-RvvModel.s8 az) in
 let pb := u16 (RvvModel.s8(u8 b)-RvvModel.s8 bz) in
 let prod := u32 (s16 pa * s16 pb) in
 let q := rv_fcvt_x_f16 (rv_ffma (rv_fcvt_f_x prod) (RvvModel.bits32 sc) (RvvModel.bits32 (Z_to_fp32 oz))) in
 RvvModel.s8 (u8 (Z.min (RvvModel.s8 (u8 (Z.max (RvvModel.s8 (rv_clip16_8 q 0 2)) (RvvModel.s8 lo)))) (RvvModel.s8 hi))) =
 rvv_byte a b az bz sc oz lo hi.
Proof.
 intros a b az bz sc oz lo hi Ha Hb Haz Hbz Hoz Hlo Hhi. cbv zeta.
 rewrite !qs8_s8_u8, (qs8_s8_id a Ha), (qs8_s8_id b Hb),
   (qs8_s8_id az Haz), (qs8_s8_id bz Hbz), (qs8_s8_id lo Hlo), (qs8_s8_id hi Hhi).
 rewrite !s16_u16_small by lia.
 match goal with |- context [rv_clip16_8 ?q 0 2] =>
   pose proof (RvvModel.s8_range (rv_clip16_8 q 0 2)) as Hq
 end.
 match goal with |- context [RvvModel.s8 (Z.max ?x ?y)] =>
   rewrite (qs8_s8_id (Z.max x y) ltac:(lia))
 end.
 rewrite qs8_s8_id by lia.
 unfold rvv_byte. rewrite (qs8_fcvt_z oz ltac:(lia)). reflexivity.
Qed.
Print Assumptions qs8_lane_pipeline.
Definition qs8_pipeline n N A B az bz sc oz lo hi :=
 rv_vse_s8_list n
 (rv_vmin_s8_list n (rv_vmax_s8_list n
 (rv_vnclip_16_8_general_list n
 (rv_vfncvt_x_f_16_list n
 (rv_vfmadd_vf_list n
 (rv_vfcvt_f_x_list n
 (rv_vwmul16_32_list n
 (rv_vwsub8_16_list n (rv_vle_s8_list n A) az)
 (rv_vwsub8_16_list n (rv_vle_s8_list n B) bz)))
 (rv_vfmv_v_f_list N (RvvModel.bits32 (Z_to_fp32 oz))) (RvvModel.bits32 sc))) 0 2) lo) hi).
Lemma qs8_pipeline_lanes : forall n N A B az bz sc oz lo hi,
 0<=n<=N ->
 (forall j,0<=j<n -> -128<=Znth j A 0<=127) ->
 (forall j,0<=j<n -> -128<=Znth j B 0<=127) ->
 -128<=az<=127 -> -128<=bz<=127 -> -32768<=oz<=32767 -> -128<=lo<=127 -> -128<=hi<=127 ->
 qs8_pipeline n N A B az bz sc oz lo hi =
 vgen n (fun j=>rvv_byte (Znth j A 0) (Znth j B 0) az bz sc oz lo hi).
Proof.
 intros n N A B az bz sc oz lo hi Hn HA HB Haz Hbz Hoz Hlo Hhi.
 unfold qs8_pipeline,rv_vse_s8_list,rv_vmin_s8_list,rv_vmax_s8_list,
 rv_vnclip_16_8_general_list,rv_vfncvt_x_f_16_list,rv_vfmadd_vf_list,
 rv_vfcvt_f_x_list,rv_vwmul16_32_list,rv_vwsub8_16_list,rv_vle_s8_list,
 rv_vfmv_v_f_list,vmap1,vmap2.
 apply qs8_vgen_ext. intros j Hj. repeat rewrite Znth_vgen by lia.
 apply qs8_lane_pipeline;auto.
Qed.
Print Assumptions qs8_pipeline_lanes.
