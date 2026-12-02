From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import FloatLib Mem SeparationLogic.
Import ListNotations.
Require Export KernelNeonFloat.
Require Import VektoRvv.RvvModel VektoRvv.RvvNan NeonLib.NeonLib NeonLib.NeonLibFacts
 PipelineBridge ClampBridge Observation ObservationFacts KernelNeonInteger KernelMemory.
Local Open Scope Z_scope.
Lemma neon_min_range : forall a b,0<=a<4294967296 ->0<=b<4294967296 ->0<=nl_fmin a b<4294967296.
Proof. intros;exact(proj2(minmax_range a b H H0)). Qed.
Lemma neon_max_range : forall a b,0<=a<4294967296 ->0<=b<4294967296 ->0<=nl_fmax a b<4294967296.
Proof. intros;exact(proj1(minmax_range a b H H0)). Qed.
Lemma neon_vector_pipeline_range : forall ACC inv Sc Bi lo hi RM RF j,
 n_vmulq_f32_rel (n_vcvtq_f32_s32(n_vshrq_n_s32 ACC 4)) (n_vdupq_n_f32 inv) RM ->
 n_vfmaq_f32_rel (n_vld1q_f32 Bi) RM (n_vld1q_f32 Sc) RF ->
 0<=j<4 ->0<=lane j ACC<4294967296 ->
 0<=lane j (n_vminq_f32 (n_vmaxq_f32 RF (n_vdupq_n_f32 lo)) (n_vdupq_n_f32 hi))<4294967296.
Proof.

 intros ACC inv Sc Bi lo hi RM RF j HM HF Hj HA.
 apply n_vmulq_f32_rel_iff in HM.
 apply n_vfmaq_f32_rel_iff in HF;destruct HF as [HL HF];specialize(HF j Hj).
 destruct HM as [HM|HM];subst RM;
 unfold n_vminq_f32,n_vmaxq_f32,n_vdupq_n_f32,n_vmulq_f32,
 n_vcvtq_f32_s32,n_vshrq_n_s32,n_vld1q_f32,map1,map2,rep,lane in HF |- *;
 repeat rewrite Znth_ngen in HF |- * by lia;
 destruct HF as [HF|HF];rewrite HF;repeat rewrite Znth_ngen by lia.
 all: repeat first[apply neon_min_range|apply neon_max_range|apply neon_fma_range|apply neon_mul_range|apply NeonLib.NeonLib.bits32_range|unfold nl_scvtf;apply NeonLib.NeonLib.bits32_range].
Qed.
Lemma lane_related_observed : forall a b,0<=a ->0<=b ->lane_related a b ->
 fp_observed (VektoRvv.RvvModel.of32 a) (VektoRvv.RvvModel.of32 b).
Proof.
 intros a b Ha Hb [H|[H1 H2]];[left;exact H|right;split;apply isnan32_is_nan;assumption].
Qed.
Lemma Forall2_ngen4 : forall (X Y:Z->fp32),
 (forall j,0<=j<4 ->fp_observed (X j) (Y j)) ->
 Forall2 fp_observed (ngen 4 X) (vgen 4 Y).
Proof. intros X Y H;change (Forall2 fp_observed [X 0;X 1;X 2;X 3] [Y 0;Y 1;Y 2;Y 3]);repeat (constructor;[apply H;lia|]);constructor. Qed.
Print Assumptions neon_vector_pipeline_range.
Print Assumptions lane_related_observed.
Print Assumptions Forall2_ngen4.

Lemma neon_stored_group_related : forall K p zp A inv lo hi group RM RF,
 0<=group ->
 n_vmulq_f32_rel (n_vcvtq_f32_s32(n_vshrq_n_s32 (neon_acc_group (rounded_depth K) group p zp A) 4)) (n_vdupq_n_f32 inv) RM ->
 n_vfmaq_f32_rel (n_vld1q_f32(win_get (4*group) 4 (biases p))) RM (n_vld1q_f32(win_get (4*group) 4 (scales p))) RF ->
 Forall2 fp_observed
 (n_vst1q_f32(n_vminq_f32(n_vmaxq_f32 RF (n_vdupq_n_f32 lo)) (n_vdupq_n_f32 hi)))
 (vgen 4 (fun j=>lane_value K p zp (4*group+j) A inv lo hi)).
Proof.
 intros K p zp A inv lo hi group RM RF Hg HM HF.
 unfold n_vst1q_f32;apply Forall2_ngen4;intros j Hj.
 assert(HACC:lane j(neon_acc_group (rounded_depth K) group p zp A)=acc_prefix (rounded_depth K) p zp (4*group+j) A).
 { unfold lane,neon_acc_group;rewrite Znth_vgen by lia;reflexivity. }
 assert(HA:0<=lane j(neon_acc_group (rounded_depth K) group p zp A)<4294967296).
 { rewrite HACC;apply acc_prefix_range. }
 pose proof(neon_vector_pipeline (neon_acc_group (rounded_depth K) group p zp A) inv (win_get (4*group) 4 (scales p)) (win_get (4*group) 4 (biases p)) lo hi RM RF j HM HF Hj HA) as HR.
 pose proof(neon_vector_pipeline_range (neon_acc_group (rounded_depth K) group p zp A) inv (win_get (4*group) 4 (scales p)) (win_get (4*group) 4 (biases p)) lo hi RM RF j HM HF Hj HA) as HB.
 rewrite <-(of32_bits32(lane_value K p zp (4*group+j) A inv lo hi)).
 apply lane_related_observed.
 - exact(proj1 HB).
 - change(0<=VektoRvv.RvvModel.bits32(lane_value K p zp (4*group+j) A inv lo hi));exact(proj1(VektoRvv.RvvModel.bits32_range _)).
 - change(lane_related (lane j(n_vminq_f32(n_vmaxq_f32 RF(n_vdupq_n_f32 lo))(n_vdupq_n_f32 hi))) (VektoRvv.RvvModel.bits32(lane_value K p zp (4*group+j) A inv lo hi))).
 rewrite lane_value_bits.
 rewrite HACC in HR.
 unfold win_get in HR;repeat rewrite Znth_sublist in HR by lia.
 replace (j+4*group) with (4*group+j) in HR by ring.
 exact HR.
Qed.
Print Assumptions neon_stored_group_related.

Import Snaive_C_Rules64.
Local Open Scope sac.
Lemma close_observed_reference_window : forall cb N stride t width K zp A Ps inv lo hi O Old V,
 0<N ->tile_width_ok N t width ->
 0<=t*(stride/4) ->t*(stride/4)+width<=output_extent N stride ->
 output_related Old (written_prefix t N stride (reference_values K N zp A Ps inv lo hi) O) ->
 Forall2 fp_observed V (sublist (16*t) (16*t+width) (reference_values K N zp A Ps inv lo hi)) ->
 output_frame cb (output_extent N stride) (t*(stride/4)) width Old **
 FloatArray.full (cb+4*(t*(stride/4))) width V |--
 output_ref cb (output_extent N stride) (written_prefix (t+1) N stride (reference_values K N zp A Ps inv lo hi) O).
Proof.
 intros cb N stride t width K zp A Ps inv lo hi O Old V HN [Ht HE] Ho Hb HR HV.
 assert(Hremain:0<=N-16*t).
 { unfold panel_count in Ht;pose proof(Z.div_mod (N+15) 16 ltac:(lia));pose proof(Z.mod_pos_bound (N+15) 16 ltac:(lia));nia. }
 assert(Hw:0<=width) by(subst width;apply Z.min_glb;lia).
 sep_apply(close_output_window cb (output_extent N stride) (t*(stride/4)) width Old V);try lia.
 unfold output_ref;Exists(overlay (output_extent N stride) (t*(stride/4)) width Old V).
 entailer!;rewrite written_prefix_step by lia;rewrite <-HE;apply overlay_related;assumption.
Qed.
Lemma vgen16_four_groups : forall (F:Z->fp32),
 app(vgen 4 (fun j=>F(4*0+j))) (app(vgen 4 (fun j=>F(4*1+j)))
 (app(vgen 4 (fun j=>F(4*2+j))) (vgen 4 (fun j=>F(4*3+j)))))=vgen 16 F.
Proof. reflexivity. Qed.
Lemma reference_tile16 : forall K N t zp A Ps inv lo hi,
 0<=t ->16*t+16<=N ->
 vgen 16 (fun j=>lane_value K (panel_at Ps t) zp j A inv lo hi)=
 sublist (16*t) (16*t+16) (reference_values K N zp A Ps inv lo hi).
Proof.
 intros.
 rewrite <-(reference_copy 16 K N t zp A Ps inv lo hi nil) by lia.
 rewrite app_nil_r;unfold rv_vse_f32_list.
 apply(proj2(list_eq_ext _ _ (VektoRvv.RvvModel.of32 0)));split.
 - rewrite !Zlength_vgen by lia;reflexivity.
 - intros j Hj;rewrite Zlength_vgen in Hj by lia.
   rewrite !Znth_vgen by lia;rewrite reference_bits_lane by lia;symmetry;apply of32_bits32.
Qed.
Print Assumptions close_observed_reference_window.
Print Assumptions vgen16_four_groups.
Print Assumptions reference_tile16.

Lemma full_float_pair : forall x n m X Y,
 0<=n<=m ->FloatArray.full x n X ** FloatArray.full (x+4*n) (m-n) Y |--FloatArray.full x m (app X Y).
Proof.
 intros;replace (x+4*n) with(x+n*StoreFloatAsElement.sizeA) by(unfold StoreFloatAsElement.sizeA;rewrite sizeof_float;ring).
 apply FloatArray.full_merge_to_full;assumption.
Qed.
Print Assumptions full_float_pair.
