Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From Rvv128 Require Import kernel_goal.
From Rvv128 Require Import kernel_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import Snaive_C_Rules64.
Require Import VektoRvv.RvvModel.
Require Import Mp.MpModel Mp.MpModel2.
Require Import MpRvv128.Structs.
Local Open Scope sac.

From CommonLib Require Import CommonLibV171.
From Mp Require Import MpTac MpArr MpPtr MpLemmas MpLemmas2 MpTac2 MpTac3 MpChunk MpChunk2 MpChunk3 MpChunk4 MpPix MpChunkU MpChunkU2 MpChunkU3.

Lemma proof_of_xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_1 : xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_1.
Proof.
  unfold xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_1. right.
  intros. pre_process.
  ctxu_split.
  subst output_increment_pre input_increment_pre.
  unfold mp_mul.
  replace (output_pixels_pre - output_pixels_pre) with 0 by lia.
  ctx_pose.
  entailer!.
  all: try apply ul8_nv.
  - replace (step * 0 + (9 * 0 + 0)) with 0 by lia.
    pose proof (ptr_expose input_pre (Zlength T) T 0 ltac:(lia) eq_refl) as E.
    rewrite Z.mul_0_l, Z.add_0_r in E.
    replace (Zlength T - 0 - 1) with (Zlength T - (0 + 1)) in E by lia.
    sep_apply E.
    rewrite sizeof_ptr_Z.
    replace (Zlength T - 0 - 1) with (Zlength T - (0 + 1)) by lia.
    cancel.
  - symmetry. rewrite (state_0_0 0 T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc (mp_nv 0 lo) (mp_nv 0 hi) channels_pre output_pixels_pre Out ltac:(eassumption) 0 ltac:(lia)).
    reflexivity.

Qed.
Lemma proof_of_xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_19 : xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_19.
Proof.
  unfold xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_19. right.
  intros. pre_process.
  ctxu_split.
  rewrite sizeof_ptr_Z in *.
  ctx_pose. ctx_K_pose.
  subst i0 i1 i2 i3 i4 i5 i6 i7 i8 input_offset.
  rewrite Z.sub_diag in *.
  assert (HSL : Zlength (mp_state 0 T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc (mp_nv 0 lo) (mp_nv 0 hi) channels_pre Out (output_pixels_pre - output_pixels) 0 0) = Zlength Out)
    by (eapply state_length; [eassumption | lia | lia]).
  assert (Hpo : (output_pixels_pre - output_pixels) * oinc <= (output_pixels_pre - 1) * oinc) by nia.
  assert (Ha0 : 0 <= mp_mul oinc (output_pixels_pre - output_pixels) + 0) by (unfold mp_mul; nia).
  assert (Ha1 : mp_mul oinc (output_pixels_pre - output_pixels) + 0 + retval <= Zlength Out) by (unfold mp_mul; nia).
  assert (Hout : output = output_pre + (mp_mul oinc (output_pixels_pre - output_pixels) + 0) * sizeof_front_end_type FET_uchar)
    by (rewrite sizeof_uchar_Z in *; lia).
  assert (Hout2 : output + retval * sizeof_front_end_type FET_uchar = output_pre + (mp_mul oinc (output_pixels_pre - output_pixels) + 0 + retval) * sizeof_front_end_type FET_uchar)
    by (rewrite sizeof_uchar_Z in *; lia).
  entailer!.
  all: first
    [ (sep_apply (uchar_carve_undef output_pre (Zlength Out) (mp_state 0 T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc (mp_nv 0 lo) (mp_nv 0 hi) channels_pre Out (output_pixels_pre - output_pixels) 0 0) (mp_mul oinc (output_pixels_pre - output_pixels) + 0) retval ltac:(lia) ltac:(lia) ltac:(lia) HSL);
       rewrite Hout2; rewrite Hout; cancel)
    | (rewrite Z.add_0_r; first
        [ use_addr_wrap (output_pixels_pre - output_pixels) 0 | use_addr_wrap (output_pixels_pre - output_pixels) 1
        | use_addr_wrap (output_pixels_pre - output_pixels) 2 | use_addr_wrap (output_pixels_pre - output_pixels) 3
        | use_addr_wrap (output_pixels_pre - output_pixels) 4 | use_addr_wrap (output_pixels_pre - output_pixels) 5
        | use_addr_wrap (output_pixels_pre - output_pixels) 6 | use_addr_wrap (output_pixels_pre - output_pixels) 7
        | use_addr_wrap (output_pixels_pre - output_pixels) 8 ]) ].

Qed.
Lemma proof_of_xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_2 : xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_2.
Proof.
  unfold xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_2. right.
  intros. pre_process.
  ctxu_split.
  subst i.
  rewrite sizeof_ptr_Z in *.
  ctx_pose.
  assert (Hk : 0 <= mp_mul step (output_pixels_pre - output_pixels) + (9 * 0 + 0) < Zlength T).
  { unfold mp_mul.
    pose proof (Hct4 (output_pixels_pre - output_pixels) 0 ltac:(lia) ltac:(unfold mp_kn; lia)). lia. }
  entailer!.
  all: first
    [ (sep_apply (ptr_merge input_pre (Zlength T) T (mp_mul step (output_pixels_pre - output_pixels) + (9 * 0 + 0)) Hk eq_refl); cancel)
    | (unfold mp_cur;
       replace (Z.max 1 (Z.min kernel_elements_pre (9 * 0 + 0 + 1))) with 1;
       [ ring | destruct (Z.leb_spec kernel_elements_pre 0); lia ])
    | (unfold mp_ent; destruct (Z.ltb_spec (9 * 0 + 0) kernel_elements_pre); f_equal; lia) ].

Qed.
Lemma proof_of_xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_20 : xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_20.
Proof.
  unfold xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_20. right.
  intros. pre_process.
  ctxu_split.
  rewrite sizeof_ptr_Z in *.
  ctx_pose. ctx_K_pose.
  assert (HSL : Zlength (mp_state 0 T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc (mp_nv 0 lo) (mp_nv 0 hi) channels_pre Out (output_pixels_pre - output_pixels) 0 (channels_pre - c)) = Zlength Out)
    by (eapply state_length; [eassumption | lia | lia]).
  assert (Hpo : (output_pixels_pre - output_pixels) * oinc <= (output_pixels_pre - 1) * oinc) by nia.
  assert (Ha0 : 0 <= mp_mul oinc (output_pixels_pre - output_pixels) + (channels_pre - c)) by (unfold mp_mul; nia).
  assert (Ha1 : mp_mul oinc (output_pixels_pre - output_pixels) + (channels_pre - c) + retval <= Zlength Out) by (unfold mp_mul; nia).
  assert (Hout : o = output_pre + (mp_mul oinc (output_pixels_pre - output_pixels) + (channels_pre - c)) * sizeof_front_end_type FET_uchar)
    by (rewrite sizeof_uchar_Z in *; lia).
  assert (Hout2 : o + retval * sizeof_front_end_type FET_uchar = output_pre + (mp_mul oinc (output_pixels_pre - output_pixels) + (channels_pre - c) + retval) * sizeof_front_end_type FET_uchar)
    by (rewrite sizeof_uchar_Z in *; lia).
  entailer!.
  sep_apply (uchar_carve_undef output_pre (Zlength Out) (mp_state 0 T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc (mp_nv 0 lo) (mp_nv 0 hi) channels_pre Out (output_pixels_pre - output_pixels) 0 (channels_pre - c)) (mp_mul oinc (output_pixels_pre - output_pixels) + (channels_pre - c)) retval ltac:(lia) ltac:(lia) ltac:(lia) HSL).
  rewrite Hout2; rewrite Hout; cancel.

Qed.
Lemma proof_of_xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_21 : xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_21.
Proof.
  unfold xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_21. right.
  intros. pre_process.
  ctxu_split.
  rewrite sizeof_ptr_Z in *.
  ctx_pose. ctx_K_pose.
  subst output_min output_max.
  assert (Hm : mp_mul oinc (output_pixels_pre - output_pixels) = (output_pixels_pre - output_pixels) * oinc) by (unfold mp_mul; ring).
  rewrite Hm in *.
  replace (channels_pre - (c - n)) with ((channels_pre - c) + n) by lia.
  entailer!.
  all: first
    [ (rewrite sizeof_uchar_Z in *; lia)
    | (eapply (chunk_end0u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (i0 - fb) (i1 - fb) (i2 - fb) (i3 - fb) (i4 - fb) (i5 - fb) (i6 - fb) (i7 - fb) (i8 - fb)
         T_2 T_3 T_4 T_5 T_6 T_7 T_8 T_9 T_10 T_11 T_12 T_13 T_14 T_15 T_16 T_17 T_18 T_19 T_20);
       [ eassumption | eassumption | lia | lia | lia | lia | (rewrite sizeof_uchar_Z in *; lia) | lia | lia | lia | lia | lia | lia | lia | lia | lia ]) ].

Qed.
Lemma proof_of_xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_22 : xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_22.
Proof.
  unfold xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_22. right.
  intros. pre_process.
  ctxu_split.
  rewrite sizeof_ptr_Z in *.
  ctx_pose. ctx_K_pose.
  pose proof (conv_u64_s64_lt kernel_elements_pre HK0 ltac:(lia)) as Hcv.
  Exists 0.
  entailer!.
  all: first
    [ (replace (channels_pre - 0) with channels_pre by lia; reflexivity)
    | (unfold mp_nx; lia)
    | lia
    | reflexivity ].

Qed.
Lemma proof_of_xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_3 : xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_3.
Proof.
  unfold xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_3. right.
  intros. pre_process.
  ctxu_split.
  rewrite sizeof_ptr_Z in *.
  ctx_pose.
  assert (Hcur : mp_cur kernel_elements_pre 0 0 = 1).
  { unfold mp_cur. destruct (Z.leb_spec kernel_elements_pre 0); lia. }
  match goal with H2 : i = _ |- _ => rewrite Hcur in H2 end.
  replace (9 * 0 + 1) with 1 by lia.
  assert (Hk : 0 <= mp_mul step (output_pixels_pre - output_pixels) + 1 < Zlength T).
  { unfold mp_mul.
    pose proof (Hct4 (output_pixels_pre - output_pixels) 1 ltac:(lia) ltac:(unfold mp_kn; lia)). lia. }
  entailer!.
  subst i.
  sep_apply (ptr_expose input_pre (Zlength T) T (mp_mul step (output_pixels_pre - output_pixels) + 1) Hk eq_refl).
  cancel.

Qed.
Lemma proof_of_xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_41 : xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_41.
Proof.
  unfold xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_41. right.
  intros. pre_process.
  ctxu_split.
  rewrite sizeof_ptr_Z in *.
  ctx_pose. ctx_K_pose.
  pose proof (nx_bound kernel_elements_pre g_2 ltac:(lia) ltac:(assumption)) as Hnx.
  subst j0 j1 j2 j3 j4 j5 j6 j7 j8 input_offset.
  rewrite Z.sub_diag in *.
  assert (Hm : mp_mul oinc (output_pixels_pre - output_pixels) = (output_pixels_pre - output_pixels) * oinc) by (unfold mp_mul; ring).
  assert (HSL : Zlength (mp_state 0 T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc (mp_nv 0 lo) (mp_nv 0 hi) channels_pre Out (output_pixels_pre - output_pixels) (g_2 + 1) 0) = Zlength Out)
    by (eapply state_length; [eassumption | lia | lia]).
  assert (Hpo : (output_pixels_pre - output_pixels) * oinc <= (output_pixels_pre - 1) * oinc) by nia.
  assert (Ha0 : 0 <= mp_mul oinc (output_pixels_pre - output_pixels) + 0) by (unfold mp_mul; nia).
  assert (Ha1 : mp_mul oinc (output_pixels_pre - output_pixels) + 0 + retval <= Zlength Out) by (unfold mp_mul; nia).
  assert (Hout : output = output_pre + (mp_mul oinc (output_pixels_pre - output_pixels) + 0) * sizeof_front_end_type FET_uchar)
    by (rewrite sizeof_uchar_Z in *; lia).
  assert (Hout2 : output + retval * sizeof_front_end_type FET_uchar = output_pre + (mp_mul oinc (output_pixels_pre - output_pixels) + 0 + retval) * sizeof_front_end_type FET_uchar)
    by (rewrite sizeof_uchar_Z in *; lia).
  Exists g_2.
  entailer!.
  all: first
    [ (sep_apply (uchar_carve_full output_pre (Zlength Out) (mp_state 0 T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc (mp_nv 0 lo) (mp_nv 0 hi) channels_pre Out (output_pixels_pre - output_pixels) (g_2 + 1) 0) (mp_mul oinc (output_pixels_pre - output_pixels) + 0) retval ltac:(lia) ltac:(lia) ltac:(lia) HSL);
       rewrite Hout2;
       first [ (rewrite <- Hout; cancel) | cancel ])
    | (rewrite Z.add_0_r; first
        [ use_addr_wrap_t (output_pixels_pre - output_pixels) (g_2 + 1) 0 Hnx | use_addr_wrap_t (output_pixels_pre - output_pixels) (g_2 + 1) 1 Hnx
        | use_addr_wrap_t (output_pixels_pre - output_pixels) (g_2 + 1) 2 Hnx | use_addr_wrap_t (output_pixels_pre - output_pixels) (g_2 + 1) 3 Hnx
        | use_addr_wrap_t (output_pixels_pre - output_pixels) (g_2 + 1) 4 Hnx | use_addr_wrap_t (output_pixels_pre - output_pixels) (g_2 + 1) 5 Hnx
        | use_addr_wrap_t (output_pixels_pre - output_pixels) (g_2 + 1) 6 Hnx | use_addr_wrap_t (output_pixels_pre - output_pixels) (g_2 + 1) 7 Hnx
        | use_addr_wrap_t (output_pixels_pre - output_pixels) (g_2 + 1) 8 Hnx ])
    | (rewrite sizeof_uchar_Z in *; lia)
    | lia ].

Qed.
Lemma proof_of_xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_42 : xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_42.
Proof.
  unfold xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_42. right.
  intros. pre_process.
  ctxu_split.
  rewrite sizeof_ptr_Z in *.
  ctx_pose. ctx_K_pose.
  assert (Hm : mp_mul oinc (output_pixels_pre - output_pixels) = (output_pixels_pre - output_pixels) * oinc) by (unfold mp_mul; ring).
  rewrite Hm in *.
  pose proof (nx_bound kernel_elements_pre g_2 ltac:(lia) ltac:(assumption)) as Hnx.
  assert (HSL : Zlength (mp_state 0 T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc (mp_nv 0 lo) (mp_nv 0 hi) channels_pre Out (output_pixels_pre - output_pixels) (g_2 + 1) (channels_pre - d)) = Zlength Out)
    by (eapply state_length; [eassumption | lia | lia]).
  assert (Hpo : (output_pixels_pre - output_pixels) * oinc <= (output_pixels_pre - 1) * oinc) by nia.
  assert (Ha0 : 0 <= (output_pixels_pre - output_pixels) * oinc + (channels_pre - d)) by nia.
  assert (Ha1 : (output_pixels_pre - output_pixels) * oinc + (channels_pre - d) + retval <= Zlength Out) by nia.
  assert (Hout2 : p + retval * sizeof_front_end_type FET_uchar = output_pre + ((output_pixels_pre - output_pixels) * oinc + (channels_pre - d) + retval) * sizeof_front_end_type FET_uchar)
    by (rewrite sizeof_uchar_Z in *; lia).
  Exists g_2.
  entailer!.
  all: first
    [ (sep_apply (uchar_carve_full output_pre (Zlength Out) (mp_state 0 T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc (mp_nv 0 lo) (mp_nv 0 hi) channels_pre Out (output_pixels_pre - output_pixels) (g_2 + 1) (channels_pre - d)) ((output_pixels_pre - output_pixels) * oinc + (channels_pre - d)) retval ltac:(lia) ltac:(lia) ltac:(lia) HSL);
       rewrite Hout2;
       assert (Hp0 : p = output_pre + ((output_pixels_pre - output_pixels) * oinc + (channels_pre - d)) * sizeof_front_end_type FET_uchar) by (rewrite sizeof_uchar_Z in *; lia);
       rewrite <- Hp0; cancel)
    | (rewrite sizeof_uchar_Z in *; lia)
    | lia ].

Qed.
Lemma proof_of_xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_43 : xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_43.
Proof.
  unfold xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_43. right.
  intros. pre_process.
  ctxu_split.
  rewrite sizeof_ptr_Z in *.
  ctx_pose. ctx_K_pose.
  subst output_min output_max.
  assert (Hm : mp_mul oinc (output_pixels_pre - output_pixels) = (output_pixels_pre - output_pixels) * oinc) by (unfold mp_mul; ring).
  rewrite Hm in *.
  replace (channels_pre - (channels_pre - (channels_pre - d))) with (channels_pre - d) by lia.
  replace (channels_pre - (d - n)) with ((channels_pre - d) + n) by lia.
  pose proof (nx_bound kernel_elements_pre g_2 ltac:(lia) ltac:(assumption)) as Hnx.
  Exists g_2.
  entailer!.
  all: first
    [ (rewrite sizeof_uchar_Z in *; lia)
    | (eapply (chunk_end1u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (p - p) (j0 - fb) (j1 - fb) (j2 - fb) (j3 - fb) (j4 - fb) (j5 - fb) (j6 - fb) (j7 - fb) (j8 - fb)
         T_2 T_3 T_4 T_5 T_6 T_7 T_8 T_9 T_10 T_11 T_12 T_13 T_14 T_15 T_16 T_17 T_18 T_19 T_20 T_21);
       [ eassumption | eassumption | lia | lia | lia | lia | lia | lia | lia | (rewrite sizeof_uchar_Z in *; lia) | first [ reflexivity | (f_equal; lia) ] | lia | lia | lia | lia | lia | lia | lia | lia | lia ]) ].

Qed.
Lemma proof_of_xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_44 : xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_44.
Proof.
  unfold xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_44. right.
  intros. pre_process.
  ctxu_split.
  ctx_pose.
  Exists (g_2 + 1).
  entailer!.
  all: first [ (replace (channels_pre - 0) with channels_pre by lia; reflexivity) | lia | reflexivity ].

Qed.
Lemma proof_of_xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_45 : xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_45.
Proof.
  unfold xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_45. right.
  intros. pre_process.
  ctxu_split.
  rewrite sizeof_ptr_Z in *.
  ctx_pose. ctx_K_pose.
  subst output_min output_max input_increment_pre output_increment_pre.
  replace (output_pixels_pre - (output_pixels - 1)) with ((output_pixels_pre - output_pixels) + 1) by lia.
  assert (Hg : g = mp_nx kernel_elements_pre) by (apply g_eq_nx; lia).
  match goal with Hc : mp_ctx _ _ _ _ _ _ _ _ _ _ _ 0 |- _ =>
    pose proof (pix_bounds T F Out fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Hc (output_pixels_pre - output_pixels) ltac:(lia) ltac:(lia)) as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8);
    pose proof (pix_handover T F Out fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Hc 0 (mp_nv 0 lo) (mp_nv 0 hi) (output_pixels_pre - output_pixels) ltac:(lia) ltac:(lia)) as Hhand
  end.
  pose proof ptr_size_8 as Hp8.
  assert (Hsp : step * (output_pixels_pre - output_pixels) + step <= Zlength T) by nia.
  assert (Hsp0 : 0 <= step * (output_pixels_pre - output_pixels)) by nia.
  assert (HI3 : unsigned_last_nbits (unsigned_last_nbits input 64 + 8 * step) 64 = input_pre + mp_mul step ((output_pixels_pre - output_pixels) + 1) * ptr_size_Z).
  { match goal with H : input = _ |- _ => rewrite H end. rewrite Hp8. unfold mp_mul.
    rewrite (pix_input input_pre (step * (output_pixels_pre - output_pixels)) step (Zlength T)) by (rewrite ?Hp8 in *; lia). ring. }
  assert (HI6 : unsigned_last_nbits (unsigned_last_nbits input 64 + 8 * step) 64 = input_pre + (mp_mul step ((output_pixels_pre - output_pixels) + 1) + (9 * 0 + 0)) * ptr_size_Z).
  { rewrite HI3. ring. }
  assert (Hop : oinc * (output_pixels_pre - output_pixels) + oinc <= Zlength Out) by nia.
  assert (Hop0 : 0 <= oinc * (output_pixels_pre - output_pixels)) by nia.
  assert (HO : unsigned_last_nbits (unsigned_last_nbits output 64 + oinc) 64 = output_pre + mp_mul oinc ((output_pixels_pre - output_pixels) + 1) * sizeof_front_end_type FET_uchar).
  { match goal with H : output = _ |- _ => rewrite H end. rewrite sizeof_uchar_Z. unfold mp_mul.
    rewrite (pix_output output_pre (oinc * (output_pixels_pre - output_pixels) * 1) oinc (Zlength Out)) by (rewrite ?sizeof_uchar_Z in *; lia). ring. }
  assert (Hoi : 0 <= input_pixel_stride_pre * (output_pixels_pre - output_pixels)) by nia.
  assert (Eis : input_pixel_stride_pre * (output_pixels_pre - output_pixels) + input_pixel_stride_pre = (output_pixels_pre - output_pixels + 1) * input_pixel_stride_pre) by ring.
  unfold mp_two62 in B5.
  assert (HOff : unsigned_last_nbits (input_offset + input_pixel_stride_pre) 64 = input_offset_pre + mp_mul input_pixel_stride_pre ((output_pixels_pre - output_pixels) + 1)).
  { match goal with H : input_offset = _ |- _ => rewrite H end. unfold mp_mul.
    rewrite (pix_inoff input_offset_pre (input_pixel_stride_pre * (output_pixels_pre - output_pixels)) input_pixel_stride_pre) by lia. ring. }
  assert (HKb : 0 <= mp_mul step ((output_pixels_pre - output_pixels) + 1) + (9 * 0 + 0) < Zlength T).
  { unfold mp_mul. pose proof (Hct4 ((output_pixels_pre - output_pixels) + 1) 0 ltac:(lia) ltac:(unfold mp_kn; lia)). nia. }
  entailer!.
  all: first
    [ (rewrite HI6; rewrite HI3 in *; sep_apply (ptr_expose input_pre (Zlength T) T (mp_mul step ((output_pixels_pre - output_pixels) + 1) + (9 * 0 + 0)) HKb eq_refl); cancel)
    | (rewrite Hg; exact Hhand)
    | exact HI3
    | exact HI6
    | exact HOff
    | exact HO
    | lia ].

Qed.
Lemma proof_of_xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_return_wit_1 : xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_return_wit_1.
Proof.
  unfold xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_return_wit_1. right.
  intros. pre_process.
  ctxu_split.
  rewrite sizeof_ptr_Z in *.
  ctx_pose. ctx_K_pose.
  subst output_min output_max output_increment_pre.
  assert (Hg : g = mp_nx kernel_elements_pre) by (apply g_eq_nx; lia).
  match goal with Hc : mp_ctx _ _ _ _ _ _ _ _ _ _ _ 0 |- _ =>
    entailer!;
    rewrite Hg;
    rewrite (state_end 0 T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc (mp_nv 0 lo) (mp_nv 0 hi) channels_pre output_pixels_pre Out Hc (output_pixels_pre - output_pixels) ltac:(lia));
    replace (output_pixels_pre - output_pixels + 1) with output_pixels_pre by lia;
    reflexivity
  end.

Qed.
Lemma proof_of_xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_safety_wit_23 : xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_safety_wit_23.
Proof.
  unfold xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_safety_wit_23. right.
  intros. pre_process.
  ctxu_split.
  ctx_pose. ctx_K_pose.
  pose proof (conv_u64_s64_lt kernel_elements_pre HK0 ltac:(lia)) as Hcv.
  entailer!.
  all: lia.

Qed.
Lemma proof_of_xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_safety_wit_44 : xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_safety_wit_44.
Proof.
  unfold xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_safety_wit_44. right.
  intros. pre_process.
  ctxu_split.
  ctx_pose. ctx_K_pose.
  pose proof (nx_bound kernel_elements_pre g ltac:(lia) ltac:(assumption)) as Hnx.
  entailer!.
  all: lia.

Qed.
Lemma proof_of_xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_23 : xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_23.
Proof.
  unfold xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_23. right.
  intros; pre_process.
  rewrite sizeof_ptr_Z in *.
  ctxu_split. ctx_pose.
  let gg := ghost_of in
  (  try (Exists gg);
    assert (Hc : mp_cur kernel_elements_pre gg 8 = 9 * (gg + 1) + 0) by (pose proof (cur_pass_end kernel_elements_pre gg ltac:(lia) ltac:(lia)) as Hq; lia);
    match goal with H2 : i = _ |- _ => rewrite Hc in H2 end;
    assert (Hk : 0 <= mp_mul step (output_pixels_pre - output_pixels) + (9 * (gg + 1) + 0) < Zlength T) by (unfold mp_mul; pose proof (Hct4 (output_pixels_pre - output_pixels) (9 * (gg + 1) + 0) ltac:(lia) ltac:(unfold mp_kn; lia)); lia);
    entailer!; first
      [ (subst i; sep_apply (ptr_expose input_pre (Zlength T) T (mp_mul step (output_pixels_pre - output_pixels) + (9 * (gg + 1) + 0)) Hk eq_refl); cancel)
      | (apply nx_from_k; lia)
      | (symmetry; eapply state_t_0'; [eassumption | lia | lia])
      | (unfold mp_ent; destruct (Z.ltb_spec (9 * (gg + 1) + 0) kernel_elements_pre); f_equal; lia)
      | lia ]).
Qed.
Lemma proof_of_xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_24 : xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_24.
Proof.
  unfold xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_24. right.
  intros; pre_process.
  subst i.
  rewrite sizeof_ptr_Z in *.
  ctxu_split. ctx_pose.
  let gg := ghost_of in
  (  try (Exists gg);
    pose proof (nx_bound kernel_elements_pre gg ltac:(lia) ltac:(assumption));
    assert (Hk : 0 <= mp_mul step (output_pixels_pre - output_pixels) + (9 * (gg + 1) + 0) < Zlength T) by (unfold mp_mul; pose proof (Hct4 (output_pixels_pre - output_pixels) (9 * (gg + 1) + 0) ltac:(lia) ltac:(unfold mp_kn; lia)); lia);
    assert (Hcur : mp_cur kernel_elements_pre (gg + 1) 0 = 9 * (gg + 1) + 0 + 1) by (apply cur_taken; lia);
    assert (Hent : mp_ent kernel_elements_pre (gg + 1) 0 = 9 * (gg + 1) + 0) by (apply ent_taken; lia);
    entailer!; first
      [ (sep_apply (ptr_merge input_pre (Zlength T) T (mp_mul step (output_pixels_pre - output_pixels) + (9 * (gg + 1) + 0)) Hk eq_refl); cancel)
      | (rewrite Hcur; ring)
      | (rewrite Hent; reflexivity)
      | (apply nx_from_k; lia)
      | (symmetry; eapply state_t_0'; [eassumption | lia | lia])
      | lia ]).
Qed.
Lemma proof_of_xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_25 : xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_25.
Proof.
  unfold xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_25. right.
  intros; pre_process.
  rewrite sizeof_ptr_Z in *.
  ctxu_split. ctx_pose.
  let gg := ghost_of in
  (  try (Exists gg);
    assert (Hc : mp_cur kernel_elements_pre (gg + 1) (0) = 9 * (gg + 1) + 1) by (pose proof (cur_prev kernel_elements_pre gg 1 ltac:(lia) ltac:(lia) ltac:(lia)) as Hq; exact Hq);
    match goal with H2 : i = _ |- _ => rewrite Hc in H2 end;
    assert (Hk : 0 <= mp_mul step (output_pixels_pre - output_pixels) + (9 * (gg + 1) + 1) < Zlength T) by (unfold mp_mul; pose proof (Hct4 (output_pixels_pre - output_pixels) (9 * (gg + 1) + 1) ltac:(lia) ltac:(unfold mp_kn; lia)); lia);
    entailer!; first
      [ (subst i; sep_apply (ptr_expose input_pre (Zlength T) T (mp_mul step (output_pixels_pre - output_pixels) + (9 * (gg + 1) + 1)) Hk eq_refl); cancel)
      | (apply nx_from_k; lia)
      | (symmetry; eapply state_t_0'; [eassumption | lia | lia])
      | (unfold mp_ent; destruct (Z.ltb_spec (9 * (gg + 1) + 0) kernel_elements_pre); f_equal; lia)
      | lia ]).
Qed.
Lemma proof_of_xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_26_1 : xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_26_1.
Proof.
  unfold xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_26_1. right.
  intros; pre_process.
  subst i.
  rewrite sizeof_ptr_Z in *.
  ctxu_split. ctx_pose.
  let gg := ghost_of in
  (  try (Exists gg);
    assert (Hk : 0 <= mp_mul step (output_pixels_pre - output_pixels) + (9 * (gg + 1) + 1) < Zlength T) by (unfold mp_mul; pose proof (Hct4 (output_pixels_pre - output_pixels) (9 * (gg + 1) + 1) ltac:(lia) ltac:(unfold mp_kn; lia)); lia);
    assert (Hcur : mp_cur kernel_elements_pre (gg + 1) 1 = 9 * (gg + 1) + 1 + 1) by (apply cur_taken; lia);
    assert (Hent : mp_ent kernel_elements_pre (gg + 1) 1 = 9 * (gg + 1) + 1) by (apply ent_taken; lia);
    entailer!; first
      [ (sep_apply (ptr_merge input_pre (Zlength T) T (mp_mul step (output_pixels_pre - output_pixels) + (9 * (gg + 1) + 1)) Hk eq_refl); cancel)
      | (rewrite Hcur; ring)
      | (rewrite Hent; reflexivity)
      | (apply nx_from_k; lia)
      | (symmetry; eapply state_t_0'; [eassumption | lia | lia])
      | lia ]).
Qed.
Lemma proof_of_xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_26_2 : xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_26_2.
Proof.
  unfold xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_26_2. right.
  intros; pre_process.
  rewrite sizeof_ptr_Z in *.
  ctxu_split. ctx_pose.
  let gg := ghost_of in
  (  try (Exists gg);
    assert (Hcur : mp_cur kernel_elements_pre (gg + 1) (0) = mp_cur kernel_elements_pre (gg + 1) 1) by (pose proof (cur_else kernel_elements_pre gg 1 ltac:(lia) ltac:(lia) ltac:(lia)) as Hq; exact Hq);
    assert (Hent : mp_ent kernel_elements_pre (gg + 1) 0 = mp_ent kernel_elements_pre (gg + 1) 1) by (apply ent_else; lia);
    entailer!; first
      [ (rewrite Hent; reflexivity)
      | (rewrite Hcur; reflexivity)
      | (apply nx_from_k; lia)
      | (symmetry; eapply state_t_0'; [eassumption | lia | lia])
      | lia ]).
Qed.
Lemma proof_of_xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_27 : xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_27.
Proof.
  unfold xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_27. right.
  intros; pre_process.
  rewrite sizeof_ptr_Z in *.
  ctxu_split. ctx_pose.
  let gg := ghost_of in
  (  try (Exists gg);
    assert (Hc : mp_cur kernel_elements_pre (gg + 1) (1) = 9 * (gg + 1) + 2) by (pose proof (cur_prev kernel_elements_pre gg 2 ltac:(lia) ltac:(lia) ltac:(lia)) as Hq; exact Hq);
    match goal with H2 : i = _ |- _ => rewrite Hc in H2 end;
    assert (Hk : 0 <= mp_mul step (output_pixels_pre - output_pixels) + (9 * (gg + 1) + 2) < Zlength T) by (unfold mp_mul; pose proof (Hct4 (output_pixels_pre - output_pixels) (9 * (gg + 1) + 2) ltac:(lia) ltac:(unfold mp_kn; lia)); lia);
    entailer!; first
      [ (subst i; sep_apply (ptr_expose input_pre (Zlength T) T (mp_mul step (output_pixels_pre - output_pixels) + (9 * (gg + 1) + 2)) Hk eq_refl); cancel)
      | (apply nx_from_k; lia)
      | (symmetry; eapply state_t_0'; [eassumption | lia | lia])
      | (unfold mp_ent; destruct (Z.ltb_spec (9 * (gg + 1) + 0) kernel_elements_pre); f_equal; lia)
      | lia ]).
Qed.
Lemma proof_of_xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_28_1 : xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_28_1.
Proof.
  unfold xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_28_1. right.
  intros; pre_process.
  subst i.
  rewrite sizeof_ptr_Z in *.
  ctxu_split. ctx_pose.
  let gg := ghost_of in
  (  try (Exists gg);
    assert (Hk : 0 <= mp_mul step (output_pixels_pre - output_pixels) + (9 * (gg + 1) + 2) < Zlength T) by (unfold mp_mul; pose proof (Hct4 (output_pixels_pre - output_pixels) (9 * (gg + 1) + 2) ltac:(lia) ltac:(unfold mp_kn; lia)); lia);
    assert (Hcur : mp_cur kernel_elements_pre (gg + 1) 2 = 9 * (gg + 1) + 2 + 1) by (apply cur_taken; lia);
    assert (Hent : mp_ent kernel_elements_pre (gg + 1) 2 = 9 * (gg + 1) + 2) by (apply ent_taken; lia);
    entailer!; first
      [ (sep_apply (ptr_merge input_pre (Zlength T) T (mp_mul step (output_pixels_pre - output_pixels) + (9 * (gg + 1) + 2)) Hk eq_refl); cancel)
      | (rewrite Hcur; ring)
      | (rewrite Hent; reflexivity)
      | (apply nx_from_k; lia)
      | (symmetry; eapply state_t_0'; [eassumption | lia | lia])
      | lia ]).
Qed.
Lemma proof_of_xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_28_2 : xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_28_2.
Proof.
  unfold xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_28_2. right.
  intros; pre_process.
  rewrite sizeof_ptr_Z in *.
  ctxu_split. ctx_pose.
  let gg := ghost_of in
  (  try (Exists gg);
    assert (Hcur : mp_cur kernel_elements_pre (gg + 1) (1) = mp_cur kernel_elements_pre (gg + 1) 2) by (pose proof (cur_else kernel_elements_pre gg 2 ltac:(lia) ltac:(lia) ltac:(lia)) as Hq; exact Hq);
    assert (Hent : mp_ent kernel_elements_pre (gg + 1) 0 = mp_ent kernel_elements_pre (gg + 1) 2) by (apply ent_else; lia);
    entailer!; first
      [ (rewrite Hent; reflexivity)
      | (rewrite Hcur; reflexivity)
      | (apply nx_from_k; lia)
      | (symmetry; eapply state_t_0'; [eassumption | lia | lia])
      | lia ]).
Qed.
Lemma proof_of_xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_29 : xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_29.
Proof.
  unfold xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_29. right.
  intros; pre_process.
  rewrite sizeof_ptr_Z in *.
  ctxu_split. ctx_pose.
  let gg := ghost_of in
  (  try (Exists gg);
    assert (Hc : mp_cur kernel_elements_pre (gg + 1) (2) = 9 * (gg + 1) + 3) by (pose proof (cur_prev kernel_elements_pre gg 3 ltac:(lia) ltac:(lia) ltac:(lia)) as Hq; exact Hq);
    match goal with H2 : i = _ |- _ => rewrite Hc in H2 end;
    assert (Hk : 0 <= mp_mul step (output_pixels_pre - output_pixels) + (9 * (gg + 1) + 3) < Zlength T) by (unfold mp_mul; pose proof (Hct4 (output_pixels_pre - output_pixels) (9 * (gg + 1) + 3) ltac:(lia) ltac:(unfold mp_kn; lia)); lia);
    entailer!; first
      [ (subst i; sep_apply (ptr_expose input_pre (Zlength T) T (mp_mul step (output_pixels_pre - output_pixels) + (9 * (gg + 1) + 3)) Hk eq_refl); cancel)
      | (apply nx_from_k; lia)
      | (symmetry; eapply state_t_0'; [eassumption | lia | lia])
      | (unfold mp_ent; destruct (Z.ltb_spec (9 * (gg + 1) + 0) kernel_elements_pre); f_equal; lia)
      | lia ]).
Qed.
Lemma proof_of_xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_30_1 : xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_30_1.
Proof.
  unfold xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_30_1. right.
  intros; pre_process.
  subst i.
  rewrite sizeof_ptr_Z in *.
  ctxu_split. ctx_pose.
  let gg := ghost_of in
  (  try (Exists gg);
    assert (Hk : 0 <= mp_mul step (output_pixels_pre - output_pixels) + (9 * (gg + 1) + 3) < Zlength T) by (unfold mp_mul; pose proof (Hct4 (output_pixels_pre - output_pixels) (9 * (gg + 1) + 3) ltac:(lia) ltac:(unfold mp_kn; lia)); lia);
    assert (Hcur : mp_cur kernel_elements_pre (gg + 1) 3 = 9 * (gg + 1) + 3 + 1) by (apply cur_taken; lia);
    assert (Hent : mp_ent kernel_elements_pre (gg + 1) 3 = 9 * (gg + 1) + 3) by (apply ent_taken; lia);
    entailer!; first
      [ (sep_apply (ptr_merge input_pre (Zlength T) T (mp_mul step (output_pixels_pre - output_pixels) + (9 * (gg + 1) + 3)) Hk eq_refl); cancel)
      | (rewrite Hcur; ring)
      | (rewrite Hent; reflexivity)
      | (apply nx_from_k; lia)
      | (symmetry; eapply state_t_0'; [eassumption | lia | lia])
      | lia ]).
Qed.
Lemma proof_of_xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_30_2 : xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_30_2.
Proof.
  unfold xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_30_2. right.
  intros; pre_process.
  rewrite sizeof_ptr_Z in *.
  ctxu_split. ctx_pose.
  let gg := ghost_of in
  (  try (Exists gg);
    assert (Hcur : mp_cur kernel_elements_pre (gg + 1) (2) = mp_cur kernel_elements_pre (gg + 1) 3) by (pose proof (cur_else kernel_elements_pre gg 3 ltac:(lia) ltac:(lia) ltac:(lia)) as Hq; exact Hq);
    assert (Hent : mp_ent kernel_elements_pre (gg + 1) 0 = mp_ent kernel_elements_pre (gg + 1) 3) by (apply ent_else; lia);
    entailer!; first
      [ (rewrite Hent; reflexivity)
      | (rewrite Hcur; reflexivity)
      | (apply nx_from_k; lia)
      | (symmetry; eapply state_t_0'; [eassumption | lia | lia])
      | lia ]).
Qed.
Lemma proof_of_xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_31 : xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_31.
Proof.
  unfold xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_31. right.
  intros; pre_process.
  rewrite sizeof_ptr_Z in *.
  ctxu_split. ctx_pose.
  let gg := ghost_of in
  (  try (Exists gg);
    assert (Hc : mp_cur kernel_elements_pre (gg + 1) (3) = 9 * (gg + 1) + 4) by (pose proof (cur_prev kernel_elements_pre gg 4 ltac:(lia) ltac:(lia) ltac:(lia)) as Hq; exact Hq);
    match goal with H2 : i = _ |- _ => rewrite Hc in H2 end;
    assert (Hk : 0 <= mp_mul step (output_pixels_pre - output_pixels) + (9 * (gg + 1) + 4) < Zlength T) by (unfold mp_mul; pose proof (Hct4 (output_pixels_pre - output_pixels) (9 * (gg + 1) + 4) ltac:(lia) ltac:(unfold mp_kn; lia)); lia);
    entailer!; first
      [ (subst i; sep_apply (ptr_expose input_pre (Zlength T) T (mp_mul step (output_pixels_pre - output_pixels) + (9 * (gg + 1) + 4)) Hk eq_refl); cancel)
      | (apply nx_from_k; lia)
      | (symmetry; eapply state_t_0'; [eassumption | lia | lia])
      | (unfold mp_ent; destruct (Z.ltb_spec (9 * (gg + 1) + 0) kernel_elements_pre); f_equal; lia)
      | lia ]).
Qed.
Lemma proof_of_xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_32_1 : xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_32_1.
Proof.
  unfold xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_32_1. right.
  intros; pre_process.
  subst i.
  rewrite sizeof_ptr_Z in *.
  ctxu_split. ctx_pose.
  let gg := ghost_of in
  (  try (Exists gg);
    assert (Hk : 0 <= mp_mul step (output_pixels_pre - output_pixels) + (9 * (gg + 1) + 4) < Zlength T) by (unfold mp_mul; pose proof (Hct4 (output_pixels_pre - output_pixels) (9 * (gg + 1) + 4) ltac:(lia) ltac:(unfold mp_kn; lia)); lia);
    assert (Hcur : mp_cur kernel_elements_pre (gg + 1) 4 = 9 * (gg + 1) + 4 + 1) by (apply cur_taken; lia);
    assert (Hent : mp_ent kernel_elements_pre (gg + 1) 4 = 9 * (gg + 1) + 4) by (apply ent_taken; lia);
    entailer!; first
      [ (sep_apply (ptr_merge input_pre (Zlength T) T (mp_mul step (output_pixels_pre - output_pixels) + (9 * (gg + 1) + 4)) Hk eq_refl); cancel)
      | (rewrite Hcur; ring)
      | (rewrite Hent; reflexivity)
      | (apply nx_from_k; lia)
      | (symmetry; eapply state_t_0'; [eassumption | lia | lia])
      | lia ]).
Qed.
Lemma proof_of_xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_32_2 : xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_32_2.
Proof.
  unfold xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_32_2. right.
  intros; pre_process.
  rewrite sizeof_ptr_Z in *.
  ctxu_split. ctx_pose.
  let gg := ghost_of in
  (  try (Exists gg);
    assert (Hcur : mp_cur kernel_elements_pre (gg + 1) (3) = mp_cur kernel_elements_pre (gg + 1) 4) by (pose proof (cur_else kernel_elements_pre gg 4 ltac:(lia) ltac:(lia) ltac:(lia)) as Hq; exact Hq);
    assert (Hent : mp_ent kernel_elements_pre (gg + 1) 0 = mp_ent kernel_elements_pre (gg + 1) 4) by (apply ent_else; lia);
    entailer!; first
      [ (rewrite Hent; reflexivity)
      | (rewrite Hcur; reflexivity)
      | (apply nx_from_k; lia)
      | (symmetry; eapply state_t_0'; [eassumption | lia | lia])
      | lia ]).
Qed.
Lemma proof_of_xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_33 : xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_33.
Proof.
  unfold xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_33. right.
  intros; pre_process.
  rewrite sizeof_ptr_Z in *.
  ctxu_split. ctx_pose.
  let gg := ghost_of in
  (  try (Exists gg);
    assert (Hc : mp_cur kernel_elements_pre (gg + 1) (4) = 9 * (gg + 1) + 5) by (pose proof (cur_prev kernel_elements_pre gg 5 ltac:(lia) ltac:(lia) ltac:(lia)) as Hq; exact Hq);
    match goal with H2 : i = _ |- _ => rewrite Hc in H2 end;
    assert (Hk : 0 <= mp_mul step (output_pixels_pre - output_pixels) + (9 * (gg + 1) + 5) < Zlength T) by (unfold mp_mul; pose proof (Hct4 (output_pixels_pre - output_pixels) (9 * (gg + 1) + 5) ltac:(lia) ltac:(unfold mp_kn; lia)); lia);
    entailer!; first
      [ (subst i; sep_apply (ptr_expose input_pre (Zlength T) T (mp_mul step (output_pixels_pre - output_pixels) + (9 * (gg + 1) + 5)) Hk eq_refl); cancel)
      | (apply nx_from_k; lia)
      | (symmetry; eapply state_t_0'; [eassumption | lia | lia])
      | (unfold mp_ent; destruct (Z.ltb_spec (9 * (gg + 1) + 0) kernel_elements_pre); f_equal; lia)
      | lia ]).
Qed.
Lemma proof_of_xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_34_1 : xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_34_1.
Proof.
  unfold xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_34_1. right.
  intros; pre_process.
  subst i.
  rewrite sizeof_ptr_Z in *.
  ctxu_split. ctx_pose.
  let gg := ghost_of in
  (  try (Exists gg);
    assert (Hk : 0 <= mp_mul step (output_pixels_pre - output_pixels) + (9 * (gg + 1) + 5) < Zlength T) by (unfold mp_mul; pose proof (Hct4 (output_pixels_pre - output_pixels) (9 * (gg + 1) + 5) ltac:(lia) ltac:(unfold mp_kn; lia)); lia);
    assert (Hcur : mp_cur kernel_elements_pre (gg + 1) 5 = 9 * (gg + 1) + 5 + 1) by (apply cur_taken; lia);
    assert (Hent : mp_ent kernel_elements_pre (gg + 1) 5 = 9 * (gg + 1) + 5) by (apply ent_taken; lia);
    entailer!; first
      [ (sep_apply (ptr_merge input_pre (Zlength T) T (mp_mul step (output_pixels_pre - output_pixels) + (9 * (gg + 1) + 5)) Hk eq_refl); cancel)
      | (rewrite Hcur; ring)
      | (rewrite Hent; reflexivity)
      | (apply nx_from_k; lia)
      | (symmetry; eapply state_t_0'; [eassumption | lia | lia])
      | lia ]).
Qed.
Lemma proof_of_xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_34_2 : xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_34_2.
Proof.
  unfold xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_34_2. right.
  intros; pre_process.
  rewrite sizeof_ptr_Z in *.
  ctxu_split. ctx_pose.
  let gg := ghost_of in
  (  try (Exists gg);
    assert (Hcur : mp_cur kernel_elements_pre (gg + 1) (4) = mp_cur kernel_elements_pre (gg + 1) 5) by (pose proof (cur_else kernel_elements_pre gg 5 ltac:(lia) ltac:(lia) ltac:(lia)) as Hq; exact Hq);
    assert (Hent : mp_ent kernel_elements_pre (gg + 1) 0 = mp_ent kernel_elements_pre (gg + 1) 5) by (apply ent_else; lia);
    entailer!; first
      [ (rewrite Hent; reflexivity)
      | (rewrite Hcur; reflexivity)
      | (apply nx_from_k; lia)
      | (symmetry; eapply state_t_0'; [eassumption | lia | lia])
      | lia ]).
Qed.
Lemma proof_of_xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_35 : xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_35.
Proof.
  unfold xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_35. right.
  intros; pre_process.
  rewrite sizeof_ptr_Z in *.
  ctxu_split. ctx_pose.
  let gg := ghost_of in
  (  try (Exists gg);
    assert (Hc : mp_cur kernel_elements_pre (gg + 1) (5) = 9 * (gg + 1) + 6) by (pose proof (cur_prev kernel_elements_pre gg 6 ltac:(lia) ltac:(lia) ltac:(lia)) as Hq; exact Hq);
    match goal with H2 : i = _ |- _ => rewrite Hc in H2 end;
    assert (Hk : 0 <= mp_mul step (output_pixels_pre - output_pixels) + (9 * (gg + 1) + 6) < Zlength T) by (unfold mp_mul; pose proof (Hct4 (output_pixels_pre - output_pixels) (9 * (gg + 1) + 6) ltac:(lia) ltac:(unfold mp_kn; lia)); lia);
    entailer!; first
      [ (subst i; sep_apply (ptr_expose input_pre (Zlength T) T (mp_mul step (output_pixels_pre - output_pixels) + (9 * (gg + 1) + 6)) Hk eq_refl); cancel)
      | (apply nx_from_k; lia)
      | (symmetry; eapply state_t_0'; [eassumption | lia | lia])
      | (unfold mp_ent; destruct (Z.ltb_spec (9 * (gg + 1) + 0) kernel_elements_pre); f_equal; lia)
      | lia ]).
Qed.
Lemma proof_of_xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_36_1 : xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_36_1.
Proof.
  unfold xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_36_1. right.
  intros; pre_process.
  subst i.
  rewrite sizeof_ptr_Z in *.
  ctxu_split. ctx_pose.
  let gg := ghost_of in
  (  try (Exists gg);
    assert (Hk : 0 <= mp_mul step (output_pixels_pre - output_pixels) + (9 * (gg + 1) + 6) < Zlength T) by (unfold mp_mul; pose proof (Hct4 (output_pixels_pre - output_pixels) (9 * (gg + 1) + 6) ltac:(lia) ltac:(unfold mp_kn; lia)); lia);
    assert (Hcur : mp_cur kernel_elements_pre (gg + 1) 6 = 9 * (gg + 1) + 6 + 1) by (apply cur_taken; lia);
    assert (Hent : mp_ent kernel_elements_pre (gg + 1) 6 = 9 * (gg + 1) + 6) by (apply ent_taken; lia);
    entailer!; first
      [ (sep_apply (ptr_merge input_pre (Zlength T) T (mp_mul step (output_pixels_pre - output_pixels) + (9 * (gg + 1) + 6)) Hk eq_refl); cancel)
      | (rewrite Hcur; ring)
      | (rewrite Hent; reflexivity)
      | (apply nx_from_k; lia)
      | (symmetry; eapply state_t_0'; [eassumption | lia | lia])
      | lia ]).
Qed.
Lemma proof_of_xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_36_2 : xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_36_2.
Proof.
  unfold xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_36_2. right.
  intros; pre_process.
  rewrite sizeof_ptr_Z in *.
  ctxu_split. ctx_pose.
  let gg := ghost_of in
  (  try (Exists gg);
    assert (Hcur : mp_cur kernel_elements_pre (gg + 1) (5) = mp_cur kernel_elements_pre (gg + 1) 6) by (pose proof (cur_else kernel_elements_pre gg 6 ltac:(lia) ltac:(lia) ltac:(lia)) as Hq; exact Hq);
    assert (Hent : mp_ent kernel_elements_pre (gg + 1) 0 = mp_ent kernel_elements_pre (gg + 1) 6) by (apply ent_else; lia);
    entailer!; first
      [ (rewrite Hent; reflexivity)
      | (rewrite Hcur; reflexivity)
      | (apply nx_from_k; lia)
      | (symmetry; eapply state_t_0'; [eassumption | lia | lia])
      | lia ]).
Qed.
Lemma proof_of_xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_37 : xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_37.
Proof.
  unfold xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_37. right.
  intros; pre_process.
  rewrite sizeof_ptr_Z in *.
  ctxu_split. ctx_pose.
  let gg := ghost_of in
  (  try (Exists gg);
    assert (Hc : mp_cur kernel_elements_pre (gg + 1) (6) = 9 * (gg + 1) + 7) by (pose proof (cur_prev kernel_elements_pre gg 7 ltac:(lia) ltac:(lia) ltac:(lia)) as Hq; exact Hq);
    match goal with H2 : i = _ |- _ => rewrite Hc in H2 end;
    assert (Hk : 0 <= mp_mul step (output_pixels_pre - output_pixels) + (9 * (gg + 1) + 7) < Zlength T) by (unfold mp_mul; pose proof (Hct4 (output_pixels_pre - output_pixels) (9 * (gg + 1) + 7) ltac:(lia) ltac:(unfold mp_kn; lia)); lia);
    entailer!; first
      [ (subst i; sep_apply (ptr_expose input_pre (Zlength T) T (mp_mul step (output_pixels_pre - output_pixels) + (9 * (gg + 1) + 7)) Hk eq_refl); cancel)
      | (apply nx_from_k; lia)
      | (symmetry; eapply state_t_0'; [eassumption | lia | lia])
      | (unfold mp_ent; destruct (Z.ltb_spec (9 * (gg + 1) + 0) kernel_elements_pre); f_equal; lia)
      | lia ]).
Qed.
Lemma proof_of_xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_38_1 : xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_38_1.
Proof.
  unfold xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_38_1. right.
  intros; pre_process.
  subst i.
  rewrite sizeof_ptr_Z in *.
  ctxu_split. ctx_pose.
  let gg := ghost_of in
  (  try (Exists gg);
    assert (Hk : 0 <= mp_mul step (output_pixels_pre - output_pixels) + (9 * (gg + 1) + 7) < Zlength T) by (unfold mp_mul; pose proof (Hct4 (output_pixels_pre - output_pixels) (9 * (gg + 1) + 7) ltac:(lia) ltac:(unfold mp_kn; lia)); lia);
    assert (Hcur : mp_cur kernel_elements_pre (gg + 1) 7 = 9 * (gg + 1) + 7 + 1) by (apply cur_taken; lia);
    assert (Hent : mp_ent kernel_elements_pre (gg + 1) 7 = 9 * (gg + 1) + 7) by (apply ent_taken; lia);
    entailer!; first
      [ (sep_apply (ptr_merge input_pre (Zlength T) T (mp_mul step (output_pixels_pre - output_pixels) + (9 * (gg + 1) + 7)) Hk eq_refl); cancel)
      | (rewrite Hcur; ring)
      | (rewrite Hent; reflexivity)
      | (apply nx_from_k; lia)
      | (symmetry; eapply state_t_0'; [eassumption | lia | lia])
      | lia ]).
Qed.
Lemma proof_of_xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_38_2 : xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_38_2.
Proof.
  unfold xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_38_2. right.
  intros; pre_process.
  rewrite sizeof_ptr_Z in *.
  ctxu_split. ctx_pose.
  let gg := ghost_of in
  (  try (Exists gg);
    assert (Hcur : mp_cur kernel_elements_pre (gg + 1) (6) = mp_cur kernel_elements_pre (gg + 1) 7) by (pose proof (cur_else kernel_elements_pre gg 7 ltac:(lia) ltac:(lia) ltac:(lia)) as Hq; exact Hq);
    assert (Hent : mp_ent kernel_elements_pre (gg + 1) 0 = mp_ent kernel_elements_pre (gg + 1) 7) by (apply ent_else; lia);
    entailer!; first
      [ (rewrite Hent; reflexivity)
      | (rewrite Hcur; reflexivity)
      | (apply nx_from_k; lia)
      | (symmetry; eapply state_t_0'; [eassumption | lia | lia])
      | lia ]).
Qed.
Lemma proof_of_xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_39 : xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_39.
Proof.
  unfold xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_39. right.
  intros; pre_process.
  rewrite sizeof_ptr_Z in *.
  ctxu_split. ctx_pose.
  let gg := ghost_of in
  (  try (Exists gg);
    assert (Hc : mp_cur kernel_elements_pre (gg + 1) (7) = 9 * (gg + 1) + 8) by (pose proof (cur_prev kernel_elements_pre gg 8 ltac:(lia) ltac:(lia) ltac:(lia)) as Hq; exact Hq);
    match goal with H2 : i = _ |- _ => rewrite Hc in H2 end;
    assert (Hk : 0 <= mp_mul step (output_pixels_pre - output_pixels) + (9 * (gg + 1) + 8) < Zlength T) by (unfold mp_mul; pose proof (Hct4 (output_pixels_pre - output_pixels) (9 * (gg + 1) + 8) ltac:(lia) ltac:(unfold mp_kn; lia)); lia);
    entailer!; first
      [ (subst i; sep_apply (ptr_expose input_pre (Zlength T) T (mp_mul step (output_pixels_pre - output_pixels) + (9 * (gg + 1) + 8)) Hk eq_refl); cancel)
      | (apply nx_from_k; lia)
      | (symmetry; eapply state_t_0'; [eassumption | lia | lia])
      | (unfold mp_ent; destruct (Z.ltb_spec (9 * (gg + 1) + 0) kernel_elements_pre); f_equal; lia)
      | lia ]).
Qed.
Lemma proof_of_xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_40_1 : xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_40_1.
Proof.
  unfold xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_40_1. right.
  intros; pre_process.
  subst i.
  rewrite sizeof_ptr_Z in *.
  ctxu_split. ctx_pose.
  let gg := ghost_of in
  (  try (Exists gg);
    assert (Hk : 0 <= mp_mul step (output_pixels_pre - output_pixels) + (9 * (gg + 1) + 8) < Zlength T) by (unfold mp_mul; pose proof (Hct4 (output_pixels_pre - output_pixels) (9 * (gg + 1) + 8) ltac:(lia) ltac:(unfold mp_kn; lia)); lia);
    assert (Hcur : mp_cur kernel_elements_pre (gg + 1) 8 = 9 * (gg + 1) + 8 + 1) by (apply cur_taken; lia);
    assert (Hent : mp_ent kernel_elements_pre (gg + 1) 8 = 9 * (gg + 1) + 8) by (apply ent_taken; lia);
    entailer!; first
      [ (sep_apply (ptr_merge input_pre (Zlength T) T (mp_mul step (output_pixels_pre - output_pixels) + (9 * (gg + 1) + 8)) Hk eq_refl); cancel)
      | (rewrite Hcur; ring)
      | (rewrite Hent; reflexivity)
      | (apply nx_from_k; lia)
      | (symmetry; eapply state_t_0'; [eassumption | lia | lia])
      | lia ]).
Qed.
Lemma proof_of_xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_40_2 : xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_40_2.
Proof.
  unfold xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_40_2. right.
  intros; pre_process.
  rewrite sizeof_ptr_Z in *.
  ctxu_split. ctx_pose.
  let gg := ghost_of in
  (  try (Exists gg);
    assert (Hcur : mp_cur kernel_elements_pre (gg + 1) (7) = mp_cur kernel_elements_pre (gg + 1) 8) by (pose proof (cur_else kernel_elements_pre gg 8 ltac:(lia) ltac:(lia) ltac:(lia)) as Hq; exact Hq);
    assert (Hent : mp_ent kernel_elements_pre (gg + 1) 0 = mp_ent kernel_elements_pre (gg + 1) 8) by (apply ent_else; lia);
    entailer!; first
      [ (rewrite Hent; reflexivity)
      | (rewrite Hcur; reflexivity)
      | (apply nx_from_k; lia)
      | (symmetry; eapply state_t_0'; [eassumption | lia | lia])
      | lia ]).
Qed.
Lemma proof_of_xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_4_1 : xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_4_1.
Proof.
  unfold xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_4_1. right.
  intros; pre_process.
  subst i.
  rewrite sizeof_ptr_Z in *.
  ctxu_split. ctx_pose.
  assert (Hk : 0 <= mp_mul step (output_pixels_pre - output_pixels) + (9 * 0 + 1) < Zlength T).
  { unfold mp_mul.
    pose proof (Hct4 (output_pixels_pre - output_pixels) 1 ltac:(lia) ltac:(unfold mp_kn; lia)). lia. }
  entailer!.
  all: first
    [ (sep_apply (ptr_merge input_pre (Zlength T) T (mp_mul step (output_pixels_pre - output_pixels) + (9 * 0 + 1)) Hk eq_refl); cancel)
    | (unfold mp_cur; replace (Z.max 1 (Z.min kernel_elements_pre (9 * 0 + 1 + 1))) with (1 + 1) by lia; ring)
    | (unfold mp_ent; destruct (Z.ltb_spec (9 * 0 + 1) kernel_elements_pre); f_equal; lia) ].
Qed.
Lemma proof_of_xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_4_2 : xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_4_2.
Proof.
  unfold xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_4_2. right.
  intros; pre_process.
  entailer!.
  all: first
    [ (match goal with H : ?a = Znth _ _ _ |- ?a = Znth _ _ _ => rewrite H end; unfold mp_ent;
       destruct (Z.ltb_spec (9 * 0 + 0) kernel_elements_pre), (Z.ltb_spec (9 * 0 + 1) kernel_elements_pre); f_equal; lia)
    | (match goal with H : ?a = _ + (_ + mp_cur _ _ _) * _ |- ?a = _ + (_ + mp_cur _ _ _) * _ => rewrite H end; unfold mp_cur; f_equal; f_equal; lia) ].
Qed.
Lemma proof_of_xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_5 : xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_5.
Proof.
  unfold xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_5. right.
  intros; pre_process.
  rewrite sizeof_ptr_Z in *.
  ctxu_split. ctx_pose.
  assert (Hcur : mp_cur kernel_elements_pre 0 (1) = 2) by (unfold mp_cur; lia).
  rewrite Hcur in PreH20.
  replace (9 * 0 + 2) with 2 by lia.
  assert (Hk : 0 <= mp_mul step (output_pixels_pre - output_pixels) + 2 < Zlength T).
  { unfold mp_mul.
    pose proof (Hct4 (output_pixels_pre - output_pixels) 2 ltac:(lia) ltac:(unfold mp_kn; lia)). lia. }
  entailer!.
  subst i.
  sep_apply (ptr_expose input_pre (Zlength T) T (mp_mul step (output_pixels_pre - output_pixels) + 2) Hk eq_refl).
  cancel.
Qed.
Lemma proof_of_xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_6_1 : xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_6_1.
Proof.
  unfold xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_6_1. right.
  intros; pre_process.
  subst i.
  rewrite sizeof_ptr_Z in *.
  ctxu_split. ctx_pose.
  assert (Hk : 0 <= mp_mul step (output_pixels_pre - output_pixels) + (9 * 0 + 2) < Zlength T).
  { unfold mp_mul.
    pose proof (Hct4 (output_pixels_pre - output_pixels) 2 ltac:(lia) ltac:(unfold mp_kn; lia)). lia. }
  entailer!.
  all: first
    [ (sep_apply (ptr_merge input_pre (Zlength T) T (mp_mul step (output_pixels_pre - output_pixels) + (9 * 0 + 2)) Hk eq_refl); cancel)
    | (unfold mp_cur; replace (Z.max 1 (Z.min kernel_elements_pre (9 * 0 + 2 + 1))) with (2 + 1) by lia; ring)
    | (unfold mp_ent; destruct (Z.ltb_spec (9 * 0 + 2) kernel_elements_pre); f_equal; lia) ].
Qed.
Lemma proof_of_xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_6_2 : xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_6_2.
Proof.
  unfold xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_6_2. right.
  intros; pre_process.
  entailer!.
  all: first
    [ (match goal with H : ?a = Znth _ _ _ |- ?a = Znth _ _ _ => rewrite H end; unfold mp_ent;
       destruct (Z.ltb_spec (9 * 0 + 0) kernel_elements_pre), (Z.ltb_spec (9 * 0 + 2) kernel_elements_pre); f_equal; lia)
    | (match goal with H : ?a = _ + (_ + mp_cur _ _ _) * _ |- ?a = _ + (_ + mp_cur _ _ _) * _ => rewrite H end; unfold mp_cur; f_equal; f_equal; lia) ].
Qed.
Lemma proof_of_xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_7 : xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_7.
Proof.
  unfold xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_7. right.
  intros; pre_process.
  rewrite sizeof_ptr_Z in *.
  ctxu_split. ctx_pose.
  assert (Hcur : mp_cur kernel_elements_pre 0 (2) = 3) by (unfold mp_cur; lia).
  rewrite Hcur in PreH21.
  replace (9 * 0 + 3) with 3 by lia.
  assert (Hk : 0 <= mp_mul step (output_pixels_pre - output_pixels) + 3 < Zlength T).
  { unfold mp_mul.
    pose proof (Hct4 (output_pixels_pre - output_pixels) 3 ltac:(lia) ltac:(unfold mp_kn; lia)). lia. }
  entailer!.
  subst i.
  sep_apply (ptr_expose input_pre (Zlength T) T (mp_mul step (output_pixels_pre - output_pixels) + 3) Hk eq_refl).
  cancel.
Qed.
Lemma proof_of_xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_8_1 : xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_8_1.
Proof.
  unfold xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_8_1. right.
  intros; pre_process.
  subst i.
  rewrite sizeof_ptr_Z in *.
  ctxu_split. ctx_pose.
  assert (Hk : 0 <= mp_mul step (output_pixels_pre - output_pixels) + (9 * 0 + 3) < Zlength T).
  { unfold mp_mul.
    pose proof (Hct4 (output_pixels_pre - output_pixels) 3 ltac:(lia) ltac:(unfold mp_kn; lia)). lia. }
  entailer!.
  all: first
    [ (sep_apply (ptr_merge input_pre (Zlength T) T (mp_mul step (output_pixels_pre - output_pixels) + (9 * 0 + 3)) Hk eq_refl); cancel)
    | (unfold mp_cur; replace (Z.max 1 (Z.min kernel_elements_pre (9 * 0 + 3 + 1))) with (3 + 1) by lia; ring)
    | (unfold mp_ent; destruct (Z.ltb_spec (9 * 0 + 3) kernel_elements_pre); f_equal; lia) ].
Qed.
Lemma proof_of_xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_8_2 : xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_8_2.
Proof.
  unfold xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_8_2. right.
  intros; pre_process.
  entailer!.
  all: first
    [ (match goal with H : ?a = Znth _ _ _ |- ?a = Znth _ _ _ => rewrite H end; unfold mp_ent;
       destruct (Z.ltb_spec (9 * 0 + 0) kernel_elements_pre), (Z.ltb_spec (9 * 0 + 3) kernel_elements_pre); f_equal; lia)
    | (match goal with H : ?a = _ + (_ + mp_cur _ _ _) * _ |- ?a = _ + (_ + mp_cur _ _ _) * _ => rewrite H end; unfold mp_cur; f_equal; f_equal; lia) ].
Qed.
Lemma proof_of_xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_9 : xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_9.
Proof.
  unfold xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_9. right.
  intros; pre_process.
  rewrite sizeof_ptr_Z in *.
  ctxu_split. ctx_pose.
  assert (Hcur : mp_cur kernel_elements_pre 0 (3) = 4) by (unfold mp_cur; lia).
  rewrite Hcur in PreH22.
  replace (9 * 0 + 4) with 4 by lia.
  assert (Hk : 0 <= mp_mul step (output_pixels_pre - output_pixels) + 4 < Zlength T).
  { unfold mp_mul.
    pose proof (Hct4 (output_pixels_pre - output_pixels) 4 ltac:(lia) ltac:(unfold mp_kn; lia)). lia. }
  entailer!.
  subst i.
  sep_apply (ptr_expose input_pre (Zlength T) T (mp_mul step (output_pixels_pre - output_pixels) + 4) Hk eq_refl).
  cancel.
Qed.
Lemma proof_of_xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_10_1 : xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_10_1.
Proof.
  unfold xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_10_1. right.
  intros; pre_process.
  subst i.
  rewrite sizeof_ptr_Z in *.
  ctxu_split. ctx_pose.
  assert (Hk : 0 <= mp_mul step (output_pixels_pre - output_pixels) + (9 * 0 + 4) < Zlength T).
  { unfold mp_mul.
    pose proof (Hct4 (output_pixels_pre - output_pixels) 4 ltac:(lia) ltac:(unfold mp_kn; lia)). lia. }
  entailer!.
  all: first
    [ (sep_apply (ptr_merge input_pre (Zlength T) T (mp_mul step (output_pixels_pre - output_pixels) + (9 * 0 + 4)) Hk eq_refl); cancel)
    | (unfold mp_cur; replace (Z.max 1 (Z.min kernel_elements_pre (9 * 0 + 4 + 1))) with (4 + 1) by lia; ring)
    | (unfold mp_ent; destruct (Z.ltb_spec (9 * 0 + 4) kernel_elements_pre); f_equal; lia) ].
Qed.
Lemma proof_of_xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_10_2 : xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_10_2.
Proof.
  unfold xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_10_2. right.
  intros; pre_process.
  entailer!.
  all: first
    [ (match goal with H : ?a = Znth _ _ _ |- ?a = Znth _ _ _ => rewrite H end; unfold mp_ent;
       destruct (Z.ltb_spec (9 * 0 + 0) kernel_elements_pre), (Z.ltb_spec (9 * 0 + 4) kernel_elements_pre); f_equal; lia)
    | (match goal with H : ?a = _ + (_ + mp_cur _ _ _) * _ |- ?a = _ + (_ + mp_cur _ _ _) * _ => rewrite H end; unfold mp_cur; f_equal; f_equal; lia) ].
Qed.
Lemma proof_of_xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_11 : xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_11.
Proof.
  unfold xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_11. right.
  intros; pre_process.
  rewrite sizeof_ptr_Z in *.
  ctxu_split. ctx_pose.
  assert (Hcur : mp_cur kernel_elements_pre 0 (4) = 5) by (unfold mp_cur; lia).
  rewrite Hcur in PreH23.
  replace (9 * 0 + 5) with 5 by lia.
  assert (Hk : 0 <= mp_mul step (output_pixels_pre - output_pixels) + 5 < Zlength T).
  { unfold mp_mul.
    pose proof (Hct4 (output_pixels_pre - output_pixels) 5 ltac:(lia) ltac:(unfold mp_kn; lia)). lia. }
  entailer!.
  subst i.
  sep_apply (ptr_expose input_pre (Zlength T) T (mp_mul step (output_pixels_pre - output_pixels) + 5) Hk eq_refl).
  cancel.
Qed.
Lemma proof_of_xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_12_1 : xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_12_1.
Proof.
  unfold xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_12_1. right.
  intros; pre_process.
  subst i.
  rewrite sizeof_ptr_Z in *.
  ctxu_split. ctx_pose.
  assert (Hk : 0 <= mp_mul step (output_pixels_pre - output_pixels) + (9 * 0 + 5) < Zlength T).
  { unfold mp_mul.
    pose proof (Hct4 (output_pixels_pre - output_pixels) 5 ltac:(lia) ltac:(unfold mp_kn; lia)). lia. }
  entailer!.
  all: first
    [ (sep_apply (ptr_merge input_pre (Zlength T) T (mp_mul step (output_pixels_pre - output_pixels) + (9 * 0 + 5)) Hk eq_refl); cancel)
    | (unfold mp_cur; replace (Z.max 1 (Z.min kernel_elements_pre (9 * 0 + 5 + 1))) with (5 + 1) by lia; ring)
    | (unfold mp_ent; destruct (Z.ltb_spec (9 * 0 + 5) kernel_elements_pre); f_equal; lia) ].
Qed.
Lemma proof_of_xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_12_2 : xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_12_2.
Proof.
  unfold xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_12_2. right.
  intros; pre_process.
  entailer!.
  all: first
    [ (match goal with H : ?a = Znth _ _ _ |- ?a = Znth _ _ _ => rewrite H end; unfold mp_ent;
       destruct (Z.ltb_spec (9 * 0 + 0) kernel_elements_pre), (Z.ltb_spec (9 * 0 + 5) kernel_elements_pre); f_equal; lia)
    | (match goal with H : ?a = _ + (_ + mp_cur _ _ _) * _ |- ?a = _ + (_ + mp_cur _ _ _) * _ => rewrite H end; unfold mp_cur; f_equal; f_equal; lia) ].
Qed.
Lemma proof_of_xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_13 : xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_13.
Proof.
  unfold xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_13. right.
  intros; pre_process.
  rewrite sizeof_ptr_Z in *.
  ctxu_split. ctx_pose.
  assert (Hcur : mp_cur kernel_elements_pre 0 (5) = 6) by (unfold mp_cur; lia).
  rewrite Hcur in PreH24.
  replace (9 * 0 + 6) with 6 by lia.
  assert (Hk : 0 <= mp_mul step (output_pixels_pre - output_pixels) + 6 < Zlength T).
  { unfold mp_mul.
    pose proof (Hct4 (output_pixels_pre - output_pixels) 6 ltac:(lia) ltac:(unfold mp_kn; lia)). lia. }
  entailer!.
  subst i.
  sep_apply (ptr_expose input_pre (Zlength T) T (mp_mul step (output_pixels_pre - output_pixels) + 6) Hk eq_refl).
  cancel.
Qed.
Lemma proof_of_xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_14_1 : xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_14_1.
Proof.
  unfold xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_14_1. right.
  intros; pre_process.
  subst i.
  rewrite sizeof_ptr_Z in *.
  ctxu_split. ctx_pose.
  assert (Hk : 0 <= mp_mul step (output_pixels_pre - output_pixels) + (9 * 0 + 6) < Zlength T).
  { unfold mp_mul.
    pose proof (Hct4 (output_pixels_pre - output_pixels) 6 ltac:(lia) ltac:(unfold mp_kn; lia)). lia. }
  entailer!.
  all: first
    [ (sep_apply (ptr_merge input_pre (Zlength T) T (mp_mul step (output_pixels_pre - output_pixels) + (9 * 0 + 6)) Hk eq_refl); cancel)
    | (unfold mp_cur; replace (Z.max 1 (Z.min kernel_elements_pre (9 * 0 + 6 + 1))) with (6 + 1) by lia; ring)
    | (unfold mp_ent; destruct (Z.ltb_spec (9 * 0 + 6) kernel_elements_pre); f_equal; lia) ].
Qed.
Lemma proof_of_xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_14_2 : xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_14_2.
Proof.
  unfold xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_14_2. right.
  intros; pre_process.
  entailer!.
  all: first
    [ (match goal with H : ?a = Znth _ _ _ |- ?a = Znth _ _ _ => rewrite H end; unfold mp_ent;
       destruct (Z.ltb_spec (9 * 0 + 0) kernel_elements_pre), (Z.ltb_spec (9 * 0 + 6) kernel_elements_pre); f_equal; lia)
    | (match goal with H : ?a = _ + (_ + mp_cur _ _ _) * _ |- ?a = _ + (_ + mp_cur _ _ _) * _ => rewrite H end; unfold mp_cur; f_equal; f_equal; lia) ].
Qed.
Lemma proof_of_xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_15 : xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_15.
Proof.
  unfold xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_15. right.
  intros; pre_process.
  rewrite sizeof_ptr_Z in *.
  ctxu_split. ctx_pose.
  assert (Hcur : mp_cur kernel_elements_pre 0 (6) = 7) by (unfold mp_cur; lia).
  rewrite Hcur in PreH25.
  replace (9 * 0 + 7) with 7 by lia.
  assert (Hk : 0 <= mp_mul step (output_pixels_pre - output_pixels) + 7 < Zlength T).
  { unfold mp_mul.
    pose proof (Hct4 (output_pixels_pre - output_pixels) 7 ltac:(lia) ltac:(unfold mp_kn; lia)). lia. }
  entailer!.
  subst i.
  sep_apply (ptr_expose input_pre (Zlength T) T (mp_mul step (output_pixels_pre - output_pixels) + 7) Hk eq_refl).
  cancel.
Qed.
Lemma proof_of_xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_16_1 : xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_16_1.
Proof.
  unfold xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_16_1. right.
  intros; pre_process.
  subst i.
  rewrite sizeof_ptr_Z in *.
  ctxu_split. ctx_pose.
  assert (Hk : 0 <= mp_mul step (output_pixels_pre - output_pixels) + (9 * 0 + 7) < Zlength T).
  { unfold mp_mul.
    pose proof (Hct4 (output_pixels_pre - output_pixels) 7 ltac:(lia) ltac:(unfold mp_kn; lia)). lia. }
  entailer!.
  all: first
    [ (sep_apply (ptr_merge input_pre (Zlength T) T (mp_mul step (output_pixels_pre - output_pixels) + (9 * 0 + 7)) Hk eq_refl); cancel)
    | (unfold mp_cur; replace (Z.max 1 (Z.min kernel_elements_pre (9 * 0 + 7 + 1))) with (7 + 1) by lia; ring)
    | (unfold mp_ent; destruct (Z.ltb_spec (9 * 0 + 7) kernel_elements_pre); f_equal; lia) ].
Qed.
Lemma proof_of_xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_16_2 : xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_16_2.
Proof.
  unfold xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_16_2. right.
  intros; pre_process.
  entailer!.
  all: first
    [ (match goal with H : ?a = Znth _ _ _ |- ?a = Znth _ _ _ => rewrite H end; unfold mp_ent;
       destruct (Z.ltb_spec (9 * 0 + 0) kernel_elements_pre), (Z.ltb_spec (9 * 0 + 7) kernel_elements_pre); f_equal; lia)
    | (match goal with H : ?a = _ + (_ + mp_cur _ _ _) * _ |- ?a = _ + (_ + mp_cur _ _ _) * _ => rewrite H end; unfold mp_cur; f_equal; f_equal; lia) ].
Qed.
Lemma proof_of_xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_17 : xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_17.
Proof.
  unfold xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_17. right.
  intros; pre_process.
  rewrite sizeof_ptr_Z in *.
  ctxu_split. ctx_pose.
  assert (Hcur : mp_cur kernel_elements_pre 0 (7) = 8) by (unfold mp_cur; lia).
  rewrite Hcur in PreH26.
  replace (9 * 0 + 8) with 8 by lia.
  assert (Hk : 0 <= mp_mul step (output_pixels_pre - output_pixels) + 8 < Zlength T).
  { unfold mp_mul.
    pose proof (Hct4 (output_pixels_pre - output_pixels) 8 ltac:(lia) ltac:(unfold mp_kn; lia)). lia. }
  entailer!.
  subst i.
  sep_apply (ptr_expose input_pre (Zlength T) T (mp_mul step (output_pixels_pre - output_pixels) + 8) Hk eq_refl).
  cancel.
Qed.
Lemma proof_of_xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_18_1 : xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_18_1.
Proof.
  unfold xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_18_1. right.
  intros; pre_process.
  subst i.
  rewrite sizeof_ptr_Z in *.
  ctxu_split. ctx_pose.
  assert (Hk : 0 <= mp_mul step (output_pixels_pre - output_pixels) + (9 * 0 + 8) < Zlength T).
  { unfold mp_mul.
    pose proof (Hct4 (output_pixels_pre - output_pixels) 8 ltac:(lia) ltac:(unfold mp_kn; lia)). lia. }
  entailer!.
  all: first
    [ (sep_apply (ptr_merge input_pre (Zlength T) T (mp_mul step (output_pixels_pre - output_pixels) + (9 * 0 + 8)) Hk eq_refl); cancel)
    | (unfold mp_cur; replace (Z.max 1 (Z.min kernel_elements_pre (9 * 0 + 8 + 1))) with (8 + 1) by lia; ring)
    | (unfold mp_ent; destruct (Z.ltb_spec (9 * 0 + 8) kernel_elements_pre); f_equal; lia) ].
Qed.
Lemma proof_of_xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_18_2 : xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_18_2.
Proof.
  unfold xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_entail_wit_18_2. right.
  intros; pre_process.
  entailer!.
  all: first
    [ (match goal with H : ?a = Znth _ _ _ |- ?a = Znth _ _ _ => rewrite H end; unfold mp_ent;
       destruct (Z.ltb_spec (9 * 0 + 0) kernel_elements_pre), (Z.ltb_spec (9 * 0 + 8) kernel_elements_pre); f_equal; lia)
    | (match goal with H : ?a = _ + (_ + mp_cur _ _ _) * _ |- ?a = _ + (_ + mp_cur _ _ _) * _ => rewrite H end; unfold mp_cur; f_equal; f_equal; lia) ].
Qed.
Lemma proof_of_xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_partial_solve_wit_3_pure : xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_partial_solve_wit_3_pure.
Proof. unfold xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_partial_solve_wit_3_pure. intros; pre_process; try ctxu_split; try ctx_pose; try ctx_K_pose; try (pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH2) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre 0 0) ltac:(lia) (ent_range kernel_elements_pre 0 0 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH2)) ltac:(lia) ltac:(lia) ltac:((left; lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH2) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre 0 1) ltac:(lia) (ent_range kernel_elements_pre 0 1 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH2)) ltac:(lia) ltac:(lia) ltac:((left; lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH2) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre 0 2) ltac:(lia) (ent_range kernel_elements_pre 0 2 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH2)) ltac:(lia) ltac:(lia) ltac:((left; lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH2) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre 0 3) ltac:(lia) (ent_range kernel_elements_pre 0 3 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH2)) ltac:(lia) ltac:(lia) ltac:((left; lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH2) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre 0 4) ltac:(lia) (ent_range kernel_elements_pre 0 4 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH2)) ltac:(lia) ltac:(lia) ltac:((left; lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH2) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre 0 5) ltac:(lia) (ent_range kernel_elements_pre 0 5 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH2)) ltac:(lia) ltac:(lia) ltac:((left; lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH2) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre 0 6) ltac:(lia) (ent_range kernel_elements_pre 0 6 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH2)) ltac:(lia) ltac:(lia) ltac:((left; lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH2) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre 0 7) ltac:(lia) (ent_range kernel_elements_pre 0 7 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH2)) ltac:(lia) ltac:(lia) ltac:((left; lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH2) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre 0 8) ltac:(lia) (ent_range kernel_elements_pre 0 8 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH2)) ltac:(lia) ltac:(lia) ltac:((left; lia))))); try (entailer!); vc_sub3; try (unfold UndefStructPredvint8m2_t, UndefStructPredvuint8m2_t; csimpl); vc_sub3; vc_loop; try (apply UCharArray.full_to_undef_full); try (apply CharArray.full_to_undef_full).
Qed.
Lemma proof_of_xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_partial_solve_wit_4_pure : xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_partial_solve_wit_4_pure.
Proof. unfold xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_partial_solve_wit_4_pure. intros; pre_process; try ctxu_split; try ctx_pose; try ctx_K_pose; try (pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH2) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre 0 0) ltac:(lia) (ent_range kernel_elements_pre 0 0 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH2)) ltac:(lia) ltac:(lia) ltac:((left; lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH2) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre 0 1) ltac:(lia) (ent_range kernel_elements_pre 0 1 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH2)) ltac:(lia) ltac:(lia) ltac:((left; lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH2) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre 0 2) ltac:(lia) (ent_range kernel_elements_pre 0 2 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH2)) ltac:(lia) ltac:(lia) ltac:((left; lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH2) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre 0 3) ltac:(lia) (ent_range kernel_elements_pre 0 3 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH2)) ltac:(lia) ltac:(lia) ltac:((left; lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH2) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre 0 4) ltac:(lia) (ent_range kernel_elements_pre 0 4 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH2)) ltac:(lia) ltac:(lia) ltac:((left; lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH2) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre 0 5) ltac:(lia) (ent_range kernel_elements_pre 0 5 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH2)) ltac:(lia) ltac:(lia) ltac:((left; lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH2) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre 0 6) ltac:(lia) (ent_range kernel_elements_pre 0 6 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH2)) ltac:(lia) ltac:(lia) ltac:((left; lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH2) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre 0 7) ltac:(lia) (ent_range kernel_elements_pre 0 7 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH2)) ltac:(lia) ltac:(lia) ltac:((left; lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH2) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre 0 8) ltac:(lia) (ent_range kernel_elements_pre 0 8 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH2)) ltac:(lia) ltac:(lia) ltac:((left; lia))))); try (entailer!); vc_sub3; try (unfold UndefStructPredvint8m2_t, UndefStructPredvuint8m2_t; csimpl); vc_sub3; vc_loop; try (apply UCharArray.full_to_undef_full); try (apply CharArray.full_to_undef_full).
Qed.
Lemma proof_of_xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_partial_solve_wit_5_pure : xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_partial_solve_wit_5_pure.
Proof. unfold xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_partial_solve_wit_5_pure. intros; pre_process; try ctxu_split; try ctx_pose; try ctx_K_pose; try (pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH3) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre 0 0) ltac:(lia) (ent_range kernel_elements_pre 0 0 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH3)) ltac:(lia) ltac:(lia) ltac:((left; lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH3) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre 0 1) ltac:(lia) (ent_range kernel_elements_pre 0 1 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH3)) ltac:(lia) ltac:(lia) ltac:((left; lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH3) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre 0 2) ltac:(lia) (ent_range kernel_elements_pre 0 2 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH3)) ltac:(lia) ltac:(lia) ltac:((left; lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH3) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre 0 3) ltac:(lia) (ent_range kernel_elements_pre 0 3 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH3)) ltac:(lia) ltac:(lia) ltac:((left; lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH3) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre 0 4) ltac:(lia) (ent_range kernel_elements_pre 0 4 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH3)) ltac:(lia) ltac:(lia) ltac:((left; lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH3) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre 0 5) ltac:(lia) (ent_range kernel_elements_pre 0 5 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH3)) ltac:(lia) ltac:(lia) ltac:((left; lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH3) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre 0 6) ltac:(lia) (ent_range kernel_elements_pre 0 6 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH3)) ltac:(lia) ltac:(lia) ltac:((left; lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH3) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre 0 7) ltac:(lia) (ent_range kernel_elements_pre 0 7 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH3)) ltac:(lia) ltac:(lia) ltac:((left; lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH3) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre 0 8) ltac:(lia) (ent_range kernel_elements_pre 0 8 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH3)) ltac:(lia) ltac:(lia) ltac:((left; lia))))); try (entailer!); vc_sub3; try (unfold UndefStructPredvint8m2_t, UndefStructPredvuint8m2_t; csimpl); vc_sub3; vc_loop; try (apply UCharArray.full_to_undef_full); try (apply CharArray.full_to_undef_full).
Qed.
Lemma proof_of_xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_partial_solve_wit_6_pure : xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_partial_solve_wit_6_pure.
Proof. unfold xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_partial_solve_wit_6_pure. intros; pre_process; try ctxu_split; try ctx_pose; try ctx_K_pose; try (pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH4) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre 0 0) ltac:(lia) (ent_range kernel_elements_pre 0 0 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH4)) ltac:(lia) ltac:(lia) ltac:((left; lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH4) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre 0 1) ltac:(lia) (ent_range kernel_elements_pre 0 1 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH4)) ltac:(lia) ltac:(lia) ltac:((left; lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH4) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre 0 2) ltac:(lia) (ent_range kernel_elements_pre 0 2 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH4)) ltac:(lia) ltac:(lia) ltac:((left; lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH4) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre 0 3) ltac:(lia) (ent_range kernel_elements_pre 0 3 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH4)) ltac:(lia) ltac:(lia) ltac:((left; lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH4) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre 0 4) ltac:(lia) (ent_range kernel_elements_pre 0 4 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH4)) ltac:(lia) ltac:(lia) ltac:((left; lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH4) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre 0 5) ltac:(lia) (ent_range kernel_elements_pre 0 5 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH4)) ltac:(lia) ltac:(lia) ltac:((left; lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH4) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre 0 6) ltac:(lia) (ent_range kernel_elements_pre 0 6 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH4)) ltac:(lia) ltac:(lia) ltac:((left; lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH4) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre 0 7) ltac:(lia) (ent_range kernel_elements_pre 0 7 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH4)) ltac:(lia) ltac:(lia) ltac:((left; lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH4) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre 0 8) ltac:(lia) (ent_range kernel_elements_pre 0 8 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH4)) ltac:(lia) ltac:(lia) ltac:((left; lia))))); try (entailer!); vc_sub3; try (unfold UndefStructPredvint8m2_t, UndefStructPredvuint8m2_t; csimpl); vc_sub3; vc_loop; try (apply UCharArray.full_to_undef_full); try (apply CharArray.full_to_undef_full).
Qed.
Lemma proof_of_xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_partial_solve_wit_7_pure : xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_partial_solve_wit_7_pure.
Proof. unfold xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_partial_solve_wit_7_pure. intros; pre_process; try ctxu_split; try ctx_pose; try ctx_K_pose; try (pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH5) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre 0 0) ltac:(lia) (ent_range kernel_elements_pre 0 0 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH5)) ltac:(lia) ltac:(lia) ltac:((left; lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH5) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre 0 1) ltac:(lia) (ent_range kernel_elements_pre 0 1 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH5)) ltac:(lia) ltac:(lia) ltac:((left; lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH5) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre 0 2) ltac:(lia) (ent_range kernel_elements_pre 0 2 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH5)) ltac:(lia) ltac:(lia) ltac:((left; lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH5) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre 0 3) ltac:(lia) (ent_range kernel_elements_pre 0 3 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH5)) ltac:(lia) ltac:(lia) ltac:((left; lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH5) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre 0 4) ltac:(lia) (ent_range kernel_elements_pre 0 4 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH5)) ltac:(lia) ltac:(lia) ltac:((left; lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH5) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre 0 5) ltac:(lia) (ent_range kernel_elements_pre 0 5 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH5)) ltac:(lia) ltac:(lia) ltac:((left; lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH5) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre 0 6) ltac:(lia) (ent_range kernel_elements_pre 0 6 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH5)) ltac:(lia) ltac:(lia) ltac:((left; lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH5) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre 0 7) ltac:(lia) (ent_range kernel_elements_pre 0 7 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH5)) ltac:(lia) ltac:(lia) ltac:((left; lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH5) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre 0 8) ltac:(lia) (ent_range kernel_elements_pre 0 8 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH5)) ltac:(lia) ltac:(lia) ltac:((left; lia))))); try (entailer!); vc_sub3; try (unfold UndefStructPredvint8m2_t, UndefStructPredvuint8m2_t; csimpl); vc_sub3; vc_loop; try (apply UCharArray.full_to_undef_full); try (apply CharArray.full_to_undef_full).
Qed.
Lemma proof_of_xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_partial_solve_wit_8_pure : xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_partial_solve_wit_8_pure.
Proof. unfold xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_partial_solve_wit_8_pure. intros; pre_process; try ctxu_split; try ctx_pose; try ctx_K_pose; try (pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH6) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre 0 0) ltac:(lia) (ent_range kernel_elements_pre 0 0 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH6)) ltac:(lia) ltac:(lia) ltac:((left; lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH6) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre 0 1) ltac:(lia) (ent_range kernel_elements_pre 0 1 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH6)) ltac:(lia) ltac:(lia) ltac:((left; lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH6) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre 0 2) ltac:(lia) (ent_range kernel_elements_pre 0 2 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH6)) ltac:(lia) ltac:(lia) ltac:((left; lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH6) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre 0 3) ltac:(lia) (ent_range kernel_elements_pre 0 3 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH6)) ltac:(lia) ltac:(lia) ltac:((left; lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH6) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre 0 4) ltac:(lia) (ent_range kernel_elements_pre 0 4 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH6)) ltac:(lia) ltac:(lia) ltac:((left; lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH6) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre 0 5) ltac:(lia) (ent_range kernel_elements_pre 0 5 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH6)) ltac:(lia) ltac:(lia) ltac:((left; lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH6) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre 0 6) ltac:(lia) (ent_range kernel_elements_pre 0 6 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH6)) ltac:(lia) ltac:(lia) ltac:((left; lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH6) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre 0 7) ltac:(lia) (ent_range kernel_elements_pre 0 7 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH6)) ltac:(lia) ltac:(lia) ltac:((left; lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH6) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre 0 8) ltac:(lia) (ent_range kernel_elements_pre 0 8 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH6)) ltac:(lia) ltac:(lia) ltac:((left; lia))))); try (entailer!); vc_sub3; try (unfold UndefStructPredvint8m2_t, UndefStructPredvuint8m2_t; csimpl); vc_sub3; vc_loop; try (apply UCharArray.full_to_undef_full); try (apply CharArray.full_to_undef_full).
Qed.
Lemma proof_of_xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_partial_solve_wit_9_pure : xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_partial_solve_wit_9_pure.
Proof. unfold xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_partial_solve_wit_9_pure. intros; pre_process; try ctxu_split; try ctx_pose; try ctx_K_pose; try (pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH7) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre 0 0) ltac:(lia) (ent_range kernel_elements_pre 0 0 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH7)) ltac:(lia) ltac:(lia) ltac:((left; lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH7) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre 0 1) ltac:(lia) (ent_range kernel_elements_pre 0 1 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH7)) ltac:(lia) ltac:(lia) ltac:((left; lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH7) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre 0 2) ltac:(lia) (ent_range kernel_elements_pre 0 2 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH7)) ltac:(lia) ltac:(lia) ltac:((left; lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH7) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre 0 3) ltac:(lia) (ent_range kernel_elements_pre 0 3 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH7)) ltac:(lia) ltac:(lia) ltac:((left; lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH7) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre 0 4) ltac:(lia) (ent_range kernel_elements_pre 0 4 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH7)) ltac:(lia) ltac:(lia) ltac:((left; lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH7) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre 0 5) ltac:(lia) (ent_range kernel_elements_pre 0 5 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH7)) ltac:(lia) ltac:(lia) ltac:((left; lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH7) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre 0 6) ltac:(lia) (ent_range kernel_elements_pre 0 6 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH7)) ltac:(lia) ltac:(lia) ltac:((left; lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH7) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre 0 7) ltac:(lia) (ent_range kernel_elements_pre 0 7 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH7)) ltac:(lia) ltac:(lia) ltac:((left; lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH7) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre 0 8) ltac:(lia) (ent_range kernel_elements_pre 0 8 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH7)) ltac:(lia) ltac:(lia) ltac:((left; lia))))); try (entailer!); vc_sub3; try (unfold UndefStructPredvint8m2_t, UndefStructPredvuint8m2_t; csimpl); vc_sub3; vc_loop; try (apply UCharArray.full_to_undef_full); try (apply CharArray.full_to_undef_full).
Qed.
Lemma proof_of_xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_partial_solve_wit_10_pure : xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_partial_solve_wit_10_pure.
Proof. unfold xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_partial_solve_wit_10_pure. intros; pre_process; try ctxu_split; try ctx_pose; try ctx_K_pose; try (pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH8) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre 0 0) ltac:(lia) (ent_range kernel_elements_pre 0 0 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH8)) ltac:(lia) ltac:(lia) ltac:((left; lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH8) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre 0 1) ltac:(lia) (ent_range kernel_elements_pre 0 1 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH8)) ltac:(lia) ltac:(lia) ltac:((left; lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH8) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre 0 2) ltac:(lia) (ent_range kernel_elements_pre 0 2 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH8)) ltac:(lia) ltac:(lia) ltac:((left; lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH8) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre 0 3) ltac:(lia) (ent_range kernel_elements_pre 0 3 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH8)) ltac:(lia) ltac:(lia) ltac:((left; lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH8) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre 0 4) ltac:(lia) (ent_range kernel_elements_pre 0 4 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH8)) ltac:(lia) ltac:(lia) ltac:((left; lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH8) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre 0 5) ltac:(lia) (ent_range kernel_elements_pre 0 5 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH8)) ltac:(lia) ltac:(lia) ltac:((left; lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH8) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre 0 6) ltac:(lia) (ent_range kernel_elements_pre 0 6 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH8)) ltac:(lia) ltac:(lia) ltac:((left; lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH8) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre 0 7) ltac:(lia) (ent_range kernel_elements_pre 0 7 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH8)) ltac:(lia) ltac:(lia) ltac:((left; lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH8) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre 0 8) ltac:(lia) (ent_range kernel_elements_pre 0 8 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH8)) ltac:(lia) ltac:(lia) ltac:((left; lia))))); try (entailer!); vc_sub3; try (unfold UndefStructPredvint8m2_t, UndefStructPredvuint8m2_t; csimpl); vc_sub3; vc_loop; try (apply UCharArray.full_to_undef_full); try (apply CharArray.full_to_undef_full).
Qed.
Lemma proof_of_xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_partial_solve_wit_11_pure : xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_partial_solve_wit_11_pure.
Proof. unfold xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_partial_solve_wit_11_pure. intros; pre_process; try ctxu_split; try ctx_pose; try ctx_K_pose; try (pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH9) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre 0 0) ltac:(lia) (ent_range kernel_elements_pre 0 0 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH9)) ltac:(lia) ltac:(lia) ltac:((left; lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH9) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre 0 1) ltac:(lia) (ent_range kernel_elements_pre 0 1 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH9)) ltac:(lia) ltac:(lia) ltac:((left; lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH9) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre 0 2) ltac:(lia) (ent_range kernel_elements_pre 0 2 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH9)) ltac:(lia) ltac:(lia) ltac:((left; lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH9) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre 0 3) ltac:(lia) (ent_range kernel_elements_pre 0 3 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH9)) ltac:(lia) ltac:(lia) ltac:((left; lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH9) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre 0 4) ltac:(lia) (ent_range kernel_elements_pre 0 4 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH9)) ltac:(lia) ltac:(lia) ltac:((left; lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH9) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre 0 5) ltac:(lia) (ent_range kernel_elements_pre 0 5 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH9)) ltac:(lia) ltac:(lia) ltac:((left; lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH9) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre 0 6) ltac:(lia) (ent_range kernel_elements_pre 0 6 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH9)) ltac:(lia) ltac:(lia) ltac:((left; lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH9) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre 0 7) ltac:(lia) (ent_range kernel_elements_pre 0 7 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH9)) ltac:(lia) ltac:(lia) ltac:((left; lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH9) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre 0 8) ltac:(lia) (ent_range kernel_elements_pre 0 8 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH9)) ltac:(lia) ltac:(lia) ltac:((left; lia))))); try (entailer!); vc_sub3; try (unfold UndefStructPredvint8m2_t, UndefStructPredvuint8m2_t; csimpl); vc_sub3; vc_loop; try (apply UCharArray.full_to_undef_full); try (apply CharArray.full_to_undef_full).
Qed.
Lemma proof_of_xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_partial_solve_wit_12_pure : xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_partial_solve_wit_12_pure.
Proof. unfold xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_partial_solve_wit_12_pure. intros; pre_process; try ctxu_split; try ctx_pose; try ctx_K_pose; try (pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH10) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre 0 0) ltac:(lia) (ent_range kernel_elements_pre 0 0 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH10)) ltac:(lia) ltac:(lia) ltac:((left; lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH10) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre 0 1) ltac:(lia) (ent_range kernel_elements_pre 0 1 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH10)) ltac:(lia) ltac:(lia) ltac:((left; lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH10) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre 0 2) ltac:(lia) (ent_range kernel_elements_pre 0 2 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH10)) ltac:(lia) ltac:(lia) ltac:((left; lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH10) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre 0 3) ltac:(lia) (ent_range kernel_elements_pre 0 3 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH10)) ltac:(lia) ltac:(lia) ltac:((left; lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH10) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre 0 4) ltac:(lia) (ent_range kernel_elements_pre 0 4 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH10)) ltac:(lia) ltac:(lia) ltac:((left; lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH10) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre 0 5) ltac:(lia) (ent_range kernel_elements_pre 0 5 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH10)) ltac:(lia) ltac:(lia) ltac:((left; lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH10) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre 0 6) ltac:(lia) (ent_range kernel_elements_pre 0 6 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH10)) ltac:(lia) ltac:(lia) ltac:((left; lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH10) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre 0 7) ltac:(lia) (ent_range kernel_elements_pre 0 7 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH10)) ltac:(lia) ltac:(lia) ltac:((left; lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH10) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre 0 8) ltac:(lia) (ent_range kernel_elements_pre 0 8 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH10)) ltac:(lia) ltac:(lia) ltac:((left; lia))))); try (entailer!); vc_sub3; try (unfold UndefStructPredvint8m2_t, UndefStructPredvuint8m2_t; csimpl); vc_sub3; vc_loop; try (apply UCharArray.full_to_undef_full); try (apply CharArray.full_to_undef_full).
Qed.
Lemma proof_of_xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_partial_solve_wit_28_pure : xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_partial_solve_wit_28_pure.
Proof. unfold xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_partial_solve_wit_28_pure. intros; pre_process; try ctxu_split; try ctx_pose; try ctx_K_pose; try (pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH5) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre (g + 1) 0) ltac:(lia) (ent_range kernel_elements_pre (g + 1) 0 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH5)) ltac:(lia) ltac:(lia) ltac:((right; pose proof (nx_bound kernel_elements_pre g ltac:(lia) ltac:(lia)); lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH5) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre (g + 1) 1) ltac:(lia) (ent_range kernel_elements_pre (g + 1) 1 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH5)) ltac:(lia) ltac:(lia) ltac:((right; pose proof (nx_bound kernel_elements_pre g ltac:(lia) ltac:(lia)); lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH5) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre (g + 1) 2) ltac:(lia) (ent_range kernel_elements_pre (g + 1) 2 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH5)) ltac:(lia) ltac:(lia) ltac:((right; pose proof (nx_bound kernel_elements_pre g ltac:(lia) ltac:(lia)); lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH5) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre (g + 1) 3) ltac:(lia) (ent_range kernel_elements_pre (g + 1) 3 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH5)) ltac:(lia) ltac:(lia) ltac:((right; pose proof (nx_bound kernel_elements_pre g ltac:(lia) ltac:(lia)); lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH5) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre (g + 1) 4) ltac:(lia) (ent_range kernel_elements_pre (g + 1) 4 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH5)) ltac:(lia) ltac:(lia) ltac:((right; pose proof (nx_bound kernel_elements_pre g ltac:(lia) ltac:(lia)); lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH5) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre (g + 1) 5) ltac:(lia) (ent_range kernel_elements_pre (g + 1) 5 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH5)) ltac:(lia) ltac:(lia) ltac:((right; pose proof (nx_bound kernel_elements_pre g ltac:(lia) ltac:(lia)); lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH5) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre (g + 1) 6) ltac:(lia) (ent_range kernel_elements_pre (g + 1) 6 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH5)) ltac:(lia) ltac:(lia) ltac:((right; pose proof (nx_bound kernel_elements_pre g ltac:(lia) ltac:(lia)); lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH5) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre (g + 1) 7) ltac:(lia) (ent_range kernel_elements_pre (g + 1) 7 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH5)) ltac:(lia) ltac:(lia) ltac:((right; pose proof (nx_bound kernel_elements_pre g ltac:(lia) ltac:(lia)); lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH5) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre (g + 1) 8) ltac:(lia) (ent_range kernel_elements_pre (g + 1) 8 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH5)) ltac:(lia) ltac:(lia) ltac:((right; pose proof (nx_bound kernel_elements_pre g ltac:(lia) ltac:(lia)); lia))))); try (entailer!); vc_sub3; try (unfold UndefStructPredvint8m2_t, UndefStructPredvuint8m2_t; csimpl); vc_sub3; vc_loop; try (apply UCharArray.full_to_undef_full); try (apply CharArray.full_to_undef_full).
Qed.
Lemma proof_of_xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_partial_solve_wit_29_pure : xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_partial_solve_wit_29_pure.
Proof. unfold xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_partial_solve_wit_29_pure. intros; pre_process; try ctxu_split; try ctx_pose; try ctx_K_pose; try (pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH5) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre (g + 1) 0) ltac:(lia) (ent_range kernel_elements_pre (g + 1) 0 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH5)) ltac:(lia) ltac:(lia) ltac:((right; pose proof (nx_bound kernel_elements_pre g ltac:(lia) ltac:(lia)); lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH5) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre (g + 1) 1) ltac:(lia) (ent_range kernel_elements_pre (g + 1) 1 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH5)) ltac:(lia) ltac:(lia) ltac:((right; pose proof (nx_bound kernel_elements_pre g ltac:(lia) ltac:(lia)); lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH5) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre (g + 1) 2) ltac:(lia) (ent_range kernel_elements_pre (g + 1) 2 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH5)) ltac:(lia) ltac:(lia) ltac:((right; pose proof (nx_bound kernel_elements_pre g ltac:(lia) ltac:(lia)); lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH5) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre (g + 1) 3) ltac:(lia) (ent_range kernel_elements_pre (g + 1) 3 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH5)) ltac:(lia) ltac:(lia) ltac:((right; pose proof (nx_bound kernel_elements_pre g ltac:(lia) ltac:(lia)); lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH5) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre (g + 1) 4) ltac:(lia) (ent_range kernel_elements_pre (g + 1) 4 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH5)) ltac:(lia) ltac:(lia) ltac:((right; pose proof (nx_bound kernel_elements_pre g ltac:(lia) ltac:(lia)); lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH5) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre (g + 1) 5) ltac:(lia) (ent_range kernel_elements_pre (g + 1) 5 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH5)) ltac:(lia) ltac:(lia) ltac:((right; pose proof (nx_bound kernel_elements_pre g ltac:(lia) ltac:(lia)); lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH5) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre (g + 1) 6) ltac:(lia) (ent_range kernel_elements_pre (g + 1) 6 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH5)) ltac:(lia) ltac:(lia) ltac:((right; pose proof (nx_bound kernel_elements_pre g ltac:(lia) ltac:(lia)); lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH5) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre (g + 1) 7) ltac:(lia) (ent_range kernel_elements_pre (g + 1) 7 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH5)) ltac:(lia) ltac:(lia) ltac:((right; pose proof (nx_bound kernel_elements_pre g ltac:(lia) ltac:(lia)); lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH5) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre (g + 1) 8) ltac:(lia) (ent_range kernel_elements_pre (g + 1) 8 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH5)) ltac:(lia) ltac:(lia) ltac:((right; pose proof (nx_bound kernel_elements_pre g ltac:(lia) ltac:(lia)); lia))))); try (entailer!); vc_sub3; try (unfold UndefStructPredvint8m2_t, UndefStructPredvuint8m2_t; csimpl); vc_sub3; vc_loop; try (apply UCharArray.full_to_undef_full); try (apply CharArray.full_to_undef_full).
Qed.
Lemma proof_of_xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_partial_solve_wit_30_pure : xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_partial_solve_wit_30_pure.
Proof. unfold xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_partial_solve_wit_30_pure. intros; pre_process; try ctxu_split; try ctx_pose; try ctx_K_pose; try (pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH6) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre (g + 1) 0) ltac:(lia) (ent_range kernel_elements_pre (g + 1) 0 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH6)) ltac:(lia) ltac:(lia) ltac:((right; pose proof (nx_bound kernel_elements_pre g ltac:(lia) ltac:(lia)); lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH6) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre (g + 1) 1) ltac:(lia) (ent_range kernel_elements_pre (g + 1) 1 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH6)) ltac:(lia) ltac:(lia) ltac:((right; pose proof (nx_bound kernel_elements_pre g ltac:(lia) ltac:(lia)); lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH6) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre (g + 1) 2) ltac:(lia) (ent_range kernel_elements_pre (g + 1) 2 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH6)) ltac:(lia) ltac:(lia) ltac:((right; pose proof (nx_bound kernel_elements_pre g ltac:(lia) ltac:(lia)); lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH6) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre (g + 1) 3) ltac:(lia) (ent_range kernel_elements_pre (g + 1) 3 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH6)) ltac:(lia) ltac:(lia) ltac:((right; pose proof (nx_bound kernel_elements_pre g ltac:(lia) ltac:(lia)); lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH6) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre (g + 1) 4) ltac:(lia) (ent_range kernel_elements_pre (g + 1) 4 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH6)) ltac:(lia) ltac:(lia) ltac:((right; pose proof (nx_bound kernel_elements_pre g ltac:(lia) ltac:(lia)); lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH6) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre (g + 1) 5) ltac:(lia) (ent_range kernel_elements_pre (g + 1) 5 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH6)) ltac:(lia) ltac:(lia) ltac:((right; pose proof (nx_bound kernel_elements_pre g ltac:(lia) ltac:(lia)); lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH6) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre (g + 1) 6) ltac:(lia) (ent_range kernel_elements_pre (g + 1) 6 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH6)) ltac:(lia) ltac:(lia) ltac:((right; pose proof (nx_bound kernel_elements_pre g ltac:(lia) ltac:(lia)); lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH6) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre (g + 1) 7) ltac:(lia) (ent_range kernel_elements_pre (g + 1) 7 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH6)) ltac:(lia) ltac:(lia) ltac:((right; pose proof (nx_bound kernel_elements_pre g ltac:(lia) ltac:(lia)); lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH6) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre (g + 1) 8) ltac:(lia) (ent_range kernel_elements_pre (g + 1) 8 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH6)) ltac:(lia) ltac:(lia) ltac:((right; pose proof (nx_bound kernel_elements_pre g ltac:(lia) ltac:(lia)); lia))))); try (entailer!); vc_sub3; try (unfold UndefStructPredvint8m2_t, UndefStructPredvuint8m2_t; csimpl); vc_sub3; vc_loop; try (apply UCharArray.full_to_undef_full); try (apply CharArray.full_to_undef_full).
Qed.
Lemma proof_of_xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_partial_solve_wit_31_pure : xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_partial_solve_wit_31_pure.
Proof. unfold xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_partial_solve_wit_31_pure. intros; pre_process; try ctxu_split; try ctx_pose; try ctx_K_pose; try (pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH7) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre (g + 1) 0) ltac:(lia) (ent_range kernel_elements_pre (g + 1) 0 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH7)) ltac:(lia) ltac:(lia) ltac:((right; pose proof (nx_bound kernel_elements_pre g ltac:(lia) ltac:(lia)); lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH7) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre (g + 1) 1) ltac:(lia) (ent_range kernel_elements_pre (g + 1) 1 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH7)) ltac:(lia) ltac:(lia) ltac:((right; pose proof (nx_bound kernel_elements_pre g ltac:(lia) ltac:(lia)); lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH7) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre (g + 1) 2) ltac:(lia) (ent_range kernel_elements_pre (g + 1) 2 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH7)) ltac:(lia) ltac:(lia) ltac:((right; pose proof (nx_bound kernel_elements_pre g ltac:(lia) ltac:(lia)); lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH7) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre (g + 1) 3) ltac:(lia) (ent_range kernel_elements_pre (g + 1) 3 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH7)) ltac:(lia) ltac:(lia) ltac:((right; pose proof (nx_bound kernel_elements_pre g ltac:(lia) ltac:(lia)); lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH7) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre (g + 1) 4) ltac:(lia) (ent_range kernel_elements_pre (g + 1) 4 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH7)) ltac:(lia) ltac:(lia) ltac:((right; pose proof (nx_bound kernel_elements_pre g ltac:(lia) ltac:(lia)); lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH7) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre (g + 1) 5) ltac:(lia) (ent_range kernel_elements_pre (g + 1) 5 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH7)) ltac:(lia) ltac:(lia) ltac:((right; pose proof (nx_bound kernel_elements_pre g ltac:(lia) ltac:(lia)); lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH7) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre (g + 1) 6) ltac:(lia) (ent_range kernel_elements_pre (g + 1) 6 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH7)) ltac:(lia) ltac:(lia) ltac:((right; pose proof (nx_bound kernel_elements_pre g ltac:(lia) ltac:(lia)); lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH7) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre (g + 1) 7) ltac:(lia) (ent_range kernel_elements_pre (g + 1) 7 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH7)) ltac:(lia) ltac:(lia) ltac:((right; pose proof (nx_bound kernel_elements_pre g ltac:(lia) ltac:(lia)); lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH7) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre (g + 1) 8) ltac:(lia) (ent_range kernel_elements_pre (g + 1) 8 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH7)) ltac:(lia) ltac:(lia) ltac:((right; pose proof (nx_bound kernel_elements_pre g ltac:(lia) ltac:(lia)); lia))))); try (entailer!); vc_sub3; try (unfold UndefStructPredvint8m2_t, UndefStructPredvuint8m2_t; csimpl); vc_sub3; vc_loop; try (apply UCharArray.full_to_undef_full); try (apply CharArray.full_to_undef_full).
Qed.
Lemma proof_of_xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_partial_solve_wit_32_pure : xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_partial_solve_wit_32_pure.
Proof. unfold xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_partial_solve_wit_32_pure. intros; pre_process; try ctxu_split; try ctx_pose; try ctx_K_pose; try (pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH8) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre (g + 1) 0) ltac:(lia) (ent_range kernel_elements_pre (g + 1) 0 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH8)) ltac:(lia) ltac:(lia) ltac:((right; pose proof (nx_bound kernel_elements_pre g ltac:(lia) ltac:(lia)); lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH8) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre (g + 1) 1) ltac:(lia) (ent_range kernel_elements_pre (g + 1) 1 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH8)) ltac:(lia) ltac:(lia) ltac:((right; pose proof (nx_bound kernel_elements_pre g ltac:(lia) ltac:(lia)); lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH8) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre (g + 1) 2) ltac:(lia) (ent_range kernel_elements_pre (g + 1) 2 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH8)) ltac:(lia) ltac:(lia) ltac:((right; pose proof (nx_bound kernel_elements_pre g ltac:(lia) ltac:(lia)); lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH8) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre (g + 1) 3) ltac:(lia) (ent_range kernel_elements_pre (g + 1) 3 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH8)) ltac:(lia) ltac:(lia) ltac:((right; pose proof (nx_bound kernel_elements_pre g ltac:(lia) ltac:(lia)); lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH8) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre (g + 1) 4) ltac:(lia) (ent_range kernel_elements_pre (g + 1) 4 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH8)) ltac:(lia) ltac:(lia) ltac:((right; pose proof (nx_bound kernel_elements_pre g ltac:(lia) ltac:(lia)); lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH8) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre (g + 1) 5) ltac:(lia) (ent_range kernel_elements_pre (g + 1) 5 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH8)) ltac:(lia) ltac:(lia) ltac:((right; pose proof (nx_bound kernel_elements_pre g ltac:(lia) ltac:(lia)); lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH8) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre (g + 1) 6) ltac:(lia) (ent_range kernel_elements_pre (g + 1) 6 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH8)) ltac:(lia) ltac:(lia) ltac:((right; pose proof (nx_bound kernel_elements_pre g ltac:(lia) ltac:(lia)); lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH8) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre (g + 1) 7) ltac:(lia) (ent_range kernel_elements_pre (g + 1) 7 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH8)) ltac:(lia) ltac:(lia) ltac:((right; pose proof (nx_bound kernel_elements_pre g ltac:(lia) ltac:(lia)); lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH8) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre (g + 1) 8) ltac:(lia) (ent_range kernel_elements_pre (g + 1) 8 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH8)) ltac:(lia) ltac:(lia) ltac:((right; pose proof (nx_bound kernel_elements_pre g ltac:(lia) ltac:(lia)); lia))))); try (entailer!); vc_sub3; try (unfold UndefStructPredvint8m2_t, UndefStructPredvuint8m2_t; csimpl); vc_sub3; vc_loop; try (apply UCharArray.full_to_undef_full); try (apply CharArray.full_to_undef_full).
Qed.
Lemma proof_of_xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_partial_solve_wit_33_pure : xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_partial_solve_wit_33_pure.
Proof. unfold xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_partial_solve_wit_33_pure. intros; pre_process; try ctxu_split; try ctx_pose; try ctx_K_pose; try (pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH9) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre (g + 1) 0) ltac:(lia) (ent_range kernel_elements_pre (g + 1) 0 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH9)) ltac:(lia) ltac:(lia) ltac:((right; pose proof (nx_bound kernel_elements_pre g ltac:(lia) ltac:(lia)); lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH9) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre (g + 1) 1) ltac:(lia) (ent_range kernel_elements_pre (g + 1) 1 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH9)) ltac:(lia) ltac:(lia) ltac:((right; pose proof (nx_bound kernel_elements_pre g ltac:(lia) ltac:(lia)); lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH9) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre (g + 1) 2) ltac:(lia) (ent_range kernel_elements_pre (g + 1) 2 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH9)) ltac:(lia) ltac:(lia) ltac:((right; pose proof (nx_bound kernel_elements_pre g ltac:(lia) ltac:(lia)); lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH9) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre (g + 1) 3) ltac:(lia) (ent_range kernel_elements_pre (g + 1) 3 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH9)) ltac:(lia) ltac:(lia) ltac:((right; pose proof (nx_bound kernel_elements_pre g ltac:(lia) ltac:(lia)); lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH9) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre (g + 1) 4) ltac:(lia) (ent_range kernel_elements_pre (g + 1) 4 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH9)) ltac:(lia) ltac:(lia) ltac:((right; pose proof (nx_bound kernel_elements_pre g ltac:(lia) ltac:(lia)); lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH9) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre (g + 1) 5) ltac:(lia) (ent_range kernel_elements_pre (g + 1) 5 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH9)) ltac:(lia) ltac:(lia) ltac:((right; pose proof (nx_bound kernel_elements_pre g ltac:(lia) ltac:(lia)); lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH9) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre (g + 1) 6) ltac:(lia) (ent_range kernel_elements_pre (g + 1) 6 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH9)) ltac:(lia) ltac:(lia) ltac:((right; pose proof (nx_bound kernel_elements_pre g ltac:(lia) ltac:(lia)); lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH9) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre (g + 1) 7) ltac:(lia) (ent_range kernel_elements_pre (g + 1) 7 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH9)) ltac:(lia) ltac:(lia) ltac:((right; pose proof (nx_bound kernel_elements_pre g ltac:(lia) ltac:(lia)); lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH9) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre (g + 1) 8) ltac:(lia) (ent_range kernel_elements_pre (g + 1) 8 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH9)) ltac:(lia) ltac:(lia) ltac:((right; pose proof (nx_bound kernel_elements_pre g ltac:(lia) ltac:(lia)); lia))))); try (entailer!); vc_sub3; try (unfold UndefStructPredvint8m2_t, UndefStructPredvuint8m2_t; csimpl); vc_sub3; vc_loop; try (apply UCharArray.full_to_undef_full); try (apply CharArray.full_to_undef_full).
Qed.
Lemma proof_of_xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_partial_solve_wit_34_pure : xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_partial_solve_wit_34_pure.
Proof. unfold xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_partial_solve_wit_34_pure. intros; pre_process; try ctxu_split; try ctx_pose; try ctx_K_pose; try (pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH10) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre (g + 1) 0) ltac:(lia) (ent_range kernel_elements_pre (g + 1) 0 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH10)) ltac:(lia) ltac:(lia) ltac:((right; pose proof (nx_bound kernel_elements_pre g ltac:(lia) ltac:(lia)); lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH10) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre (g + 1) 1) ltac:(lia) (ent_range kernel_elements_pre (g + 1) 1 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH10)) ltac:(lia) ltac:(lia) ltac:((right; pose proof (nx_bound kernel_elements_pre g ltac:(lia) ltac:(lia)); lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH10) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre (g + 1) 2) ltac:(lia) (ent_range kernel_elements_pre (g + 1) 2 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH10)) ltac:(lia) ltac:(lia) ltac:((right; pose proof (nx_bound kernel_elements_pre g ltac:(lia) ltac:(lia)); lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH10) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre (g + 1) 3) ltac:(lia) (ent_range kernel_elements_pre (g + 1) 3 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH10)) ltac:(lia) ltac:(lia) ltac:((right; pose proof (nx_bound kernel_elements_pre g ltac:(lia) ltac:(lia)); lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH10) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre (g + 1) 4) ltac:(lia) (ent_range kernel_elements_pre (g + 1) 4 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH10)) ltac:(lia) ltac:(lia) ltac:((right; pose proof (nx_bound kernel_elements_pre g ltac:(lia) ltac:(lia)); lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH10) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre (g + 1) 5) ltac:(lia) (ent_range kernel_elements_pre (g + 1) 5 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH10)) ltac:(lia) ltac:(lia) ltac:((right; pose proof (nx_bound kernel_elements_pre g ltac:(lia) ltac:(lia)); lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH10) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre (g + 1) 6) ltac:(lia) (ent_range kernel_elements_pre (g + 1) 6 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH10)) ltac:(lia) ltac:(lia) ltac:((right; pose proof (nx_bound kernel_elements_pre g ltac:(lia) ltac:(lia)); lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH10) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre (g + 1) 7) ltac:(lia) (ent_range kernel_elements_pre (g + 1) 7 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH10)) ltac:(lia) ltac:(lia) ltac:((right; pose proof (nx_bound kernel_elements_pre g ltac:(lia) ltac:(lia)); lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH10) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre (g + 1) 8) ltac:(lia) (ent_range kernel_elements_pre (g + 1) 8 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH10)) ltac:(lia) ltac:(lia) ltac:((right; pose proof (nx_bound kernel_elements_pre g ltac:(lia) ltac:(lia)); lia))))); try (entailer!); vc_sub3; try (unfold UndefStructPredvint8m2_t, UndefStructPredvuint8m2_t; csimpl); vc_sub3; vc_loop; try (apply UCharArray.full_to_undef_full); try (apply CharArray.full_to_undef_full).
Qed.
Lemma proof_of_xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_partial_solve_wit_35_pure : xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_partial_solve_wit_35_pure.
Proof. unfold xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_partial_solve_wit_35_pure. intros; pre_process; try ctxu_split; try ctx_pose; try ctx_K_pose; try (pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH11) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre (g + 1) 0) ltac:(lia) (ent_range kernel_elements_pre (g + 1) 0 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH11)) ltac:(lia) ltac:(lia) ltac:((right; pose proof (nx_bound kernel_elements_pre g ltac:(lia) ltac:(lia)); lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH11) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre (g + 1) 1) ltac:(lia) (ent_range kernel_elements_pre (g + 1) 1 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH11)) ltac:(lia) ltac:(lia) ltac:((right; pose proof (nx_bound kernel_elements_pre g ltac:(lia) ltac:(lia)); lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH11) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre (g + 1) 2) ltac:(lia) (ent_range kernel_elements_pre (g + 1) 2 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH11)) ltac:(lia) ltac:(lia) ltac:((right; pose proof (nx_bound kernel_elements_pre g ltac:(lia) ltac:(lia)); lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH11) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre (g + 1) 3) ltac:(lia) (ent_range kernel_elements_pre (g + 1) 3 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH11)) ltac:(lia) ltac:(lia) ltac:((right; pose proof (nx_bound kernel_elements_pre g ltac:(lia) ltac:(lia)); lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH11) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre (g + 1) 4) ltac:(lia) (ent_range kernel_elements_pre (g + 1) 4 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH11)) ltac:(lia) ltac:(lia) ltac:((right; pose proof (nx_bound kernel_elements_pre g ltac:(lia) ltac:(lia)); lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH11) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre (g + 1) 5) ltac:(lia) (ent_range kernel_elements_pre (g + 1) 5 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH11)) ltac:(lia) ltac:(lia) ltac:((right; pose proof (nx_bound kernel_elements_pre g ltac:(lia) ltac:(lia)); lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH11) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre (g + 1) 6) ltac:(lia) (ent_range kernel_elements_pre (g + 1) 6 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH11)) ltac:(lia) ltac:(lia) ltac:((right; pose proof (nx_bound kernel_elements_pre g ltac:(lia) ltac:(lia)); lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH11) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre (g + 1) 7) ltac:(lia) (ent_range kernel_elements_pre (g + 1) 7 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH11)) ltac:(lia) ltac:(lia) ltac:((right; pose proof (nx_bound kernel_elements_pre g ltac:(lia) ltac:(lia)); lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH11) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre (g + 1) 8) ltac:(lia) (ent_range kernel_elements_pre (g + 1) 8 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH11)) ltac:(lia) ltac:(lia) ltac:((right; pose proof (nx_bound kernel_elements_pre g ltac:(lia) ltac:(lia)); lia))))); try (entailer!); vc_sub3; try (unfold UndefStructPredvint8m2_t, UndefStructPredvuint8m2_t; csimpl); vc_sub3; vc_loop; try (apply UCharArray.full_to_undef_full); try (apply CharArray.full_to_undef_full).
Qed.
Lemma proof_of_xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_partial_solve_wit_36_pure : xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_partial_solve_wit_36_pure.
Proof. unfold xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_partial_solve_wit_36_pure. intros; pre_process; try ctxu_split; try ctx_pose; try ctx_K_pose; try (pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH12) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre (g + 1) 0) ltac:(lia) (ent_range kernel_elements_pre (g + 1) 0 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH12)) ltac:(lia) ltac:(lia) ltac:((right; pose proof (nx_bound kernel_elements_pre g ltac:(lia) ltac:(lia)); lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH12) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre (g + 1) 1) ltac:(lia) (ent_range kernel_elements_pre (g + 1) 1 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH12)) ltac:(lia) ltac:(lia) ltac:((right; pose proof (nx_bound kernel_elements_pre g ltac:(lia) ltac:(lia)); lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH12) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre (g + 1) 2) ltac:(lia) (ent_range kernel_elements_pre (g + 1) 2 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH12)) ltac:(lia) ltac:(lia) ltac:((right; pose proof (nx_bound kernel_elements_pre g ltac:(lia) ltac:(lia)); lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH12) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre (g + 1) 3) ltac:(lia) (ent_range kernel_elements_pre (g + 1) 3 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH12)) ltac:(lia) ltac:(lia) ltac:((right; pose proof (nx_bound kernel_elements_pre g ltac:(lia) ltac:(lia)); lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH12) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre (g + 1) 4) ltac:(lia) (ent_range kernel_elements_pre (g + 1) 4 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH12)) ltac:(lia) ltac:(lia) ltac:((right; pose proof (nx_bound kernel_elements_pre g ltac:(lia) ltac:(lia)); lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH12) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre (g + 1) 5) ltac:(lia) (ent_range kernel_elements_pre (g + 1) 5 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH12)) ltac:(lia) ltac:(lia) ltac:((right; pose proof (nx_bound kernel_elements_pre g ltac:(lia) ltac:(lia)); lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH12) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre (g + 1) 6) ltac:(lia) (ent_range kernel_elements_pre (g + 1) 6 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH12)) ltac:(lia) ltac:(lia) ltac:((right; pose proof (nx_bound kernel_elements_pre g ltac:(lia) ltac:(lia)); lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH12) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre (g + 1) 7) ltac:(lia) (ent_range kernel_elements_pre (g + 1) 7 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH12)) ltac:(lia) ltac:(lia) ltac:((right; pose proof (nx_bound kernel_elements_pre g ltac:(lia) ltac:(lia)); lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH12) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre (g + 1) 8) ltac:(lia) (ent_range kernel_elements_pre (g + 1) 8 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH12)) ltac:(lia) ltac:(lia) ltac:((right; pose proof (nx_bound kernel_elements_pre g ltac:(lia) ltac:(lia)); lia))))); try (entailer!); vc_sub3; try (unfold UndefStructPredvint8m2_t, UndefStructPredvuint8m2_t; csimpl); vc_sub3; vc_loop; try (apply UCharArray.full_to_undef_full); try (apply CharArray.full_to_undef_full).
Qed.
Lemma proof_of_xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_partial_solve_wit_37_pure : xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_partial_solve_wit_37_pure.
Proof. unfold xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v_partial_solve_wit_37_pure. intros; pre_process; try ctxu_split; try ctx_pose; try ctx_K_pose; try (pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH13) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre (g + 1) 0) ltac:(lia) (ent_range kernel_elements_pre (g + 1) 0 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH13)) ltac:(lia) ltac:(lia) ltac:((right; pose proof (nx_bound kernel_elements_pre g ltac:(lia) ltac:(lia)); lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH13) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre (g + 1) 1) ltac:(lia) (ent_range kernel_elements_pre (g + 1) 1 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH13)) ltac:(lia) ltac:(lia) ltac:((right; pose proof (nx_bound kernel_elements_pre g ltac:(lia) ltac:(lia)); lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH13) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre (g + 1) 2) ltac:(lia) (ent_range kernel_elements_pre (g + 1) 2 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH13)) ltac:(lia) ltac:(lia) ltac:((right; pose proof (nx_bound kernel_elements_pre g ltac:(lia) ltac:(lia)); lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH13) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre (g + 1) 3) ltac:(lia) (ent_range kernel_elements_pre (g + 1) 3 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH13)) ltac:(lia) ltac:(lia) ltac:((right; pose proof (nx_bound kernel_elements_pre g ltac:(lia) ltac:(lia)); lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH13) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre (g + 1) 4) ltac:(lia) (ent_range kernel_elements_pre (g + 1) 4 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH13)) ltac:(lia) ltac:(lia) ltac:((right; pose proof (nx_bound kernel_elements_pre g ltac:(lia) ltac:(lia)); lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH13) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre (g + 1) 5) ltac:(lia) (ent_range kernel_elements_pre (g + 1) 5 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH13)) ltac:(lia) ltac:(lia) ltac:((right; pose proof (nx_bound kernel_elements_pre g ltac:(lia) ltac:(lia)); lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH13) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre (g + 1) 6) ltac:(lia) (ent_range kernel_elements_pre (g + 1) 6 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH13)) ltac:(lia) ltac:(lia) ltac:((right; pose proof (nx_bound kernel_elements_pre g ltac:(lia) ltac:(lia)); lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH13) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre (g + 1) 7) ltac:(lia) (ent_range kernel_elements_pre (g + 1) 7 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH13)) ltac:(lia) ltac:(lia) ltac:((right; pose proof (nx_bound kernel_elements_pre g ltac:(lia) ltac:(lia)); lia)))); pose proof (rows_inst T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH13) (output_pixels_pre - output_pixels) (mp_ent kernel_elements_pre (g + 1) 8) ltac:(lia) (ent_range kernel_elements_pre (g + 1) 8 (ctx_K T F fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre Out (proj1 PreH13)) ltac:(lia) ltac:(lia) ltac:((right; pose proof (nx_bound kernel_elements_pre g ltac:(lia) ltac:(lia)); lia))))); try (entailer!); vc_sub3; try (unfold UndefStructPredvint8m2_t, UndefStructPredvuint8m2_t; csimpl); vc_sub3; vc_loop; try (apply UCharArray.full_to_undef_full); try (apply CharArray.full_to_undef_full).
Qed.
