(* One loop iteration of the RVV qu8 prelu kernels: the list form of the library contracts (every intrinsic returns
   `app (rv_..._list vl ...) T` with an arbitrary tail T) composed along the kernel body equals the PreluSpec lists.
   Pointwise: lane j of the stored chunk = prelu_elem on lane j of the inputs. *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import SeparationLogic FloatLib.
From VektoRvv Require Import RvvModel.
From PreluSpec Require Import FloatLane PreluLane AddRel LaneAll PreluSpec UCharFacts.
Import ListNotations.
Local Open Scope Z_scope.

Lemma znth_app1 : forall (l1 l2 : list Z) j, 0 <= j < Zlength l1 -> Znth j (l1 ++ l2) 0 = Znth j l1 0.
Proof. intros l1 l2 j H. unfold Znth. rewrite app_nth1; [reflexivity|]. rewrite Zlength_correct in H. lia. Qed.

Lemma lane_vgen : forall (g : Z -> Z) n T j, 0 <= j < n -> Znth j (vgen n g ++ T) 0 = g j.
Proof. intros g n T j H. rewrite znth_app1 by (rewrite Zlength_vgen by lia; lia). apply Znth_vgen. exact H. Qed.
Lemma lane_vmap1 : forall f n X T j, 0 <= j < n -> Znth j (vmap1 f n X ++ T) 0 = f (Znth j X 0).
Proof. intros. unfold vmap1. exact (lane_vgen (fun j0 => f (Znth j0 X 0)) n T j H). Qed.
Lemma lane_vmap2 : forall f n X Y T j, 0 <= j < n -> Znth j (vmap2 f n X Y ++ T) 0 = f (Znth j X 0) (Znth j Y 0).
Proof. intros. unfold vmap2. exact (lane_vgen (fun j0 => f (Znth j0 X 0) (Znth j0 Y 0)) n T j H). Qed.
Lemma lane_vmap3 : forall f n X Y Z' T j, 0 <= j < n ->
  Znth j (vmap3 f n X Y Z' ++ T) 0 = f (Znth j X 0) (Znth j Y 0) (Znth j Z' 0).
Proof. intros. unfold vmap3. exact (lane_vgen (fun j0 => f (Znth j0 X 0) (Znth j0 Y 0) (Znth j0 Z' 0)) n T j H). Qed.

(* unfold the library list functions to vgen/vmap and peel one lane through `app` *)
Ltac lanes :=
  unfold rv_vle_u8_list, rv_vzext8_list, rv_vreinterpret, rv_vsub_vx_i32_list, rv_vmslt_vx_list, rv_vmul_vv_i32_list,
         rv_vmerge_vvm_list, rv_vfmv_v_f_list, rv_vfmerge_vfm_list, rv_vfcvt_f_x_list, rv_vfmul_vv_list, rv_vfmax_vf_list,
         rv_vfmin_vf_list, rv_vfadd_vf_list, rv_vnclip_32_16_list, rv_vmax_s16_list, rv_vnclipu_16_8_general_list,
         rv_vse_u8_list, rv_vmul_vx_i32_list, rv_vmv_v_x_u32_list;
  repeat first [ rewrite lane_vmap1 by lia | rewrite lane_vmap2 by lia | rewrite lane_vmap3 by lia | rewrite lane_vgen by lia ].

(* the nested list expression of the vprelu body (variable names as in the kernel; Ti = the arbitrary tails) *)
Definition vprelu_V (n zpa zpb K : Z) (pm nm minf maxf mag : fp32) (SA SB : list Z)
  (T1 T2 T3 T4 T5 T6 T7 T8 T9 T10 T11 T12 T13 T14 T15 T16 T17 T18 T19 T20 : list Z) : list Z :=
  let a32 := rv_vreinterpret (rv_vzext8_list n (rv_vle_u8_list n SA ++ T1) ++ T2) in
  let b32 := rv_vreinterpret (rv_vzext8_list n (rv_vle_u8_list n SB ++ T3) ++ T4) in
  let vas := rv_vsub_vx_i32_list n a32 zpa ++ T5 in
  let vbs := rv_vsub_vx_i32_list n b32 zpb ++ T6 in
  let cmp := rv_vmslt_vx_list n vas 0 ++ T7 in
  let prod := rv_vmul_vv_i32_list n vas vbs ++ T8 in
  let acc := rv_vmerge_vvm_list n vas prod cmp ++ T9 in
  let sc0 := rv_vfmv_v_f_list n (bits32 pm) ++ T10 in
  let sc := rv_vfmerge_vfm_list n sc0 (bits32 nm) cmp ++ T11 in
  let f0 := rv_vfcvt_f_x_list n acc ++ T12 in
  let f1 := rv_vfmul_vv_list n f0 sc ++ T13 in
  let f2 := rv_vfmax_vf_list n f1 (bits32 minf) ++ T14 in
  let f3 := rv_vfmin_vf_list n f2 (bits32 maxf) ++ T15 in
  let f4 := rv_vfadd_vf_list n f3 (bits32 mag) ++ T16 in
  let o32 := rv_vsub_vx_i32_list n (rv_vreinterpret f4) K ++ T17 in
  let i16 := rv_vnclip_32_16_list n o32 ++ T18 in
  let i16m := rv_vmax_s16_list n i16 0 ++ T19 in
  rv_vnclipu_16_8_general_list n (rv_vreinterpret i16m) 0 0 ++ T20.

Theorem vprelu_chunk : forall n zpa zpb zpo pm nm pmv nmv mn mx minf maxf mag SA SB
  T1 T2 T3 T4 T5 T6 T7 T8 T9 T10 T11 T12 T13 T14 T15 T16 T17 T18 T19 T20,
  0 <= n -> n <= Zlength SA -> n <= Zlength SB -> uint8_list SA -> uint8_list SB ->
  bits32 minf = clampb mn zpo -> bits32 maxf = clampb mx zpo -> bits32 mag = 1262485504 -> bits32 pmv = bits32 pm -> bits32 nmv = bits32 nm ->
  rv_vse_u8_list n (vprelu_V n zpa zpb (1262485504 - zpo) pmv nmv minf maxf mag SA SB T1 T2 T3 T4 T5 T6 T7 T8 T9 T10 T11 T12 T13 T14 T15 T16 T17 T18 T19 T20)
  = prelu_list zpa zpb zpo pm nm mn mx (sublist 0 n SA) (sublist 0 n SB).
Proof.
  intros n zpa zpb zpo pm nm pmv nmv mn mx minf maxf mag SA SB T1 T2 T3 T4 T5 T6 T7 T8 T9 T10 T11 T12 T13 T14 T15 T16 T17 T18 T19 T20
    Hn HA HB UA UB Hmin Hmax Hmag Hpm Hnm.
  apply prelu_list_ext.
  - rewrite !Zlength_sublist by lia. lia.
  - rewrite Zlength_sublist by lia. unfold rv_vse_u8_list. rewrite Zlength_vgen by lia. lia.
  - intros j Hj. rewrite Zlength_sublist in Hj by lia.
    rewrite !Znth_sublist by lia. rewrite !Z.add_0_r.
    unfold rv_vse_u8_list. rewrite Znth_vgen by lia.
    unfold vprelu_V. cbv zeta.
    assert (Ha : 0 <= Znth j SA 0 < 256).
    { pose proof (uint8_list_nth SA j UA ltac:(lia)). lia. }
    assert (Hb : 0 <= Znth j SB 0 < 256).
    { pose proof (uint8_list_nth SB j UB ltac:(lia)). lia. }
    lanes.
    rewrite Hmin, Hmax, Hmag, Hpm, Hnm.
    unfold prelu_elem, rv_lane_vprelu, rv_chain, rv_accg, rv_scale, rv_vb, rv_pack_u8.
    assert (E1 : u8 (Znth j SA 0) = Znth j SA 0) by (unfold u8; apply Z.mod_small; lia).
    assert (E2 : u8 (Znth j SB 0) = Znth j SB 0) by (unfold u8; apply Z.mod_small; lia).
    rewrite E1, E2.
    reflexivity.
Qed.

(* the same with the inputs read at offset k of the arrays A, B (bp = their length): lanes k .. k + n - 1 *)
Theorem vprelu_chunk_off : forall n k bp zpa zpb zpo pm nm pmv nmv mn mx minf maxf mag (A B : list Z)
  T1 T2 T3 T4 T5 T6 T7 T8 T9 T10 T11 T12 T13 T14 T15 T16 T17 T18 T19 T20,
  Zlength A = bp -> Zlength B = bp -> 0 <= k -> 0 <= n -> k + n <= bp -> uint8_list A -> uint8_list B ->
  bits32 minf = clampb mn zpo -> bits32 maxf = clampb mx zpo -> bits32 mag = 1262485504 -> bits32 pmv = bits32 pm -> bits32 nmv = bits32 nm ->
  rv_vse_u8_list n (vprelu_V n zpa zpb (1262485504 - zpo) pmv nmv minf maxf mag (sublist k bp A) (sublist k bp B)
                      T1 T2 T3 T4 T5 T6 T7 T8 T9 T10 T11 T12 T13 T14 T15 T16 T17 T18 T19 T20)
  = prelu_list zpa zpb zpo pm nm mn mx (sublist k (k + n) A) (sublist k (k + n) B).
Proof.
  intros n k bp zpa zpb zpo pm nm pmv nmv mn mx minf maxf mag A B T1 T2 T3 T4 T5 T6 T7 T8 T9 T10 T11 T12 T13 T14 T15 T16 T17 T18 T19 T20
    HA HB Hk Hn Hkn UA UB Hmin Hmax Hmag Hpm Hnm.
  assert (HLA : Zlength (sublist k bp A) = bp - k) by (rewrite Zlength_sublist by lia; lia).
  assert (HLB : Zlength (sublist k bp B) = bp - k) by (rewrite Zlength_sublist by lia; lia).
  rewrite (vprelu_chunk n zpa zpb zpo pm nm pmv nmv mn mx minf maxf mag (sublist k bp A) (sublist k bp B)
            T1 T2 T3 T4 T5 T6 T7 T8 T9 T10 T11 T12 T13 T14 T15 T16 T17 T18 T19 T20 Hn ltac:(lia) ltac:(lia)
            (uint8_sublist _ _ _ UA) (uint8_sublist _ _ _ UB) Hmin Hmax Hmag Hpm Hnm).
  rewrite (sublist_sublist_gen A k bp 0 n) by lia.
  rewrite (sublist_sublist_gen B k bp 0 n) by lia.
  replace (k + 0) with k by lia. reflexivity.
Qed.

(* ------------------------------------------------------------------ vpreluc: scalar slope, vmul.vx *)
Definition vpreluc_V (n zpa sl K : Z) (pm nm minf maxf mag : fp32) (SA : list Z)
  (T1 T2 T3 T4 T5 T6 T7 T8 T9 T10 T11 T12 T13 T14 T15 T16 T17 : list Z) : list Z :=
  let a32 := rv_vreinterpret (rv_vzext8_list n (rv_vle_u8_list n SA ++ T1) ++ T2) in
  let vas := rv_vsub_vx_i32_list n a32 zpa ++ T3 in
  let cmp := rv_vmslt_vx_list n vas 0 ++ T4 in
  let prod := rv_vmul_vx_i32_list n vas sl ++ T5 in
  let acc := rv_vmerge_vvm_list n vas prod cmp ++ T6 in
  let sc0 := rv_vfmv_v_f_list n (bits32 pm) ++ T7 in
  let sc := rv_vfmerge_vfm_list n sc0 (bits32 nm) cmp ++ T8 in
  let f0 := rv_vfcvt_f_x_list n acc ++ T9 in
  let f1 := rv_vfmul_vv_list n f0 sc ++ T10 in
  let f2 := rv_vfmax_vf_list n f1 (bits32 minf) ++ T11 in
  let f3 := rv_vfmin_vf_list n f2 (bits32 maxf) ++ T12 in
  let f4 := rv_vfadd_vf_list n f3 (bits32 mag) ++ T13 in
  let o32 := rv_vsub_vx_i32_list n (rv_vreinterpret f4) K ++ T14 in
  let i16 := rv_vnclip_32_16_list n o32 ++ T15 in
  let i16m := rv_vmax_s16_list n i16 0 ++ T16 in
  rv_vnclipu_16_8_general_list n (rv_vreinterpret i16m) 0 0 ++ T17.

Theorem vpreluc_chunk : forall n zpa sl zpo pm nm pmv nmv mn mx minf maxf mag SA
  T1 T2 T3 T4 T5 T6 T7 T8 T9 T10 T11 T12 T13 T14 T15 T16 T17,
  0 <= n -> n <= Zlength SA -> uint8_list SA ->
  bits32 minf = clampb mn zpo -> bits32 maxf = clampb mx zpo -> bits32 mag = 1262485504 -> bits32 pmv = bits32 pm -> bits32 nmv = bits32 nm ->
  rv_vse_u8_list n (vpreluc_V n zpa sl (1262485504 - zpo) pmv nmv minf maxf mag SA T1 T2 T3 T4 T5 T6 T7 T8 T9 T10 T11 T12 T13 T14 T15 T16 T17)
  = preluc_list zpa sl zpo pm nm mn mx (sublist 0 n SA).
Proof.
  intros n zpa sl zpo pm nm pmv nmv mn mx minf maxf mag SA T1 T2 T3 T4 T5 T6 T7 T8 T9 T10 T11 T12 T13 T14 T15 T16 T17
    Hn HA UA Hmin Hmax Hmag Hpm Hnm.
  apply preluc_list_ext.
  - unfold rv_vse_u8_list. rewrite Zlength_vgen by lia. rewrite Zlength_sublist by lia. lia.
  - intros j Hj. rewrite Zlength_sublist in Hj by lia.
    rewrite Znth_sublist by lia. rewrite Z.add_0_r.
    unfold rv_vse_u8_list. rewrite Znth_vgen by lia.
    unfold vpreluc_V. cbv zeta.
    assert (Ha : 0 <= Znth j SA 0 < 256).
    { pose proof (uint8_list_nth SA j UA ltac:(lia)). lia. }
    lanes.
    rewrite Hmin, Hmax, Hmag, Hpm, Hnm.
    unfold preluc_elem, rv_lane_vpreluc, rv_chain, rv_accg, rv_scale, rv_pack_u8.
    assert (E1 : u8 (Znth j SA 0) = Znth j SA 0) by (unfold u8; apply Z.mod_small; lia).
    rewrite E1.
    reflexivity.
Qed.

Theorem vpreluc_chunk_off : forall n k bp zpa sl zpo pm nm pmv nmv mn mx minf maxf mag (A : list Z)
  T1 T2 T3 T4 T5 T6 T7 T8 T9 T10 T11 T12 T13 T14 T15 T16 T17,
  Zlength A = bp -> 0 <= k -> 0 <= n -> k + n <= bp -> uint8_list A ->
  bits32 minf = clampb mn zpo -> bits32 maxf = clampb mx zpo -> bits32 mag = 1262485504 -> bits32 pmv = bits32 pm -> bits32 nmv = bits32 nm ->
  rv_vse_u8_list n (vpreluc_V n zpa sl (1262485504 - zpo) pmv nmv minf maxf mag (sublist k bp A) T1 T2 T3 T4 T5 T6 T7 T8 T9 T10 T11 T12 T13 T14 T15 T16 T17)
  = preluc_list zpa sl zpo pm nm mn mx (sublist k (k + n) A).
Proof.
  intros n k bp zpa sl zpo pm nm pmv nmv mn mx minf maxf mag A T1 T2 T3 T4 T5 T6 T7 T8 T9 T10 T11 T12 T13 T14 T15 T16 T17
    HA Hk Hn Hkn UA Hmin Hmax Hmag Hpm Hnm.
  rewrite (vpreluc_chunk n zpa sl zpo pm nm pmv nmv mn mx minf maxf mag (sublist k bp A)
            T1 T2 T3 T4 T5 T6 T7 T8 T9 T10 T11 T12 T13 T14 T15 T16 T17 Hn
            ltac:(rewrite Zlength_sublist by lia; lia) (uint8_sublist _ _ _ UA) Hmin Hmax Hmag Hpm Hnm).
  rewrite (sublist_sublist_gen A k bp 0 n) by lia.
  replace (k + 0) with k by lia. reflexivity.
Qed.

(* ------------------------------------------------------------------ vrpreluc: compare/select on the broadcast slope *)
Definition vrpreluc_V (n zpa sl K : Z) (rpm nm minf maxf mag : fp32) (SA : list Z)
  (T1 T2 T3 T4 T5 T6 T7 T8 T9 T10 T11 T12 T13 T14 T15 T16 T17 T18 : list Z) : list Z :=
  let a32 := rv_vreinterpret (rv_vzext8_list n (rv_vle_u8_list n SA ++ T1) ++ T2) in
  let vas := rv_vsub_vx_i32_list n a32 zpa ++ T3 in
  let vsl := rv_vmv_v_x_u32_list n sl ++ T4 in
  let cmp := rv_vmslt_vx_list n vsl 0 ++ T5 in
  let prod := rv_vmul_vx_i32_list n vas sl ++ T6 in
  let acc := rv_vmerge_vvm_list n vsl prod cmp ++ T7 in
  let sc0 := rv_vfmv_v_f_list n (bits32 rpm) ++ T8 in
  let sc := rv_vfmerge_vfm_list n sc0 (bits32 nm) cmp ++ T9 in
  let f0 := rv_vfcvt_f_x_list n acc ++ T10 in
  let f1 := rv_vfmul_vv_list n f0 sc ++ T11 in
  let f2 := rv_vfmax_vf_list n f1 (bits32 minf) ++ T12 in
  let f3 := rv_vfmin_vf_list n f2 (bits32 maxf) ++ T13 in
  let f4 := rv_vfadd_vf_list n f3 (bits32 mag) ++ T14 in
  let o32 := rv_vsub_vx_i32_list n (rv_vreinterpret f4) K ++ T15 in
  let i16 := rv_vnclip_32_16_list n o32 ++ T16 in
  let i16m := rv_vmax_s16_list n i16 0 ++ T17 in
  rv_vnclipu_16_8_general_list n (rv_vreinterpret i16m) 0 0 ++ T18.

Theorem vrpreluc_chunk : forall n zpa sl zpo rpm nm pmv nmv mn mx minf maxf mag SA
  T1 T2 T3 T4 T5 T6 T7 T8 T9 T10 T11 T12 T13 T14 T15 T16 T17 T18,
  0 <= n -> n <= Zlength SA -> uint8_list SA ->
  bits32 minf = clampb mn zpo -> bits32 maxf = clampb mx zpo -> bits32 mag = 1262485504 -> bits32 pmv = bits32 rpm -> bits32 nmv = bits32 nm ->
  rv_vse_u8_list n (vrpreluc_V n zpa sl (1262485504 - zpo) pmv nmv minf maxf mag SA T1 T2 T3 T4 T5 T6 T7 T8 T9 T10 T11 T12 T13 T14 T15 T16 T17 T18)
  = rpreluc_list zpa sl zpo rpm nm mn mx (sublist 0 n SA).
Proof.
  intros n zpa sl zpo rpm nm pmv nmv mn mx minf maxf mag SA T1 T2 T3 T4 T5 T6 T7 T8 T9 T10 T11 T12 T13 T14 T15 T16 T17 T18
    Hn HA UA Hmin Hmax Hmag Hpm Hnm.
  apply rpreluc_list_ext.
  - unfold rv_vse_u8_list. rewrite Zlength_vgen by lia. rewrite Zlength_sublist by lia. lia.
  - intros j Hj. rewrite Zlength_sublist in Hj by lia.
    rewrite Znth_sublist by lia. rewrite Z.add_0_r.
    unfold rv_vse_u8_list. rewrite Znth_vgen by lia.
    unfold vrpreluc_V. cbv zeta.
    assert (Ha : 0 <= Znth j SA 0 < 256).
    { pose proof (uint8_list_nth SA j UA ltac:(lia)). lia. }
    lanes.
    rewrite Hmin, Hmax, Hmag, Hpm, Hnm.
    unfold rpreluc_elem, rv_lane_vrpreluc, rv_chain, rv_accr, rv_scaler, rv_pack_u8.
    assert (E1 : u8 (Znth j SA 0) = Znth j SA 0) by (unfold u8; apply Z.mod_small; lia).
    rewrite E1.
    reflexivity.
Qed.

Theorem vrpreluc_chunk_off : forall n k bp zpa sl zpo rpm nm pmv nmv mn mx minf maxf mag (A : list Z)
  T1 T2 T3 T4 T5 T6 T7 T8 T9 T10 T11 T12 T13 T14 T15 T16 T17 T18,
  Zlength A = bp -> 0 <= k -> 0 <= n -> k + n <= bp -> uint8_list A ->
  bits32 minf = clampb mn zpo -> bits32 maxf = clampb mx zpo -> bits32 mag = 1262485504 -> bits32 pmv = bits32 rpm -> bits32 nmv = bits32 nm ->
  rv_vse_u8_list n (vrpreluc_V n zpa sl (1262485504 - zpo) pmv nmv minf maxf mag (sublist k bp A) T1 T2 T3 T4 T5 T6 T7 T8 T9 T10 T11 T12 T13 T14 T15 T16 T17 T18)
  = rpreluc_list zpa sl zpo rpm nm mn mx (sublist k (k + n) A).
Proof.
  intros n k bp zpa sl zpo rpm nm pmv nmv mn mx minf maxf mag A T1 T2 T3 T4 T5 T6 T7 T8 T9 T10 T11 T12 T13 T14 T15 T16 T17 T18
    HA Hk Hn Hkn UA Hmin Hmax Hmag Hpm Hnm.
  rewrite (vrpreluc_chunk n zpa sl zpo rpm nm pmv nmv mn mx minf maxf mag (sublist k bp A)
            T1 T2 T3 T4 T5 T6 T7 T8 T9 T10 T11 T12 T13 T14 T15 T16 T17 T18 Hn
            ltac:(rewrite Zlength_sublist by lia; lia) (uint8_sublist _ _ _ UA) Hmin Hmax Hmag Hpm Hnm).
  rewrite (sublist_sublist_gen A k bp 0 n) by lia.
  replace (k + 0) with k by lia. reflexivity.
Qed.
