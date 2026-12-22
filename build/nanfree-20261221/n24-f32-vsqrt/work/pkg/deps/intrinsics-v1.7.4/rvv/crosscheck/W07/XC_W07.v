(* Cross-check W07 (qs8-vprelu, RVV side) <-> unified library lib/rvv/RvvModel.v.
   Package (verbatim copies under pkg/, logical name PreluSpec): contracts/rvv/RvvLanes.v (lane_*, *_rel, vse8_res, vsetvl_rel) and
   proof/bridge/PreluCore.v (rvv_fmax, rvv_fmin, wrap32, sat8, sat16).
   Correspondence of representations:
     package lanes are SIGNED Z (i8 -128..127, i16, i32; float32 = signed 32-bit pattern, lane_of_f x = wrap32 (bits32 x));
     library cells are UNSIGNED (u8/u16/u32).  Cell map: c32 = u32 (signed i32 / float lane -> cell), c16 = u16, c8 = u8.
     package relation  X_rel n A.. R  (lanes j < n of R equal lane_X (A j ..), the tail of R is unconstrained)
     <->  library  Znth j (rv_X_list n (map c A) ..) 0 = c (Znth j R 0)   for 0 <= j < n.
   Float scalars: package fp32 x <-> library bits32 x. *)
From Coq Require Import ZArith Bool Lia List.
From AUXLib Require Import ListLib.
From Flocq Require Import IEEE754.Bits IEEE754.Binary.
From SimpleC.SL Require Import FloatLib.
Require PreluSpec.PreluCore PreluSpec.RvvLanes.
From VektoRvv Require Import RvvModel RvvNan.
Require Import XCB_Common.
Require Import XCB_FpOfZ.
Import ListNotations.
Local Open Scope Z_scope.

Module PR := PreluSpec.PreluCore.
Module PL := PreluSpec.RvvLanes.

(* ------------------------------------------------------------------ arithmetic helpers *)
Lemma xc_W07_u32_wrap32 : forall z, u32 (PR.wrap32 z) = u32 z.
Proof.
  intros z. unfold u32, PR.wrap32. change (2 ^ 31) with 2147483648. change (2 ^ 32) with 4294967296.
  pose proof (Z.div_mod (z + 2147483648) 4294967296 ltac:(lia)) as D.
  assert (H : (z + 2147483648) mod 4294967296 - 2147483648 = z + (- ((z + 2147483648) / 4294967296)) * 4294967296) by lia.
  rewrite H. rewrite Z.mod_add by lia. reflexivity.
Qed.

Lemma xc_W07_wrap32_range : forall z, -2147483648 <= PR.wrap32 z < 2147483648.
Proof.
  intros z. unfold PR.wrap32. change (2 ^ 31) with 2147483648. change (2 ^ 32) with 4294967296.
  pose proof (Z.mod_pos_bound (z + 2147483648) 4294967296 ltac:(lia)). lia.
Qed.

Lemma xc_W07_u32_small : forall z, 0 <= z < 4294967296 -> u32 z = z.
Proof. intros z H. unfold u32. apply Z.mod_small. exact H. Qed.

Lemma xc_W07_s32_u32 : forall a, -2147483648 <= a < 2147483648 -> s32 (u32 a) = a.
Proof.
  intros a H. unfold s32, u32. rewrite Z.mod_mod by lia.
  destruct (Z_lt_dec a 0).
  - assert (E : a mod 4294967296 = a + 4294967296).
    { rewrite <- (Z.mod_add a 1 4294967296) by lia. apply Z.mod_small. lia. }
    rewrite E. destruct (a + 4294967296 <? 2147483648) eqn:C; [apply Z.ltb_lt in C; lia | lia].
  - rewrite Z.mod_small by lia. destruct (a <? 2147483648) eqn:C; [reflexivity | apply Z.ltb_ge in C; lia].
Qed.

Lemma xc_W07_s16_u16 : forall a, -32768 <= a < 32768 -> s16 (u16 a) = a.
Proof.
  intros a H. unfold s16, u16. rewrite Z.mod_mod by lia.
  destruct (Z_lt_dec a 0).
  - assert (E : a mod 65536 = a + 65536).
    { rewrite <- (Z.mod_add a 1 65536) by lia. apply Z.mod_small. lia. }
    rewrite E. destruct (a + 65536 <? 32768) eqn:C; [apply Z.ltb_lt in C; lia | lia].
  - rewrite Z.mod_small by lia. destruct (a <? 32768) eqn:C; [reflexivity | apply Z.ltb_ge in C; lia].
Qed.

Lemma xc_W07_s8_u8 : forall a, -128 <= a < 128 -> s8 (u8 a) = a.
Proof.
  intros a H. unfold s8, u8. rewrite Z.mod_mod by lia.
  destruct (Z_lt_dec a 0).
  - assert (E : a mod 256 = a + 256).
    { rewrite <- (Z.mod_add a 1 256) by lia. apply Z.mod_small. lia. }
    rewrite E. destruct (a + 256 <? 128) eqn:C; [apply Z.ltb_lt in C; lia | lia].
  - rewrite Z.mod_small by lia. destruct (a <? 128) eqn:C; [reflexivity | apply Z.ltb_ge in C; lia].
Qed.

(* pointwise access of the library's list functions on mapped lists *)
Lemma xc_W07_Znth_map0 : forall (f : Z -> Z), f 0 = 0 -> forall j l, Znth j (map f l) 0 = f (Znth j l 0).
Proof. intros f Hf j l. pose proof (xc_Znth_map f j l) as H. rewrite Hf in H. exact H. Qed.

Lemma xc_W07_vmap1_Znth : forall (cell f : Z -> Z) n A j, cell 0 = 0 -> 0 <= j < n ->
  Znth j (vmap1 f n (map cell A)) 0 = f (cell (Znth j A 0)).
Proof.
  intros cell f n A j Hc Hj. unfold vmap1. rewrite Znth_vgen by lia. rewrite (xc_W07_Znth_map0 cell Hc). reflexivity.
Qed.
Lemma xc_W07_vmap2_Znth : forall (cell f : Z -> Z -> Z) n A B j, 0 <= j < n ->
  forall (c : Z -> Z), c 0 = 0 ->
  Znth j (vmap2 f n (map c A) (map c B)) 0 = f (c (Znth j A 0)) (c (Znth j B 0)).
Proof.
  intros cell f n A B j Hj c Hc. unfold vmap2. rewrite Znth_vgen by lia.
  rewrite (xc_W07_Znth_map0 c Hc), (xc_W07_Znth_map0 c Hc). reflexivity.
Qed.

(* ------------------------------------------------------------------ f_of_lane / lane_of_f *)
Lemma xc_W07_f_of_lane : forall z, PL.f_of_lane z = of32 (u32 z).
Proof. intros z. reflexivity. Qed.
Lemma xc_W07_lane_of_f : forall x, u32 (PL.lane_of_f x) = bits32 x.
Proof.
  intros x. unfold PL.lane_of_f. rewrite xc_W07_u32_wrap32. apply xc_W07_u32_small. apply bits32_range.
Qed.
Lemma xc_W07_lane_of_f_range : forall x, -2147483648 <= PL.lane_of_f x < 2147483648.
Proof. intros x. unfold PL.lane_of_f. apply xc_W07_wrap32_range. Qed.
Lemma xc_W07_bits_f_of_lane : forall z, bits32 (PL.f_of_lane z) = u32 z.
Proof. intros z. rewrite xc_W07_f_of_lane. apply bits32_of32. apply u32_range. Qed.

(* ------------------------------------------------------------------ integer relations *)
Lemma xc_W07_vsext_rel : forall n A R, 0 <= n -> (forall j, 0 <= j < n -> -128 <= Znth j A 0 < 128) -> PL.vsext_rel n A R ->
  forall j, 0 <= j < n -> Znth j (rv_vsext_vf4_list n (map u8 A)) 0 = u32 (Znth j R 0).
Proof.
  intros n A R Hn Hr H j Hj. unfold rv_vsext_vf4_list. rewrite xc_W07_vmap1_Znth by (try reflexivity; lia).
  rewrite (H j Hj). unfold PL.lane_vsext, rv_sext8_32. rewrite xc_W07_s8_u8 by (apply Hr; exact Hj). reflexivity.
Qed.

Lemma xc_W07_vsub_rel : forall n A x R, 0 <= n -> PL.vsub_rel n A x R ->
  forall j, 0 <= j < n -> Znth j (rv_vsub_vx_i32_list n (map u32 A) x) 0 = u32 (Znth j R 0).
Proof.
  intros n A x R Hn H j Hj. unfold rv_vsub_vx_i32_list. rewrite xc_W07_vmap1_Znth by (try reflexivity; lia).
  rewrite (H j Hj). unfold PL.lane_vsub, rv_sub32. rewrite xc_W07_u32_wrap32. unfold u32. apply Zminus_mod_idemp_l.
Qed.

Lemma xc_W07_vmul_rel : forall n A B R, 0 <= n -> PL.vmul_rel n A B R ->
  forall j, 0 <= j < n -> Znth j (rv_vmul_vv_i32_list n (map u32 A) (map u32 B)) 0 = u32 (Znth j R 0).
Proof.
  intros n A B R Hn H j Hj. unfold rv_vmul_vv_i32_list.
  rewrite (xc_W07_vmap2_Znth (fun a b => a) rv_mul32 n A B j Hj u32) by reflexivity.
  rewrite (H j Hj). unfold PL.lane_vmul, rv_mul32. rewrite xc_W07_u32_wrap32. unfold u32.
  rewrite Z.mul_mod_idemp_l by lia. rewrite Z.mul_mod_idemp_r by lia. reflexivity.
Qed.

Lemma xc_W07_vmslt_rel : forall n A x R, 0 <= n -> -2147483648 <= x < 2147483648 ->
  (forall j, 0 <= j < n -> -2147483648 <= Znth j A 0 < 2147483648) -> PL.vmslt_rel n A x R ->
  forall j, 0 <= j < n -> Znth j (rv_vmslt_vx_list n (map u32 A) x) 0 = Znth j R 0.
Proof.
  intros n A x R Hn Hx Hr H j Hj. unfold rv_vmslt_vx_list. rewrite xc_W07_vmap1_Znth by (try reflexivity; lia).
  rewrite (H j Hj). unfold PL.lane_vmslt, rv_slt32. rewrite xc_W07_s32_u32 by (apply Hr; exact Hj).
  assert (Hs : s32 x = x).
  { rewrite <- (xc_W07_s32_u32 x Hx) at 2. unfold s32, u32. rewrite Z.mod_mod by lia. reflexivity. }
  rewrite Hs. unfold b2z. destruct (Znth j A 0 <? x); reflexivity.
Qed.

Lemma xc_W07_vmerge_rel : forall n A0 A1 M R, 0 <= n -> PL.vmerge_rel n A0 A1 M R ->
  forall j, 0 <= j < n -> Znth j (rv_vmerge_vvm_list n (map u32 A0) (map u32 A1) M) 0 = u32 (Znth j R 0).
Proof.
  intros n A0 A1 M R Hn H j Hj. unfold rv_vmerge_vvm_list, vmap3. rewrite Znth_vgen by lia.
  rewrite !(xc_W07_Znth_map0 u32) by reflexivity. rewrite (H j Hj). unfold PL.lane_vmerge.
  destruct (Znth j M 0 =? 0); reflexivity.
Qed.

Lemma xc_W07_vfmv_rel : forall n x R, 0 <= n -> PL.vfmv_rel n x R ->
  forall j, 0 <= j < n -> Znth j (rv_vfmv_v_f_list n (bits32 x)) 0 = u32 (Znth j R 0).
Proof.
  intros n x R Hn H j Hj. unfold rv_vfmv_v_f_list. rewrite Znth_vgen by lia. rewrite (H j Hj).
  unfold PL.lane_vfmv. rewrite xc_W07_lane_of_f. reflexivity.
Qed.

Lemma xc_W07_vfmerge_rel : forall n A0 x M R, 0 <= n -> PL.vfmerge_rel n A0 x M R ->
  forall j, 0 <= j < n -> Znth j (rv_vfmerge_vfm_list n (map u32 A0) (bits32 x) M) 0 = u32 (Znth j R 0).
Proof.
  intros n A0 x M R Hn H j Hj. unfold rv_vfmerge_vfm_list, vmap2. rewrite Znth_vgen by lia.
  rewrite (xc_W07_Znth_map0 u32) by reflexivity. rewrite (H j Hj). unfold PL.lane_vfmerge.
  destruct (Znth j M 0 =? 0).
  - reflexivity.
  - symmetry. apply xc_W07_lane_of_f.
Qed.

Lemma xc_W07_vnclip16_rel : forall n A R, 0 <= n -> (forall j, 0 <= j < n -> -2147483648 <= Znth j A 0 < 2147483648) ->
  PL.vnclip16_rel n A R -> forall j, 0 <= j < n -> Znth j (rv_vnclip_32_16_list n (map u32 A)) 0 = u16 (Znth j R 0).
Proof.
  intros n A R Hn Hr H j Hj. unfold rv_vnclip_32_16_list. rewrite xc_W07_vmap1_Znth by (try reflexivity; lia).
  rewrite (H j Hj). unfold PL.lane_vnclip16, PR.sat16, PR.clampZ, rv_nclip32_16, clampZ.
  rewrite xc_W07_s32_u32 by (apply Hr; exact Hj). reflexivity.
Qed.
Lemma xc_W07_vnclip8_rel : forall n A R, 0 <= n -> (forall j, 0 <= j < n -> -32768 <= Znth j A 0 < 32768) ->
  PL.vnclip8_rel n A R -> forall j, 0 <= j < n -> Znth j (rv_vnclip_16_8_list n (map u16 A)) 0 = u8 (Znth j R 0).
Proof.
  intros n A R Hn Hr H j Hj. unfold rv_vnclip_16_8_list. rewrite xc_W07_vmap1_Znth by (try reflexivity; lia).
  rewrite (H j Hj). unfold PL.lane_vnclip8, PR.sat8, PR.clampZ, rv_nclip16_8, clampZ.
  rewrite xc_W07_s16_u16 by (apply Hr; exact Hj). reflexivity.
Qed.

(* vle8 / vse8: memory int8 (CharArray, signed) <-> register cells u8 *)
Lemma xc_W07_vle8_rel : forall n A R, 0 <= n -> PL.vle8_rel n A R ->
  forall j, 0 <= j < n -> Znth j (rv_vle_s8_list n A) 0 = u8 (Znth j R 0).
Proof.
  intros n A R Hn H j Hj. unfold rv_vle_s8_list. rewrite Znth_vgen by lia. rewrite (H j Hj). reflexivity.
Qed.

Lemma xc_W07_vse8_res : forall n m V W, 0 <= n -> n <= Zlength V ->
  (forall j, 0 <= j < n -> -128 <= Znth j V 0 < 128) ->
  PL.vse8_res n m V W = rv_vse_s8_list n (map u8 V) ++ sublist n m W.
Proof.
  intros n m V W Hn HV Hr. unfold PL.vse8_res. f_equal.
  assert (L1 : Zlength (rv_vse_s8_list n (map u8 V)) = n) by (apply Zlength_vse_s8; exact Hn).
  assert (L2 : Zlength (sublist 0 n V) = n) by (apply Zlength_sublist0; lia).
  apply (nth_ext _ _ 0 0).
  - rewrite Zlength_correct in L1, L2. lia.
  - intros i Hi. assert (Hi' : 0 <= Z.of_nat i < n).
    { rewrite Zlength_correct in L1, L2. lia. }
    assert (E : forall l : list Z, nth i l 0 = Znth (Z.of_nat i) l 0) by (intros l; unfold Znth; rewrite Nat2Z.id; reflexivity).
    rewrite (E (sublist 0 n V)), (E (rv_vse_s8_list n (map u8 V))).
    rewrite Znth_sublist0 by lia. unfold rv_vse_s8_list. rewrite Znth_vgen by lia.
    rewrite (xc_W07_Znth_map0 u8) by reflexivity. symmetry. apply xc_W07_s8_u8. apply Hr. lia.
Qed.

(* ------------------------------------------------------------------ vsetvl *)
Lemma xc_W07_vsetvl_rel : forall N avl vl, PL.vsetvl_rel N avl vl <-> vsetvl_rel N avl vl.
Proof. intros. split; intro H; exact H. Qed.
Lemma xc_W07_vsetvl_of_vsl : forall N vf a, vsl_ok N vf -> 0 < a -> PL.vsetvl_rel N a (vsl_app vf a).
Proof. intros N vf a H Ha. exact (vsetvl_rel_of_vsl N vf a H Ha). Qed.

(* ------------------------------------------------------------------ float lane functions *)
Lemma xc_W07_lane_vfmul : forall a b, nan_eqv (u32 (PL.lane_vfmul a b)) (rv_fmul (u32 a) (u32 b)).
Proof.
  intros a b. unfold PL.lane_vfmul. rewrite xc_W07_lane_of_f.
  pose proof (fp32_mul_nan_eqv (PL.f_of_lane a) (PL.f_of_lane b)) as H. rewrite !xc_W07_bits_f_of_lane in H. exact H.
Qed.
Lemma xc_W07_lane_vfadd : forall a x, nan_eqv (u32 (PL.lane_vfadd a x)) (rv_fadd (u32 a) (bits32 x)).
Proof.
  intros a x. unfold PL.lane_vfadd. rewrite xc_W07_lane_of_f.
  pose proof (fp32_add_nan_eqv (PL.f_of_lane a) x) as H. rewrite xc_W07_bits_f_of_lane in H. exact H.
Qed.
Lemma xc_W07_lane_vfmul_exact_unless_nan : forall a b, isnan32 (rv_fmul (u32 a) (u32 b)) = false ->
  u32 (PL.lane_vfmul a b) = rv_fmul (u32 a) (u32 b).
Proof. intros a b H. destruct (xc_W07_lane_vfmul a b) as [E|[H1 H2]]; [exact E|congruence]. Qed.
Lemma xc_W07_lane_vfadd_exact_unless_nan : forall a x, isnan32 (rv_fadd (u32 a) (bits32 x)) = false ->
  u32 (PL.lane_vfadd a x) = rv_fadd (u32 a) (bits32 x).
Proof. intros a x H. destruct (xc_W07_lane_vfadd a x) as [E|[H1 H2]]; [exact E|congruence]. Qed.

(* concrete disagreements (A1): Inf * 0 and Inf + (-Inf) *)
Example xc_W07_vfmul_counterexample :
  PL.lane_vfmul 2139095040 0 = 2139095041 /\ rv_fmul 2139095040 0 = 2143289344.
Proof. split; vm_compute; reflexivity. Qed.
Example xc_W07_vfadd_counterexample :
  PL.lane_vfadd 2139095040 (of32 4286578688) = 2139095041 /\ rv_fadd 2139095040 (bits32 (of32 4286578688)) = 2143289344.
Proof. split; vm_compute; reflexivity. Qed.

Lemma xc_W07_zero_sign : forall s, sign32 (bits32 (Binary.B754_zero 24 128 s)) = s.
Proof. intros [|]; vm_compute; reflexivity. Qed.

Lemma xc_W07_bits_nan_pkg : isnan32 (bits32 fp32_nan) = true.
Proof. vm_compute. reflexivity. Qed.

(* PreluCore.rvv_fmax / rvv_fmin versus the library (hardware) functions:
   identical bit patterns except both-NaN (package fp32_nan 0x7f800001, hardware 0x7fc00000) *)
Lemma xc_W07_rvv_fmax : forall a b, nan_eqv (bits32 (PR.rvv_fmax a b)) (rv_fmax (bits32 a) (bits32 b)).
Proof.
  intros a b. unfold PR.rvv_fmax, rv_fmax, PR.fp_is_nan.
  rewrite !xc_isnan32_bits.
  destruct (Binary.is_nan 24 128 a) eqn:Na; destruct (Binary.is_nan 24 128 b) eqn:Nb.
  - right. split; [apply xc_W07_bits_nan_pkg | reflexivity].
  - left. reflexivity.
  - left. reflexivity.
  - rewrite !of32_bits32.
    destruct (PR.cmp_some a b) as [c Hc]; [unfold PR.fp_is_nan; exact Na | unfold PR.fp_is_nan; exact Nb|].
    assert (Hc2 := Hc). unfold fp32_compare in Hc2. rewrite Hc2. rewrite Hc.
    destruct c.
    + (* Eq *)
      destruct (PR.cmp_eq_cases a b Hc) as [E|[Za Zb]].
      * subst b. left. destruct (sign32 (bits32 a)); destruct a as [s|s|s pl H|s m e H]; destruct s; reflexivity.
      * destruct a as [sa|sa|sa pa Pa|sa ma ea Ha]; try discriminate Za.
        destruct b as [sb|sb|sb pb Pb|sb mb eb Hb]; try discriminate Zb.
        rewrite xc_W07_zero_sign. destruct sa; left; reflexivity.
    + left. reflexivity.
    + left. reflexivity.
Qed.

Lemma xc_W07_rvv_fmin : forall a b, nan_eqv (bits32 (PR.rvv_fmin a b)) (rv_fmin (bits32 a) (bits32 b)).
Proof.
  intros a b. unfold PR.rvv_fmin, rv_fmin, PR.fp_is_nan.
  rewrite !xc_isnan32_bits.
  destruct (Binary.is_nan 24 128 a) eqn:Na; destruct (Binary.is_nan 24 128 b) eqn:Nb.
  - right. split; [apply xc_W07_bits_nan_pkg | reflexivity].
  - left. reflexivity.
  - left. reflexivity.
  - rewrite !of32_bits32.
    destruct (PR.cmp_some a b) as [c Hc]; [unfold PR.fp_is_nan; exact Na | unfold PR.fp_is_nan; exact Nb|].
    assert (Hc2 := Hc). unfold fp32_compare in Hc2. rewrite Hc2. rewrite Hc.
    destruct c.
    + destruct (PR.cmp_eq_cases a b Hc) as [E|[Za Zb]].
      * subst b. left. destruct (sign32 (bits32 a)); destruct a as [s|s|s pl H|s m e H]; destruct s; reflexivity.
      * destruct a as [sa|sa|sa pa Pa|sa ma ea Ha]; try discriminate Za.
        destruct b as [sb|sb|sb pb Pb|sb mb eb Hb]; try discriminate Zb.
        rewrite xc_W07_zero_sign. destruct sa; left; reflexivity.
    + left. reflexivity.
    + left. reflexivity.
Qed.

Lemma xc_W07_lane_vfmax : forall a x, nan_eqv (u32 (PL.lane_vfmax a x)) (rv_fmax (u32 a) (bits32 x)).
Proof.
  intros a x. unfold PL.lane_vfmax. rewrite xc_W07_lane_of_f.
  pose proof (xc_W07_rvv_fmax (PL.f_of_lane a) x) as H. rewrite xc_W07_bits_f_of_lane in H. exact H.
Qed.
Lemma xc_W07_lane_vfmin : forall a x, nan_eqv (u32 (PL.lane_vfmin a x)) (rv_fmin (u32 a) (bits32 x)).
Proof.
  intros a x. unfold PL.lane_vfmin. rewrite xc_W07_lane_of_f.
  pose proof (xc_W07_rvv_fmin (PL.f_of_lane a) x) as H. rewrite xc_W07_bits_f_of_lane in H. exact H.
Qed.

(* vfcvt.f.x.v *)
Lemma xc_W07_lane_vfcvt : forall a, -2147483648 <= a < 2147483648 -> u32 (PL.lane_vfcvt a) = rv_fcvt_f_x (u32 a).
Proof.
  intros a Ha. unfold PL.lane_vfcvt. rewrite xc_W07_lane_of_f. unfold rv_fcvt_f_x. rewrite xc_W07_s32_u32 by exact Ha.
  rewrite <- (xc_fp32_of_Z_normalize a) by lia. reflexivity.
Qed.

(* the relations of the float operations, in the library's pointwise form (NaN payload up to nan_eqv) *)
Lemma xc_W07_vfmul_rel : forall n A B R, 0 <= n -> PL.vfmul_rel n A B R ->
  forall j, 0 <= j < n -> nan_eqv (Znth j (rv_vfmul_vv_list n (map u32 A) (map u32 B)) 0) (u32 (Znth j R 0)).
Proof.
  intros n A B R Hn H j Hj. unfold rv_vfmul_vv_list.
  rewrite (xc_W07_vmap2_Znth (fun a b => a) rv_fmul n A B j Hj u32) by reflexivity.
  rewrite (H j Hj). apply nan_eqv_sym. apply xc_W07_lane_vfmul.
Qed.
Lemma xc_W07_vfadd_rel : forall n A x R, 0 <= n -> PL.vfadd_rel n A x R ->
  forall j, 0 <= j < n -> nan_eqv (Znth j (rv_vfadd_vf_list n (map u32 A) (bits32 x)) 0) (u32 (Znth j R 0)).
Proof.
  intros n A x R Hn H j Hj. unfold rv_vfadd_vf_list. rewrite xc_W07_vmap1_Znth by (try reflexivity; lia).
  rewrite (H j Hj). apply nan_eqv_sym. apply xc_W07_lane_vfadd.
Qed.
Lemma xc_W07_vfmax_rel : forall n A x R, 0 <= n -> PL.vfmax_rel n A x R ->
  forall j, 0 <= j < n -> nan_eqv (Znth j (rv_vfmax_vf_list n (map u32 A) (bits32 x)) 0) (u32 (Znth j R 0)).
Proof.
  intros n A x R Hn H j Hj. unfold rv_vfmax_vf_list. rewrite xc_W07_vmap1_Znth by (try reflexivity; lia).
  rewrite (H j Hj). apply nan_eqv_sym. apply xc_W07_lane_vfmax.
Qed.
Lemma xc_W07_vfmin_rel : forall n A x R, 0 <= n -> PL.vfmin_rel n A x R ->
  forall j, 0 <= j < n -> nan_eqv (Znth j (rv_vfmin_vf_list n (map u32 A) (bits32 x)) 0) (u32 (Znth j R 0)).
Proof.
  intros n A x R Hn H j Hj. unfold rv_vfmin_vf_list. rewrite xc_W07_vmap1_Znth by (try reflexivity; lia).
  rewrite (H j Hj). apply nan_eqv_sym. apply xc_W07_lane_vfmin.
Qed.
Lemma xc_W07_vfcvt_rel : forall n A R, 0 <= n -> (forall j, 0 <= j < n -> -2147483648 <= Znth j A 0 < 2147483648) ->
  PL.vfcvt_rel n A R -> forall j, 0 <= j < n -> Znth j (rv_vfcvt_f_x_list n (map u32 A)) 0 = u32 (Znth j R 0).
Proof.
  intros n A R Hn Hr H j Hj. unfold rv_vfcvt_f_x_list. rewrite xc_W07_vmap1_Znth by (try reflexivity; lia).
  rewrite (H j Hj). symmetry. apply xc_W07_lane_vfcvt. apply Hr. exact Hj.
Qed.

(* ------------------------------------------------------------------ NaN payload independence of the clamp stage *)
Lemma xc_nan_W07_fmax_nan_operand : forall a b, Binary.is_nan 24 128 a = true -> Binary.is_nan 24 128 b = false ->
  PR.rvv_fmax a b = b.
Proof. intros a b Ha Hb. unfold PR.rvv_fmax, PR.fp_is_nan. rewrite Ha, Hb. reflexivity. Qed.
Lemma xc_nan_W07_fmin_nan_operand : forall a b, Binary.is_nan 24 128 a = true -> Binary.is_nan 24 128 b = false ->
  PR.rvv_fmin a b = b.
Proof. intros a b Ha Hb. unfold PR.rvv_fmin, PR.fp_is_nan. rewrite Ha, Hb. reflexivity. Qed.

(* lanes of the kernel up to the clamp: vfmin( vfmax( vfcvt(acc) * scale, minb ), maxb ), non-NaN bounds.  Package and library give the
   SAME bit pattern for every input (so the later vfadd/reinterpret/vsub stages see identical operands). *)
Definition w07_pkg_clamp (acc scale : Z) (minb maxb : fp32) : Z :=
  PL.lane_vfmin (PL.lane_vfmax (PL.lane_vfmul (PL.lane_vfcvt acc) scale) minb) maxb.
Definition w07_lib_clamp (acc scale : Z) (minb maxb : Z) : Z :=
  rv_fmin (rv_fmax (rv_fmul (rv_fcvt_f_x acc) scale) minb) maxb.

Lemma xc_nan_W07_clamp : forall acc scale minb maxb,
  -2147483648 <= acc < 2147483648 -> -2147483648 <= scale < 2147483648 ->
  isnan32 (bits32 minb) = false -> isnan32 (bits32 maxb) = false ->
  u32 (w07_pkg_clamp acc (PL.lane_of_f (of32 (u32 scale))) minb maxb) = w07_lib_clamp (u32 acc) (u32 scale) (bits32 minb) (bits32 maxb).
Proof.
  intros acc scale minb maxb Hacc Hsc Hmin Hmax. unfold w07_pkg_clamp, w07_lib_clamp.
  set (c := PL.lane_vfcvt acc). set (m := PL.lane_vfmul c (PL.lane_of_f (of32 (u32 scale)))).
  assert (Hc : u32 c = rv_fcvt_f_x (u32 acc)) by (apply xc_W07_lane_vfcvt; exact Hacc).
  assert (Hs : u32 (PL.lane_of_f (of32 (u32 scale))) = u32 scale).
  { rewrite xc_W07_lane_of_f. apply bits32_of32. apply u32_range. }
  assert (Hm : nan_eqv (u32 m) (rv_fmul (rv_fcvt_f_x (u32 acc)) (u32 scale))).
  { unfold m. pose proof (xc_W07_lane_vfmul c (PL.lane_of_f (of32 (u32 scale)))) as H. rewrite Hc, Hs in H. exact H. }
  set (f1 := PL.lane_vfmax m minb).
  assert (E1 : u32 f1 = rv_fmax (rv_fmul (rv_fcvt_f_x (u32 acc)) (u32 scale)) (bits32 minb)).
  { unfold f1. pose proof (xc_W07_lane_vfmax m minb) as H1.
    assert (H2 : rv_fmax (u32 m) (bits32 minb) = rv_fmax (rv_fmul (rv_fcvt_f_x (u32 acc)) (u32 scale)) (bits32 minb))
      by (apply xc_nan_rv_fmax_congr_l; [exact Hm | exact Hmin]).
    rewrite <- H2. destruct H1 as [E|[N1 N2]]; [exact E|].
    exfalso. pose proof (xc_nan_rv_fmax_not_nan (u32 m) (bits32 minb) Hmin (u32_range m) (bits32_range minb)) as G. congruence. }
  assert (E2 : u32 (PL.lane_vfmin f1 maxb) = rv_fmin (u32 f1) (bits32 maxb)).
  { pose proof (xc_W07_lane_vfmin f1 maxb) as H3. destruct H3 as [E|[N1 N2]]; [exact E|].
    exfalso. pose proof (xc_nan_rv_fmin_not_nan (u32 f1) (bits32 maxb) Hmax (u32_range f1) (bits32_range maxb)) as G. congruence. }
  rewrite E2, E1. reflexivity.
Qed.
