(* Lane-level chain of the RVV kernel and its equality with prelu_elem; congruence of the float clamp
   under +-0 differences; the magic bias constant as a float literal. *)
From Coq Require Import ZArith Reals Lia Psatz List.
From Flocq.Core Require Import Core.
From Flocq.IEEE754 Require Import BinarySingleNaN Binary Bits.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import SeparationLogic FloatLib.
From PreluSpec Require Import PreluCore PreluSpec.
From RvvContracts Require Import RvvLanes.
Local Open Scope Z_scope.

Lemma zeq_trans : forall a b c, zeq a b -> zeq b c -> zeq a c.
Proof.
  intros a b c [E1 | [Za Zb]] [E2 | [Zb' Zc]].
  - left. congruence.
  - subst. right. auto.
  - subst. right. auto.
  - right. auto.
Qed.

Lemma zeq_sym : forall a b, zeq a b -> zeq b a.
Proof. intros a b [E | [Za Zb]]; [left; auto | right; auto]. Qed.

Lemma rvv_fmax_zeq_r : forall a b b', zeq b b' -> zeq (rvv_fmax a b) (rvv_fmax a b').
Proof.
  intros a b b' [E | [Zb Zb']]; [subst; apply zeq_refl|].
  destruct b as [sb|sb|sb pb Pb|sb mb eb Hb]; try discriminate Zb.
  destruct b' as [sb'|sb'|sb' pb' Pb'|sb' mb' eb' Hb']; try discriminate Zb'.
  unfold rvv_fmax.
  destruct a as [sa|sa|sa pa Pa|sa ma ea Ha]; cbn.
  - destruct sa, sb, sb'; cbn; first [left; reflexivity | right; split; reflexivity].
  - destruct sa, sb, sb'; cbn; first [left; reflexivity | right; split; reflexivity].
  - destruct sb, sb'; cbn; right; split; reflexivity.
  - destruct sa, sb, sb'; cbn; first [left; reflexivity | right; split; reflexivity].
Qed.

Lemma rvv_fmin_zeq_r : forall a b b', zeq b b' -> zeq (rvv_fmin a b) (rvv_fmin a b').
Proof.
  intros a b b' [E | [Zb Zb']]; [subst; apply zeq_refl|].
  destruct b as [sb|sb|sb pb Pb|sb mb eb Hb]; try discriminate Zb.
  destruct b' as [sb'|sb'|sb' pb' Pb'|sb' mb' eb' Hb']; try discriminate Zb'.
  unfold rvv_fmin.
  destruct a as [sa|sa|sa pa Pa|sa ma ea Ha]; cbn.
  - destruct sa, sb, sb'; cbn; first [left; reflexivity | right; split; reflexivity].
  - destruct sa, sb, sb'; cbn; first [left; reflexivity | right; split; reflexivity].
  - destruct sb, sb'; cbn; right; split; reflexivity.
  - destruct sa, sb, sb'; cbn; first [left; reflexivity | right; split; reflexivity].
Qed.

Lemma rvv_fmin_zeq_l : forall a a' b, zeq a a' -> zeq (rvv_fmin a b) (rvv_fmin a' b).
Proof.
  intros a a' b [E | [Za Za']]; [subst; apply zeq_refl|].
  destruct a as [s|s|s p P|s m e H]; try discriminate Za.
  destruct a' as [s'|s'|s' p' P'|s' m' e' H']; try discriminate Za'.
  unfold rvv_fmin.
  destruct b as [sb|sb|sb pb Pb|sb mb eb Hb]; cbn.
  - destruct s, s', sb; cbn; first [left; reflexivity | right; split; reflexivity].
  - destruct s, s', sb; cbn; first [left; reflexivity | right; split; reflexivity].
  - destruct s, s'; cbn; first [left; reflexivity | right; split; reflexivity].
  - destruct s, s', sb; cbn; first [left; reflexivity | right; split; reflexivity].
Qed.

Lemma rvv_fmax_zeq_l : forall a a' b, zeq a a' -> zeq (rvv_fmax a b) (rvv_fmax a' b).
Proof.
  intros a a' b [E | [Za Za']]; [subst; apply zeq_refl|].
  destruct a as [s|s|s p P|s m e H]; try discriminate Za.
  destruct a' as [s'|s'|s' p' P'|s' m' e' H']; try discriminate Za'.
  unfold rvv_fmax.
  destruct b as [sb|sb|sb pb Pb|sb mb eb Hb]; cbn.
  - destruct s, s', sb; cbn; first [left; reflexivity | right; split; reflexivity].
  - destruct s, s', sb; cbn; first [left; reflexivity | right; split; reflexivity].
  - destruct s, s'; cbn; first [left; reflexivity | right; split; reflexivity].
  - destruct s, s', sb; cbn; first [left; reflexivity | right; split; reflexivity].
Qed.

Lemma rvv_fmax_zeq : forall a a' b b', zeq a a' -> zeq b b' -> zeq (rvv_fmax a b) (rvv_fmax a' b').
Proof.
  intros. eapply zeq_trans; [apply rvv_fmax_zeq_l; eassumption | apply rvv_fmax_zeq_r; assumption].
Qed.
Lemma rvv_fmin_zeq : forall a a' b b', zeq a a' -> zeq b b' -> zeq (rvv_fmin a b) (rvv_fmin a' b').
Proof.
  intros. eapply zeq_trans; [apply rvv_fmin_zeq_l; eassumption | apply rvv_fmin_zeq_r; assumption].
Qed.

Lemma magic_B2R : Binary.B2R 24 128 magic = IZR 12582912.
Proof.
  unfold magic, fp32_of_bits, b32_of_bits.
  vm_compute (binary_float_of_bits 23 8 _ _ _ 1262485504).
  simpl. unfold F2R. simpl. lra.
Qed.

Lemma magic_gen : generic_format radix2 fexp32 (IZR 12582912).
Proof.
  rewrite <- magic_B2R.
  pose proof (generic_format_B2R 24 128 magic) as G.
  exact G.
Qed.

Lemma cexp_magic : cexp radix2 fexp32 (IZR 12582912) = 0.
Proof.
  unfold cexp, fexp32, FLT_exp.
  assert (Hm : mag radix2 (IZR 12582912) = 24 :> Z).
  { apply mag_unique. rewrite Rabs_pos_eq by (apply IZR_le; lia).
    replace (24 - 1) with 23 by lia. 
    split; [ | ].
    - replace (bpow radix2 23) with (IZR 8388608) by (simpl; lra). apply IZR_le; lia.
    - replace (bpow radix2 24) with (IZR 16777216) by (simpl; lra). apply IZR_lt; lia. }
  rewrite Hm. reflexivity.
Qed.

Lemma magic_real : fp32_of_real 12582912.0 = magic.
Proof.
  assert (H : (12582912.0)%R = IZR 12582912) by lra. rewrite H.
  unfold fp32_of_real.
  assert (Hr : rounded32 mode_NE (IZR 12582912) = IZR 12582912).
  { unfold rounded32. apply round_generic; [apply valid_rnd_round_mode | exact magic_gen]. }
  rewrite Hr, cexp_magic.
  assert (Hs : scaled_mantissa radix2 fexp32 (IZR 12582912) = IZR 12582912).
  { unfold scaled_mantissa. rewrite cexp_magic. simpl. lra. }
  rewrite Hs, Ztrunc_IZR.
  assert (Hl : Rlt_bool (IZR 12582912) 0 = false).
  { apply Rlt_bool_false. apply IZR_le. lia. }
  rewrite Hl.
  unfold magic, fp32_of_bits, b32_of_bits.
  apply B2R_Bsign_inj; [vm_compute; reflexivity | vm_compute; reflexivity | | vm_compute; reflexivity].
  vm_compute. reflexivity.
Qed.

Lemma fp32_eq_magic : forall mg, fp32_eq mg (fp32_of_bits 1262485504) -> mg = magic.
Proof.
  intros mg H. unfold fp32_eq in H. destruct (cmp_eq_cases _ _ H) as [E | [Z1 Z2]]; [exact E|].
  exfalso. unfold magic, fp32_of_bits, b32_of_bits in Z2. vm_compute in Z2. discriminate.
Qed.

Lemma fp32_eq_zeq : forall a b, fp32_eq a b -> zeq a b.
Proof. intros a b H. exact (cmp_eq_cases _ _ H). Qed.

Lemma wrap32_wrap32 : forall x y, wrap32 (wrap32 x - y) = wrap32 (x - y).
Proof.
  intros x y. unfold wrap32.
  replace ((x + 2 ^ 31) mod 2 ^ 32 - 2 ^ 31 - y + 2 ^ 31) with ((x + 2 ^ 31) mod 2 ^ 32 - y) by lia.
  rewrite Zminus_mod_idemp_l by (apply Z.pow_nonzero; lia).
  replace (x + 2 ^ 31 - y) with (x - y + 2 ^ 31) by lia. reflexivity.
Qed.

Definition lane_chain (zpa zpb zpo : Z) (pm nm lo hi mg : fp32) (a b : Z) : Z :=
  let sa := lane_vsub (lane_vsext a) zpa in
  let sb := lane_vsub (lane_vsext b) zpb in
  let m := lane_vmslt sa 0 in
  let acc := lane_vmerge m sa (lane_vmul sa sb) in
  let sc := lane_vfmerge m (lane_vfmv pm) nm in
  lane_vnclip8 (lane_vnclip16 (lane_vsub
    (lane_vfadd (lane_vfmin (lane_vfmax (lane_vfmul (lane_vfcvt acc) sc) lo) hi) mg)
    (1262485504 - zpo))).

Lemma lane_chain_correct : forall zpa zpb zpo pm nm mn mx lo hi mg a b,
  fp32_eq lo (fp32_of_Z (mn - zpo)) -> fp32_eq hi (fp32_of_Z (mx - zpo)) -> mg = magic ->
  lane_chain zpa zpb zpo pm nm lo hi mg a b = prelu_core rvv_fmax rvv_fmin zpa zpb zpo pm nm mn mx a b.
Proof.
  intros zpa zpb zpo pm nm mn mx lo hi mg a b Hlo Hhi Hmg. subst mg.
  unfold lane_chain, prelu_core. cbv zeta.
  unfold lane_vsext, lane_vmslt, lane_vmul, lane_vmerge, lane_vfmerge, lane_vfmv, lane_vfcvt, lane_vfmul,
    lane_vfmax, lane_vfmin, lane_vfadd, lane_vnclip16, lane_vnclip8, lane_vsub.
  set (sa := wrap32 (a - zpa)). set (sb := wrap32 (b - zpb)).
  rewrite !f_of_lane_of_f.
  set (K := 1262485504 - zpo).
  assert (Hz : zeq (rvv_fmin (rvv_fmax (fp32_mul (fp32_of_Z (if sa <? 0 then wrap32 (sa * sb) else sa))
                                         (if sa <? 0 then nm else pm)) lo) hi)
                   (rvv_fmin (rvv_fmax (fp32_mul (fp32_of_Z (if sa <? 0 then wrap32 (sa * sb) else sa))
                                         (if sa <? 0 then nm else pm)) (fp32_of_Z (mn - zpo))) (fp32_of_Z (mx - zpo)))).
  { apply rvv_fmin_zeq; [apply rvv_fmax_zeq; [apply zeq_refl | apply fp32_eq_zeq; exact Hlo] | apply fp32_eq_zeq; exact Hhi]. }
  destruct (sa <? 0) eqn:Hs.
  - cbn [Z.eqb]. rewrite !f_of_lane_of_f in *.
    rewrite (magic_add_zeq _ _ Hz). unfold lane_of_f. rewrite wrap32_wrap32. reflexivity.
  - cbn [Z.eqb]. rewrite !f_of_lane_of_f in *.
    rewrite (magic_add_zeq _ _ Hz). unfold lane_of_f. rewrite wrap32_wrap32. reflexivity.
Qed.

(* The whole intrinsic chain of the RVV kernel, lane by lane. *)
Lemma chain_list : forall n zpa zpb zpo pm nm mn mx lo hi mg (A B R0 R1 R2 R3 R4 R5 R6 R7 R8 R9 R10 R11 R12 R13 R14 R15 R16 R17 R18 : list Z),
  fp32_eq lo (fp32_of_Z (mn - zpo)) -> fp32_eq hi (fp32_of_Z (mx - zpo)) -> mg = magic ->
  vle8_rel n A R0 -> vle8_rel n B R1 -> vsext_rel n R0 R2 -> vsext_rel n R1 R3 ->
  vsub_rel n R2 zpa R4 -> vsub_rel n R3 zpb R5 -> vmslt_rel n R4 0 R6 -> vmul_rel n R4 R5 R7 ->
  vmerge_rel n R4 R7 R6 R8 -> vfmv_rel n pm R9 -> vfmerge_rel n R9 nm R6 R10 -> vfcvt_rel n R8 R11 ->
  vfmul_rel n R11 R10 R12 -> vfmax_rel n R12 lo R13 -> vfmin_rel n R13 hi R14 -> vfadd_rel n R14 mg R15 ->
  vsub_rel n R15 (1262485504 - zpo) R16 -> vnclip16_rel n R16 R17 -> vnclip8_rel n R17 R18 ->
  forall j, 0 <= j < n ->
    Znth j R18 0 = prelu_elem zpa zpb zpo pm nm mn mx (Znth j A 0) (Znth j B 0).
Proof.
  intros n zpa zpb zpo pm nm mn mx lo hi mg A B R0 R1 R2 R3 R4 R5 R6 R7 R8 R9 R10 R11 R12 R13 R14 R15 R16 R17 R18
    Hlo Hhi Hmg H0 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 j Hj.
  unfold prelu_elem. rewrite <- (lane_chain_correct zpa zpb zpo pm nm mn mx lo hi mg _ _ Hlo Hhi Hmg).
  unfold lane_chain.
  rewrite (H18 j Hj), (H17 j Hj), (H16 j Hj), (H15 j Hj), (H14 j Hj), (H13 j Hj), (H12 j Hj), (H11 j Hj).
  rewrite (H10 j Hj), (H8 j Hj), (H9 j Hj), (H7 j Hj), (H6 j Hj), (H4 j Hj), (H5 j Hj), (H2 j Hj), (H3 j Hj).
  rewrite (H0 j Hj), (H1 j Hj).
  reflexivity.
Qed.

Print Assumptions chain_list.
