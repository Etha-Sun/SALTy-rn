Module XcBAux.
From Coq Require Import Reals Psatz.
From Flocq.Core Require Import Core.
From Flocq.IEEE754 Require Import Binary.
Local Open Scope Z_scope.
(* copied from W16 pkg-v3 proof/bridge/lanes/FpCompute.v *)
Lemma fp32_of_Z_normalize : forall z, -2147483648 <= z <= 2147483647 ->
  fp32_of_Z z = Binary.binary_normalize 24 128 eq_refl eq_refl BinarySingleNaN.mode_NE z 0 false.
Proof.
  intros z Hz.
  unfold fp32_of_Z, fp32_of_real.
  set (rr := rounded32 BinarySingleNaN.mode_NE (IZR z)).
  pose proof (binary_normalize_correct 24 128 eq_refl eq_refl BinarySingleNaN.mode_NE z 0 false) as HR.
  pose proof (binary_normalize_correct 24 128 eq_refl eq_refl BinarySingleNaN.mode_NE
                (Ztrunc (scaled_mantissa radix2 fexp32 rr)) (cexp radix2 fexp32 rr) (Rlt_bool (IZR z) 0)) as HL.
  change (SpecFloat.fexp 24 128) with fexp32 in HL, HR.
  assert (Hg : generic_format radix2 fexp32 rr) by apply rounded32_generic.
  assert (Hvexp : Valid_exp fexp32) by (unfold fexp32; apply FLT_exp_valid; reflexivity).
  assert (Hvrnd : Valid_rnd (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE)) by apply BinarySingleNaN.valid_rnd_round_mode.
  assert (HF : F2R (Float radix2 (Ztrunc (scaled_mantissa radix2 fexp32 rr)) (cexp radix2 fexp32 rr)) = rr)
    by (symmetry; exact Hg).
  assert (HZ : F2R (Float radix2 z 0) = IZR z).
  { unfold F2R; simpl. ring. }
  assert (Hrr : round radix2 fexp32 (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) rr = rr)
    by (apply round_generic; assumption).
  assert (Hrz : round radix2 fexp32 (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) (IZR z) = rr) by reflexivity.
  assert (Hb : (Rabs rr <= bpow radix2 31)%R).
  { unfold rr, rounded32. apply abs_round_le_generic; try assumption.
    - apply generic_format_bpow. unfold fexp32, FLT_exp. simpl. lia.
    - assert (Hz1 : (IZR z <= IZR 2147483648)%R) by (apply IZR_le; lia).
      assert (Hz2 : (IZR (-2147483648) <= IZR z)%R) by (apply IZR_le; lia).
      replace (bpow radix2 31) with (IZR 2147483648) by (simpl; lra).
      apply Rabs_le. split; [change (IZR (-2147483648)) with (-(IZR 2147483648))%R in Hz2; lra | lra]. }
  assert (Hlt : (Rabs rr < bpow radix2 128)%R).
  { assert ((bpow radix2 31 < bpow radix2 128)%R) by (apply bpow_lt; lia). lra. }
  rewrite HF, Hrr in HL.
  rewrite HZ, Hrz in HR.
  apply Rlt_bool_true in Hlt.
  rewrite Hlt in HL, HR.
  destruct HL as [HL1 [HL2 HL3]]. destruct HR as [HR1 [HR2 HR3]].
  apply B2R_Bsign_inj; try assumption.
  - congruence.
  - rewrite HL3, HR3.
    destruct (Z.eq_dec z 0) as [E | NE].
    + subst z. assert (rr = 0)%R.
      { unfold rr, rounded32. replace (IZR 0) with 0%R by reflexivity. apply round_0. apply BinarySingleNaN.valid_rnd_round_mode. }
      rewrite H. replace (IZR 0) with 0%R by reflexivity. rewrite Rcompare_Eq by reflexivity.
      simpl. rewrite Rlt_bool_false by lra. reflexivity.
    + destruct (Z_lt_ge_dec z 0) as [Lz | Gz].
      * assert (Hrneg : (rr <= -1)%R).
        { unfold rr, rounded32. apply round_le_generic; try assumption.
          - replace (-1)%R with (- bpow radix2 0)%R by (simpl; lra).
            apply generic_format_opp. apply generic_format_bpow. unfold fexp32, FLT_exp. simpl. lia.
          - assert (IZR z <= IZR (-1))%R by (apply IZR_le; lia). replace (IZR (-1)) with (-1)%R in H by reflexivity. exact H. }
        assert (IZR z < 0)%R by (apply IZR_lt; lia).
        rewrite (Rcompare_Lt rr 0) by lra. rewrite (Rcompare_Lt (IZR z) 0) by lra. reflexivity.
      * assert (Hrpos : (1 <= rr)%R).
        { unfold rr, rounded32. apply round_ge_generic; try assumption.
          - replace 1%R with (bpow radix2 0) by reflexivity.
            apply generic_format_bpow. unfold fexp32, FLT_exp. simpl. lia.
          - assert (IZR 1 <= IZR z)%R by (apply IZR_le; lia). exact H. }
        assert (0 < IZR z)%R by (apply IZR_lt; lia).
        rewrite (Rcompare_Gt rr 0) by lra. rewrite (Rcompare_Gt (IZR z) 0) by lra. reflexivity.
Qed.
End XcBAux.
Local Open Scope Z_scope.
Lemma xcB_cvt_lane : forall a, 0 <= a < 4294967296 ->
  ((bits_of_fp32 (fp32_of_Z ((a + 2147483648) mod 4294967296 - 2147483648)) + 2147483648) mod 4294967296 - 2147483648) mod 4294967296
  = bits_of_fp32 (Binary.binary_normalize 24 128 eq_refl eq_refl BinarySingleNaN.mode_NE (if a <? 2147483648 then a else a - 4294967296) 0 false).
Proof.
  intros a Ha. rewrite (s32_wrap a Ha).
  rewrite (XcBAux.fp32_of_Z_normalize ((a + 2147483648) mod 4294967296 - 2147483648)) by zlia.
  pose proof (X86Lib.X86Base.bits32_range (Binary.binary_normalize 24 128 eq_refl eq_refl BinarySingleNaN.mode_NE ((a + 2147483648) mod 4294967296 - 2147483648) 0 false)) as H.
  unfold X86Lib.X86Base.bits32, X86Lib.X86Base.M32 in H.
  set (x := bits_of_fp32 _) in *. zlia.
Qed.
Lemma xc_W07_mm256_cvtepi32_ps : forall (X0 : list Z), Zlength X0 = 8 -> X86Lib.Xtac.lanes_ok X0 -> X86Contracts.X86Lists.x86_cvtepi32_ps_list X0 = X86Lib.X86Lib.x86_mm256_cvtepi32_ps X0.
Proof.
  intros; xdestr; cbv beta delta [X86Contracts.X86Lists.x86_cvtepi32_ps_list X86Contracts.X86Lanes.x86_cvtepi32_ps X86Contracts.X86Lists.amap1 X86Contracts.X86Lanes.x86_lane_of_f X86Contracts.X86Lists.xu X86Contracts.X86Lists.xs X86Contracts.X86Lists.agen PreluSpec.PreluCore.wrap32 X86Lib.X86Lib.x86_mm256_cvtepi32_ps X86Lib.X86Base.lw1 X86Lib.X86Base.l_cvtepi32_ps X86Lib.X86Base.agen X86Lib.X86Base.s32 X86Lib.X86Base.bits32 X86Lib.X86Base.M32]; xcomp.
  repeat (apply cons_eq_intro; [ apply xcB_cvt_lane; assumption | ]); reflexivity.
Qed.
