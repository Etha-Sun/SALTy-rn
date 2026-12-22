From Flocq.IEEE754 Require Binary Bits.
Require AUXLib.MonotonicList.
(* ---- NaN facts: bit patterns and Bmult ---- *)
Lemma xcB_isnan_bits : forall z, 0 <= z < 4294967296 -> 2139095040 < Z.land z 2147483647 -> Binary.is_nan 24 128 (fp32_of_bits z) = true.
Proof.
 intros z Hz H.
 assert (HK : Z.land z 2147483647 = z mod 2147483648) by (change 2147483647 with (Z.ones 31); rewrite Z.land_ones by lia; reflexivity).
 rewrite HK in H.
 assert (Hex : (z / 2 ^ 23) mod 2 ^ 8 = 2 ^ 8 - 1) by (change (2 ^ 23) with 8388608; change (2 ^ 8) with 256; zlia).
 assert (Hm : 0 < z mod 2 ^ 23) by (change (2 ^ 23) with 8388608; zlia).
 unfold fp32_of_bits, Bits.b32_of_bits, Bits.binary_float_of_bits.
 generalize (Bits.binary_float_of_bits_aux_correct 23 8 (refl_equal _) (refl_equal _) (refl_equal _) z).
 unfold Bits.binary_float_of_bits_aux, Bits.split_bits.
 cbv zeta.
 rewrite Hex.
 destruct (z mod 2 ^ 23) as [|p|p]; [lia | | lia].
 intros e. reflexivity.
Qed.
Lemma xcB_lorge : forall x, 0 <= x -> x <= Z.lor x 4194304.
Proof.
  intros x Hx. pose proof (Z.sub_lor_l_same_l 4194304 x) as H.
  assert (H0 : 0 <= 4194304) by lia.
  pose proof (proj2 (Z.land_nonneg 4194304 (Z.lnot x)) (or_introl H0)). lia.
Qed.
Lemma xcB_quiet_nan : forall a, 0 <= a < 4294967296 -> X86Lib.X86Base.isnan32 a = true ->
  0 <= X86Lib.X86Base.quiet a < 4294967296 /\ Binary.is_nan 24 128 (fp32_of_bits (X86Lib.X86Base.quiet a)) = true.
Proof.
  intros a Ha Hn. unfold X86Lib.X86Base.isnan32 in Hn. apply Z.ltb_lt in Hn.
  assert (Hr : 0 <= X86Lib.X86Base.quiet a < 4294967296) by (unfold X86Lib.X86Base.quiet; apply X86Lib.X86Range.lor_range; lia).
  split; [exact Hr|]. apply xcB_isnan_bits; [exact Hr|].
  unfold X86Lib.X86Base.quiet. rewrite Z.land_lor_distr_l.
  assert (E : Z.land 4194304 2147483647 = 4194304) by reflexivity. rewrite E.
  assert (HN : 0 <= Z.land a 2147483647) by (apply Z.land_nonneg; lia).
  pose proof (xcB_lorge _ HN). lia.
Qed.
Lemma xcB_Bmult_nan : forall sel x y, (Binary.is_nan 24 128 x = true \/ Binary.is_nan 24 128 y = true) ->
  Binary.is_nan 24 128 (Binary.Bmult 24 128 eq_refl eq_refl sel BinarySingleNaN.mode_NE x y) = true.
Proof.
  intros sel x y H. unfold Binary.Bmult.
  destruct x as [sx|sx|sx plx Hplx|sx mx ex Hx]; destruct y as [sy|sy|sy ply Hply|sy my ey Hy]; simpl in H |- *;
    destruct H as [H|H]; try discriminate H; reflexivity.
Qed.
Lemma xcB_Bmult_sel : forall x y,
  Binary.Bmult 24 128 eq_refl eq_refl X86Lib.X86Base.dn2 BinarySingleNaN.mode_NE x y = fp32_mul x y \/
  (Binary.is_nan 24 128 (Binary.Bmult 24 128 eq_refl eq_refl X86Lib.X86Base.dn2 BinarySingleNaN.mode_NE x y) = true /\
   Binary.is_nan 24 128 (fp32_mul x y) = true).
Proof.
  intros x y. unfold fp32_mul, Binary.Bmult.
  destruct x as [sx|sx|sx plx Hplx|sx mx ex Hx]; destruct y as [sy|sy|sy ply Hply|sy my ey Hy]; simpl.
  all: try (left; reflexivity).
  all: try (right; split; reflexivity).
  match goal with |- context [BinarySingleNaN.SF2B ?a ?b] => generalize (BinarySingleNaN.SF2B a b) as r end.
  intros r. destruct r; simpl;
    first [ (left; reflexivity) | (right; split; reflexivity) ].
Qed.
Lemma xcB_K : forall a b, 0 <= a < 4294967296 -> 0 <= b < 4294967296 ->
  0 <= X86Lib.X86Base.l_mul_ps a b < 4294967296 /\
  (fp32_of_bits (X86Lib.X86Base.l_mul_ps a b) = fp32_mul (fp32_of_bits a) (fp32_of_bits b) \/
   (Binary.is_nan 24 128 (fp32_mul (fp32_of_bits a) (fp32_of_bits b)) = true /\
    Binary.is_nan 24 128 (fp32_of_bits (X86Lib.X86Base.l_mul_ps a b)) = true)).
Proof.
  intros a b Ha Hb. unfold X86Lib.X86Base.l_mul_ps, X86Lib.X86Base.nan2.
  destruct (X86Lib.X86Base.isnan32 a) eqn:Ea.
  - destruct (xcB_quiet_nan a Ha Ea) as [Hr Hn]. split; [exact Hr|]. right. split; [|exact Hn].
    unfold fp32_mul. apply xcB_Bmult_nan. left. apply xcB_isnan_bits; [exact Ha|].
    unfold X86Lib.X86Base.isnan32 in Ea. apply Z.ltb_lt in Ea. exact Ea.
  - destruct (X86Lib.X86Base.isnan32 b) eqn:Eb.
    + destruct (xcB_quiet_nan b Hb Eb) as [Hr Hn]. split; [exact Hr|]. right. split; [|exact Hn].
      unfold fp32_mul. apply xcB_Bmult_nan. right. apply xcB_isnan_bits; [exact Hb|].
      unfold X86Lib.X86Base.isnan32 in Eb. apply Z.ltb_lt in Eb. exact Eb.
    + unfold X86Lib.X86Base.core_mul, X86Lib.X86Base.bits32, X86Lib.X86Base.of32.
      split.
      * pose proof (X86Lib.X86Base.bits32_range (Binary.Bmult 24 128 eq_refl eq_refl X86Lib.X86Base.dn2 BinarySingleNaN.mode_NE (fp32_of_bits a) (fp32_of_bits b))) as H.
        unfold X86Lib.X86Base.bits32, X86Lib.X86Base.M32 in H. exact H.
      * rewrite fob. destruct (xcB_Bmult_sel (fp32_of_bits a) (fp32_of_bits b)) as [E | [N1 N2]];
          [left; exact E | right; split; assumption].
Qed.

Lemma xcB_lane : forall a b r, 0 <= a < 4294967296 -> 0 <= b < 4294967296 -> X86Lib.X86Base.ok_mul_ps a b r ->
  0 <= r < 4294967296 /\ VcvtLanes.LaneBase.fp32_mul_ok (VcvtLanes.LaneBase.of32 a) (VcvtLanes.LaneBase.of32 b) (VcvtLanes.LaneBase.of32 r).
Proof.
  intros a b r Ha Hb [Hr | Hr]; subst r.
  - destruct (xcB_K a b Ha Hb) as [H1 H2]. split; [exact H1|].
    unfold VcvtLanes.LaneBase.fp32_mul_ok, VcvtLanes.LaneBase.of32, fp32_isNaN.
    destruct H2 as [E | [N1 N2]]; [left; exact E | right; split; assumption].
  - destruct (xcB_K b a Hb Ha) as [H1 H2]. split; [exact H1|].
    unfold VcvtLanes.LaneBase.fp32_mul_ok, VcvtLanes.LaneBase.of32, fp32_isNaN.
    rewrite (VcvtLanes.LaneBase.fp32_mul_comm (fp32_of_bits a) (fp32_of_bits b)).
    destruct H2 as [E | [N1 N2]]; [left; exact E | right; split; assumption].
Qed.

Lemma xcB_rng : forall l j, X86Lib.Xtac.lanes_ok l -> 0 <= j < Zlength l -> 0 <= Znth j l 0 < 4294967296.
Proof.
  intros l j H Hj. unfold X86Lib.Xtac.lanes_ok in H.
  exact (proj1 (AUXLib.MonotonicList.Forall_Znth (fun a => 0 <= a < 4294967296) 0 l) H j Hj).
Qed.

Lemma xc_W16_mm256_mul_ps : forall (X : list Z) (Y : list Z), forall R : list Z, Zlength X = 8 -> X86Lib.Xtac.lanes_ok X -> Zlength Y = 8 -> X86Lib.Xtac.lanes_ok Y -> X86Lib.X86Lib.R_mm256_mul_ps X Y R -> VcvtLanes.AvxLanes.avx_mul_ok X Y R.
Proof.
  intros X Y R H1 H2 H3 H4 [HRl HRj].
  split; [exact HRl|]. intros j Hj.
  destruct (xcB_lane (Znth j X 0) (Znth j Y 0) (Znth j R 0)
              (xcB_rng X j H2 ltac:(lia)) (xcB_rng Y j H4 ltac:(lia)) (HRj j Hj)) as [Hr Hok].
  unfold VcvtLanes.AvxLanes.x_mul_ok, VcvtLanes.LaneBase.M32. split; assumption.
Qed.
