From Coq Require Import ZArith List Lia Bool Reals.
From Flocq.Core Require Import Core.
From Flocq.IEEE754 Require Import BinarySingleNaN Binary Bits.
From SimpleC.SL Require Import FloatLib.
From X86Lib Require X86Base.
From VektoRvv Require Import RvvModel RvvNan.
From Vmc Require Import VmcSpec.
Local Open Scope Z_scope.

Lemma cmp_nonnan : forall x y : fp32, Binary.is_nan 24 128 x = false -> Binary.is_nan 24 128 y = false ->
  exists c, Binary.Bcompare 24 128 x y = Some c.
Proof.
  intros x y Hx Hy.
  destruct x as [sx|sx|sx plx Hplx|sx mx ex Hx']; destruct y as [sy|sy|sy ply Hply|sy my ey Hy'];
    simpl in Hx, Hy; try discriminate.
  all: try (unfold Binary.Bcompare; simpl; eexists; reflexivity).
  all: try (rewrite Binary.Bcompare_correct by reflexivity; eexists; reflexivity).
  all: try (unfold Binary.Bcompare; simpl; destruct sx, sy; simpl; eexists; reflexivity).
Qed.

Lemma cmp_refl : forall x : fp32, Binary.is_nan 24 128 x = false -> Binary.Bcompare 24 128 x x = Some Datatypes.Eq.
Proof.
  intros x Hx.
  destruct x as [sx|sx|sx plx Hplx|sx mx ex Hx']; simpl in Hx; try discriminate.
  - unfold Binary.Bcompare; simpl; reflexivity.
  - unfold Binary.Bcompare; simpl; destruct sx; reflexivity.
  - rewrite Binary.Bcompare_correct by reflexivity. rewrite Rcompare_Eq by reflexivity. reflexivity.
Qed.

Lemma cmp_eq_trans : forall a lo hi : fp32, Binary.is_nan 24 128 a = false -> Binary.is_nan 24 128 lo = false ->
  Binary.Bcompare 24 128 a lo = Some Datatypes.Eq -> Binary.Bcompare 24 128 lo hi = Binary.Bcompare 24 128 a hi.
Proof.
  intros a lo hi Ha Hlo H.
  destruct (Binary.is_finite 24 128 a) eqn:Fa; destruct (Binary.is_finite 24 128 lo) eqn:Flo;
    destruct (Binary.is_finite 24 128 hi) eqn:Fhi.
  1: { rewrite !Binary.Bcompare_correct by assumption.
    rewrite Binary.Bcompare_correct in H by assumption.
    injection H as H. apply Rcompare_Eq_inv in H. rewrite H. reflexivity. }
  all: destruct a as [sa|sa|sa pla Hpla|sa ma ea Ha']; destruct lo as [sl|sl|sl pll Hpll|sl ml el Hl'];
       destruct hi as [sh|sh|sh plh Hplh|sh mh eh Hh']; simpl in *; try discriminate;
       unfold Binary.Bcompare, BinarySingleNaN.Bcompare, SpecFloat.SFcompare in *; simpl in *; try reflexivity;
       try discriminate; try (destruct sa, sl, sh; simpl in *; try discriminate; reflexivity).
  all: idtac.
Qed.

Lemma isnan_x86_rv : forall z, 0 <= z -> X86Base.isnan32 z = RvvModel.isnan32 z.
Proof.
  intros z Hz. unfold X86Base.isnan32, RvvModel.isnan32.
  assert (Hl : Z.land z 2147483647 = z mod 2147483648).
  { replace 2147483647 with (Z.ones 31) by reflexivity. rewrite Z.land_ones by lia. reflexivity. }
  rewrite Hl. reflexivity.
Qed.

Lemma quiet_cases : forall z, 0 <= z ->
  (X86Base.quiet z = z /\ (z / 4194304) mod 2 = 1) \/ (X86Base.quiet z = z + 4194304 /\ (z / 4194304) mod 2 = 0).
Proof.
  intros z Hz. unfold X86Base.quiet.
  assert (Hq : 4194304 = 2 ^ 22) by reflexivity.
  assert (Hb : Z.b2z (Z.testbit z 22) = (z / 2 ^ 22) mod 2) by (apply Z.testbit_spec'; lia).
  rewrite <- Hq in Hb.
  destruct (Z.testbit z 22) eqn:E.
  - left. split.
    + apply Z.bits_inj'. intros n Hn. rewrite Z.lor_spec. rewrite Hq. rewrite Z.pow2_bits_eqb by lia.
      destruct (22 =? n) eqn:E2.
      * apply Z.eqb_eq in E2. subst. rewrite E. reflexivity.
      * rewrite orb_false_r. reflexivity.
    + rewrite <- Hb. reflexivity.
  - right. split.
    + pose proof (Z.add_lor_land z 4194304) as Ha.
      assert (Hl : Z.land z 4194304 = 0).
      { apply Z.bits_inj'. intros n Hn. rewrite Z.land_spec. rewrite Hq. rewrite Z.pow2_bits_eqb by lia.
        destruct (22 =? n) eqn:E2.
        * apply Z.eqb_eq in E2. subst. rewrite E. reflexivity.
        * rewrite andb_false_r. rewrite Z.bits_0. reflexivity. }
      rewrite Hl in Ha. lia.
    + rewrite <- Hb. reflexivity.
Qed.

Lemma quiet_nan : forall z, 0 <= z -> RvvModel.isnan32 z = true ->
  0 <= X86Base.quiet z /\ RvvModel.isnan32 (X86Base.quiet z) = true.
Proof.
  intros z Hz H.
  destruct (quiet_cases z Hz) as [[E1 E2]|[E1 E2]]; rewrite E1.
  - split; [lia|]. exact H.
  - split; [lia|].
    apply isnan32_fields in H; [|lia].
    apply isnan32_fields; [lia|].
    destruct H as [H1 H2].
    assert (F1 : z mod 8388608 < 4194304).
    { pose proof (Z.div_mod z 4194304 ltac:(lia)) as D1.
      pose proof (Z.div_mod (z / 4194304) 2 ltac:(lia)) as D2.
      pose proof (Z.div_mod z 8388608 ltac:(lia)) as D3.
      pose proof (Z.mod_pos_bound z 4194304 ltac:(lia)) as B1.
      pose proof (Z.mod_pos_bound z 8388608 ltac:(lia)) as B3.
      assert (z / 8388608 = (z / 4194304) / 2) by lia.
      lia. }
    pose proof (Z.div_mod z 8388608 ltac:(lia)) as D3.
    pose proof (Z.mod_pos_bound z 8388608 ltac:(lia)) as B3.
    assert (F2 : (z + 4194304) / 8388608 = z / 8388608).
    { symmetry. apply (Z.div_unique _ _ _ (z mod 8388608 + 4194304)). all: first [lia | (left; lia)]. }
    assert (F3 : (z + 4194304) mod 8388608 = z mod 8388608 + 4194304).
    { symmetry. apply (Z.mod_unique _ _ (z / 8388608)). all: first [lia | (left; lia)]. }
    rewrite F2, F3. split; [exact H1 | lia].
Qed.

Local Instance inst_p24 : Prec_gt_0 24 := eq_refl.
Local Instance inst_e128 : Prec_lt_emax 24 128 := eq_refl.

Lemma BSN_Bmult_comm : forall x y : BinarySingleNaN.binary_float 24 128,
  BinarySingleNaN.Bmult mode_NE x y = BinarySingleNaN.Bmult mode_NE y x.
Proof.
  intros x y.
  destruct x as [sx|sx| |sx mx ex Hx]; destruct y as [sy|sy| |sy my ey Hy]; simpl;
    try reflexivity; try (rewrite (Bool.xorb_comm sx sy); reflexivity).
  apply BinarySingleNaN.B2SF_inj. rewrite !BinarySingleNaN.B2SF_SF2B.
  rewrite Pos.mul_comm, Z.add_comm, Bool.xorb_comm. reflexivity.
Qed.

Lemma BSN_Bplus_comm : forall x y : BinarySingleNaN.binary_float 24 128,
  BinarySingleNaN.Bplus mode_NE x y = BinarySingleNaN.Bplus mode_NE y x.
Proof.
  intros x y.
  destruct x as [sx|sx| |sx mx ex Hx]; destruct y as [sy|sy| |sy my ey Hy]; simpl;
    try reflexivity; try (destruct sx, sy; reflexivity).
  rewrite Z.min_comm. unfold BinarySingleNaN.Fplus_naive. rewrite (Z.add_comm). reflexivity.
Qed.

Lemma Bmult_comm_nan : forall n1 n2 (x y : fp32),
  nan_eqv (bits32 (Binary.Bmult 24 128 eq_refl eq_refl n1 mode_NE x y))
          (bits32 (Binary.Bmult 24 128 eq_refl eq_refl n2 mode_NE y x)).
Proof.
  intros n1 n2 x y. unfold Binary.Bmult.
  match goal with |- nan_eqv (bits32 (Binary.BSN2B _ _ _ ?z1)) (bits32 (Binary.BSN2B _ _ _ ?z2)) =>
    assert (E : z1 = z2) by exact (BSN_Bmult_comm _ _); rewrite E end.
  apply BSN2B_nan_eqv.
Qed.

Lemma Bplus_comm_nan : forall n1 n2 (x y : fp32),
  nan_eqv (bits32 (Binary.Bplus 24 128 eq_refl eq_refl n1 mode_NE x y))
          (bits32 (Binary.Bplus 24 128 eq_refl eq_refl n2 mode_NE y x)).
Proof.
  intros n1 n2 x y. unfold Binary.Bplus.
  match goal with |- nan_eqv (bits32 (Binary.BSN2B _ _ _ ?z1)) (bits32 (Binary.BSN2B _ _ _ ?z2)) =>
    assert (E : z1 = z2) by exact (BSN_Bplus_comm _ _); rewrite E end.
  apply BSN2B_nan_eqv.
Qed.

Lemma Bmult_is_nan : forall n (x y : fp32),
  Binary.is_nan 24 128 x = true \/ Binary.is_nan 24 128 y = true ->
  Binary.is_nan 24 128 (Binary.Bmult 24 128 eq_refl eq_refl n mode_NE x y) = true.
Proof.
  intros n x y H. unfold Binary.Bmult. rewrite Binary.is_nan_BSN2B.
  destruct x as [sx|sx|sx plx Hplx|sx mx ex Hx]; destruct y as [sy|sy|sy ply Hply|sy my ey Hy];
    simpl in H; try (destruct H as [H|H]; discriminate); reflexivity.
Qed.

Lemma Bplus_is_nan : forall n (x y : fp32),
  Binary.is_nan 24 128 x = true \/ Binary.is_nan 24 128 y = true ->
  Binary.is_nan 24 128 (Binary.Bplus 24 128 eq_refl eq_refl n mode_NE x y) = true.
Proof.
  intros n x y H. unfold Binary.Bplus. rewrite Binary.is_nan_BSN2B.
  destruct x as [sx|sx|sx plx Hplx|sx mx ex Hx]; destruct y as [sy|sy|sy ply Hply|sy my ey Hy];
    simpl in H; try (destruct H as [H|H]; discriminate); reflexivity.
Qed.

Lemma isnan_true_nan : forall z, 0 <= z -> isnan32 z = true -> Binary.is_nan 24 128 (of32 z) = true.
Proof. intros z Hz H. apply isnan32_is_nan; assumption. Qed.

Lemma isnan_false_nan : forall z, 0 <= z < 4294967296 -> isnan32 z = false -> Binary.is_nan 24 128 (of32 z) = false.
Proof.
  intros z Hz H. destruct (Binary.is_nan 24 128 (of32 z)) eqn:E; [|reflexivity].
  apply nan_bits_isnan32 in E. rewrite bits32_of32 in E by exact Hz. congruence.
Qed.

Lemma rv_fmul_nan : forall x s, 0 <= x -> 0 <= s -> (isnan32 x = true \/ isnan32 s = true) ->
  isnan32 (rv_fmul x s) = true.
Proof.
  intros x s Hx Hs H. unfold rv_fmul. apply nan_bits_isnan32. apply Bmult_is_nan.
  destruct H as [H|H]; [left|right]; apply isnan_true_nan; assumption.
Qed.

Lemma rv_fadd_nan : forall x s, 0 <= x -> 0 <= s -> (isnan32 x = true \/ isnan32 s = true) ->
  isnan32 (rv_fadd x s) = true.
Proof.
  intros x s Hx Hs H. unfold rv_fadd. apply nan_bits_isnan32. apply Bplus_is_nan.
  destruct H as [H|H]; [left|right]; apply isnan_true_nan; assumption.
Qed.

Lemma core_mul_nan_eqv : forall a b, nan_eqv (X86Base.core_mul a b) (rv_fmul a b).
Proof.
  intros a b. unfold X86Base.core_mul, rv_fmul, X86Base.bits32, X86Base.of32, bits32, of32.
  unfold Binary.Bmult. apply BSN2B_nan_eqv.
Qed.
Lemma core_add_nan_eqv : forall a b, nan_eqv (X86Base.core_add a b) (rv_fadd a b).
Proof.
  intros a b. unfold X86Base.core_add, rv_fadd, X86Base.bits32, X86Base.of32, bits32, of32.
  unfold Binary.Bplus. apply BSN2B_nan_eqv.
Qed.
Lemma core_mul_comm_nan_eqv : forall a b, nan_eqv (X86Base.core_mul b a) (rv_fmul a b).
Proof.
  intros a b. unfold X86Base.core_mul, rv_fmul, X86Base.bits32, X86Base.of32, bits32, of32.
  apply Bmult_comm_nan.
Qed.
Lemma core_add_comm_nan_eqv : forall a b, nan_eqv (X86Base.core_add b a) (rv_fadd a b).
Proof.
  intros a b. unfold X86Base.core_add, rv_fadd, X86Base.bits32, X86Base.of32, bits32, of32.
  apply Bplus_comm_nan.
Qed.

Lemma core_nonneg_mul : forall a b, 0 <= X86Base.core_mul a b.
Proof. intros a b. exact (proj1 (X86Base.bits32_range _)). Qed.
Lemma core_nonneg_add : forall a b, 0 <= X86Base.core_add a b.
Proof. intros a b. exact (proj1 (X86Base.bits32_range _)). Qed.
Lemma rv_fmul_range : forall a b, 0 <= rv_fmul a b < 4294967296.
Proof. intros a b. exact (X86Base.bits32_range _). Qed.
Lemma rv_fadd_range : forall a b, 0 <= rv_fadd a b < 4294967296.
Proof. intros a b. exact (X86Base.bits32_range _). Qed.

Lemma step2 : forall (f g : Z -> Z -> Z) a b, 0 <= a -> 0 <= b ->
  (isnan32 a = true \/ isnan32 b = true -> isnan32 (g a b) = true) ->
  (isnan32 a = false -> isnan32 b = false -> 0 <= f a b /\ nan_eqv (f a b) (g a b)) ->
  0 <= X86Base.nan2 f a b /\ nan_eqv (X86Base.nan2 f a b) (g a b).
Proof.
  intros f g a b Ha Hb H1 H2. unfold X86Base.nan2.
  rewrite (isnan_x86_rv a Ha), (isnan_x86_rv b Hb).
  destruct (isnan32 a) eqn:Ea.
  - destruct (quiet_nan a Ha Ea) as [Q1 Q2]. split; [exact Q1|]. right. split; [exact Q2 | apply H1; tauto].
  - destruct (isnan32 b) eqn:Eb.
    + destruct (quiet_nan b Hb Eb) as [Q1 Q2]. split; [exact Q1|]. right. split; [exact Q2 | apply H1; tauto].
    + apply H2; reflexivity.
Qed.

Lemma mul_step : forall x s R1, 0 <= x -> 0 <= s -> X86Base.ok_mul_ps x s R1 ->
  0 <= R1 /\ nan_eqv R1 (rv_fmul x s).
Proof.
  intros x s R1 Hx Hs [H|H]; rewrite H.
  - apply (step2 X86Base.core_mul rv_fmul x s Hx Hs).
    + intros H1. apply rv_fmul_nan; assumption.
    + intros _ _. split; [apply core_nonneg_mul | apply core_mul_nan_eqv].
  - apply (step2 X86Base.core_mul (fun a b => rv_fmul b a) s x Hs Hx).
    + intros H1. apply rv_fmul_nan; try assumption. tauto.
    + intros _ _. split; [apply core_nonneg_mul | apply core_mul_comm_nan_eqv].
Qed.

Lemma add_step : forall R1 R1' b, 0 <= R1 -> 0 <= R1' < 4294967296 -> 0 <= b -> nan_eqv R1 R1' ->
  forall R2, X86Base.ok_add_ps R1 b R2 -> 0 <= R2 /\ nan_eqv R2 (rv_fadd R1' b).
Proof.
  intros R1 R1' b H1 [H1' H1''] Hb Hn R2 [H|H]; rewrite H.
  - apply (step2 X86Base.core_add (fun _ c => rv_fadd R1' c) R1 b H1 Hb).
    + intros [E|E]; apply rv_fadd_nan; try assumption; try tauto.
      left. destruct Hn as [Hn|[Hn Hn']]; [subst; exact E | exact Hn'].
    + intros E1 E2. split; [apply core_nonneg_add|].
      destruct Hn as [Hn|[Hn Hn']]; [subst; apply core_add_nan_eqv | congruence].
  - apply (step2 X86Base.core_add (fun a _ => rv_fadd R1' a) b R1 Hb H1).
    + intros [E|E]; apply rv_fadd_nan; try assumption; try tauto.
      left. destruct Hn as [Hn|[Hn Hn']]; [subst; exact E | exact Hn'].
    + intros E1 E2. split; [apply core_nonneg_add|].
      destruct Hn as [Hn|[Hn Hn']]; [subst; apply core_add_comm_nan_eqv | congruence].
Qed.

Lemma cmp_nan_l : forall x y : fp32, Binary.is_nan 24 128 x = true -> Binary.Bcompare 24 128 x y = None.
Proof.
  intros x y H. destruct x as [sx|sx|sx plx Hplx|sx mx ex Hx]; simpl in H; try discriminate.
  unfold Binary.Bcompare, BinarySingleNaN.Bcompare, SpecFloat.SFcompare. simpl. reflexivity.
Qed.

Lemma cmp_swap_eq : forall x y : fp32, Binary.Bcompare 24 128 x y = Some Datatypes.Eq ->
  Binary.Bcompare 24 128 y x = Some Datatypes.Eq.
Proof. intros x y H. rewrite Binary.Bcompare_swap, H. reflexivity. Qed.

Lemma max_rel : forall a a' lo, 0 <= a -> 0 <= a' < 4294967296 -> nan_eqv a a' ->
  0 <= lo < 4294967296 -> isnan32 lo = false ->
  0 <= X86Base.l_max_ps a lo < 4294967296 /\ 0 <= rv_fmax a' lo < 4294967296 /\
  isnan32 (X86Base.l_max_ps a lo) = false /\ isnan32 (rv_fmax a' lo) = false /\
  Binary.Bcompare 24 128 (of32 (X86Base.l_max_ps a lo)) (of32 (rv_fmax a' lo)) = Some Datatypes.Eq.
Proof.
  intros a a' lo Ha Ha' Hn Hlo Nlo.
  assert (Nl : Binary.is_nan 24 128 (of32 lo) = false) by (apply isnan_false_nan; assumption).
  unfold X86Base.l_max_ps, rv_fmax.
  change (X86Base.of32 a) with (of32 a). change (X86Base.of32 lo) with (of32 lo).
  destruct (isnan32 a') eqn:Na'.
  - assert (Na : Binary.is_nan 24 128 (of32 a) = true).
    { apply isnan_true_nan; [exact Ha|]. destruct Hn as [Hn|[Hn _]]; [subst; exact Na' | exact Hn]. }
    rewrite Nlo, (cmp_nan_l _ (of32 lo) Na).
    repeat split; try lia; try assumption. apply cmp_refl. exact Nl.
  - assert (Haa : a = a') by (destruct Hn as [Hn|[Hn Hn']]; [exact Hn | rewrite Na' in Hn'; discriminate]).
    subst a'.
    assert (Na : Binary.is_nan 24 128 (of32 a) = false) by (apply isnan_false_nan; assumption).
    rewrite Nlo.
    destruct (cmp_nonnan _ _ Na Nl) as [c Hc]. rewrite Hc.
    destruct c; simpl.
    + destruct (sign32 a); repeat split; try lia; try assumption.
      * apply cmp_refl. exact Nl.
      * apply cmp_swap_eq. exact Hc.
    + repeat split; try lia; try assumption. apply cmp_refl. exact Nl.
    + repeat split; try lia; try assumption. apply cmp_refl. exact Na.
Qed.

Lemma min_rel : forall m m' hi, 0 <= m < 4294967296 -> 0 <= m' < 4294967296 -> 0 <= hi < 4294967296 ->
  isnan32 m = false -> isnan32 m' = false -> isnan32 hi = false ->
  Binary.Bcompare 24 128 (of32 m) (of32 m') = Some Datatypes.Eq ->
  same_value (of32 (X86Base.l_min_ps m hi)) (of32 (rv_fmin m' hi)).
Proof.
  intros m m' hi Hm Hm' Hh Nm Nm' Nh E.
  assert (Nm1 : Binary.is_nan 24 128 (of32 m) = false) by (apply isnan_false_nan; assumption).
  assert (Nm1' : Binary.is_nan 24 128 (of32 m') = false) by (apply isnan_false_nan; assumption).
  assert (Nh1 : Binary.is_nan 24 128 (of32 hi) = false) by (apply isnan_false_nan; assumption).
  pose proof (cmp_eq_trans _ _ (of32 hi) Nm1 Nm1' E) as KT.
  unfold X86Base.l_min_ps, rv_fmin.
  change (X86Base.of32 m) with (of32 m). change (X86Base.of32 hi) with (of32 hi).
  rewrite Nm', Nh.
  destruct (cmp_nonnan _ _ Nm1 Nh1) as [c Hc]. rewrite KT, Hc.
  unfold same_value, fp32_eq, fp32_compare.
  destruct c; simpl; left.
  - destruct (sign32 m').
    + apply cmp_swap_eq. rewrite KT. exact Hc.
    + apply cmp_refl. exact Nh1.
  - exact E.
  - apply cmp_refl. exact Nh1.
Qed.

Lemma lane_tail : forall a a' lo hi, 0 <= a -> 0 <= a' < 4294967296 -> nan_eqv a a' ->
  0 <= lo < 4294967296 -> 0 <= hi < 4294967296 -> isnan32 lo = false -> isnan32 hi = false ->
  same_value (of32 (X86Base.l_min_ps (X86Base.l_max_ps a lo) hi)) (of32 (rv_fmin (rv_fmax a' lo) hi)).
Proof.
  intros a a' lo hi Ha Ha' Hn Hlo Hhi Nlo Nhi.
  destruct (max_rel a a' lo Ha Ha' Hn Hlo Nlo) as (R1 & R2 & R3 & R4 & R5).
  apply min_rel; assumption.
Qed.

Lemma lane_tail_bits : forall a a' lo hi, 0 <= a -> 0 <= a' < 4294967296 -> nan_eqv a a' ->
  0 <= lo < 4294967296 -> 0 <= hi < 4294967296 -> isnan32 lo = false -> isnan32 hi = false ->
  same_value (fp32_of_bits (X86Base.l_min_ps (X86Base.l_max_ps a lo) hi))
             (fp32_of_bits (rv_fmin (rv_fmax a' lo) hi)).
Proof.
  intros a a' lo hi Ha Ha' Hn Hlo Hhi Nlo Nhi.
  pose proof (lane_tail a a' lo hi Ha Ha' Hn Hlo Hhi Nlo Nhi) as T.
  unfold of32 in T. exact T.
Qed.

Lemma ref_lane_unfold : forall x s b lo hi,
  ref_lane x s b lo hi = rv_fmin (rv_fmax (rv_fadd (rv_fmul x s) b) lo) hi.
Proof. intros. reflexivity. Qed.

Lemma x86_chain : forall x s b R1 R2, 0 <= x < 4294967296 -> 0 <= s < 4294967296 -> 0 <= b < 4294967296 ->
  X86Base.ok_mul_ps x s R1 -> X86Base.ok_add_ps R1 b R2 ->
  0 <= R2 /\ nan_eqv R2 (rv_fadd (rv_fmul x s) b).
Proof.
  intros x s b R1 R2 Hx Hs Hb Hm Ha.
  destruct (mul_step x s R1 ltac:(lia) ltac:(lia) Hm) as [M1 M2].
  exact (add_step R1 (rv_fmul x s) b M1 (rv_fmul_range x s) ltac:(lia) M2 R2 Ha).
Qed.

Lemma x86_lane_related : forall x s b lo hi R1 R2 : Z,
  0 <= x < 4294967296 -> 0 <= s < 4294967296 -> 0 <= b < 4294967296 ->
  0 <= lo < 4294967296 -> 0 <= hi < 4294967296 ->
  X86Base.isnan32 lo = false -> X86Base.isnan32 hi = false ->
  X86Base.ok_mul_ps x s R1 ->
  X86Base.ok_add_ps R1 b R2 ->
  same_value (fp32_of_bits (X86Base.l_min_ps (X86Base.l_max_ps R2 lo) hi))
             (fp32_of_bits (ref_lane x s b lo hi)).
Proof.
  intros x s b lo hi R1 R2 Hx Hs Hb Hlo Hhi Nlo Nhi Hm Ha.
  rewrite (isnan_x86_rv lo ltac:(lia)) in Nlo. rewrite (isnan_x86_rv hi ltac:(lia)) in Nhi.
  destruct (x86_chain x s b R1 R2 Hx Hs Hb Hm Ha) as [A1 A2].
  rewrite ref_lane_unfold.
  exact (lane_tail_bits R2 _ lo hi A1 (rv_fadd_range _ _) A2 Hlo Hhi Nlo Nhi).
Qed.

(* ---------------------------------------------------------------- exactness of the final result *)
Lemma core_mul_comm : forall a b, X86Base.core_mul a b = X86Base.core_mul b a.
Proof.
  intros a b. unfold X86Base.core_mul. unfold Binary.Bmult.
  match goal with |- X86Base.bits32 (Binary.BSN2B _ _ _ ?z1) = X86Base.bits32 (Binary.BSN2B _ _ _ ?z2) =>
    assert (E : z1 = z2) by exact (BSN_Bmult_comm _ _); rewrite E end.
  reflexivity.
Qed.

Lemma core_add_comm : forall a b, X86Base.core_add a b = X86Base.core_add b a.
Proof.
  intros a b. unfold X86Base.core_add. unfold Binary.Bplus.
  match goal with |- X86Base.bits32 (Binary.BSN2B _ _ _ ?z1) = X86Base.bits32 (Binary.BSN2B _ _ _ ?z2) =>
    assert (E : z1 = z2) by exact (BSN_Bplus_comm _ _); rewrite E end.
  reflexivity.
Qed.

Lemma l_mul_facts : forall x s, 0 <= x -> 0 <= s ->
  0 <= X86Base.l_mul_ps x s /\ (isnan32 x = true \/ isnan32 s = true -> isnan32 (X86Base.l_mul_ps x s) = true).
Proof.
  intros x s Hx Hs. unfold X86Base.l_mul_ps, X86Base.nan2.
  rewrite (isnan_x86_rv x Hx), (isnan_x86_rv s Hs).
  destruct (isnan32 x) eqn:Ex.
  - destruct (quiet_nan x Hx Ex) as [Q1 Q2]. split; [exact Q1 | intros _; exact Q2].
  - destruct (isnan32 s) eqn:Es.
    + destruct (quiet_nan s Hs Es) as [Q1 Q2]. split; [exact Q1 | intros _; exact Q2].
    + split; [apply core_nonneg_mul | intros [H|H]; congruence].
Qed.

Lemma l_add_facts : forall x s, 0 <= x -> 0 <= s ->
  0 <= X86Base.l_add_ps x s /\ (isnan32 x = true \/ isnan32 s = true -> isnan32 (X86Base.l_add_ps x s) = true).
Proof.
  intros x s Hx Hs. unfold X86Base.l_add_ps, X86Base.nan2.
  rewrite (isnan_x86_rv x Hx), (isnan_x86_rv s Hs).
  destruct (isnan32 x) eqn:Ex.
  - destruct (quiet_nan x Hx Ex) as [Q1 Q2]. split; [exact Q1 | intros _; exact Q2].
  - destruct (isnan32 s) eqn:Es.
    + destruct (quiet_nan s Hs Es) as [Q1 Q2]. split; [exact Q1 | intros _; exact Q2].
    + split; [apply core_nonneg_add | intros [H|H]; congruence].
Qed.

Lemma l_mul_comm_nonnan : forall x s, 0 <= x -> 0 <= s -> isnan32 x = false -> isnan32 s = false ->
  X86Base.l_mul_ps s x = X86Base.l_mul_ps x s.
Proof.
  intros x s Hx Hs Nx Ns. unfold X86Base.l_mul_ps, X86Base.nan2.
  rewrite (isnan_x86_rv x Hx), (isnan_x86_rv s Hs), Nx, Ns. apply core_mul_comm.
Qed.

Lemma l_add_comm_nonnan : forall x s, 0 <= x -> 0 <= s -> isnan32 x = false -> isnan32 s = false ->
  X86Base.l_add_ps s x = X86Base.l_add_ps x s.
Proof.
  intros x s Hx Hs Nx Ns. unfold X86Base.l_add_ps, X86Base.nan2.
  rewrite (isnan_x86_rv x Hx), (isnan_x86_rv s Hs), Nx, Ns. apply core_add_comm.
Qed.

Lemma mul_exact : forall x s R1, 0 <= x -> 0 <= s -> X86Base.ok_mul_ps x s R1 ->
  0 <= R1 /\ nan_eqv R1 (X86Base.l_mul_ps x s).
Proof.
  intros x s R1 Hx Hs [H|H]; rewrite H.
  - destruct (l_mul_facts x s Hx Hs) as [F1 F2]. split; [exact F1 | apply nan_eqv_refl].
  - destruct (l_mul_facts s x Hs Hx) as [F1 F2]. destruct (l_mul_facts x s Hx Hs) as [G1 G2].
    split; [exact F1|].
    destruct (isnan32 x) eqn:Ex.
    + right. split; [apply F2; tauto | apply G2; tauto].
    + destruct (isnan32 s) eqn:Es.
      * right. split; [apply F2; tauto | apply G2; tauto].
      * left. apply l_mul_comm_nonnan; assumption.
Qed.

Lemma add_exact : forall R1 R1' b, 0 <= R1 -> 0 <= R1' -> 0 <= b -> nan_eqv R1 R1' ->
  forall R2, X86Base.ok_add_ps R1 b R2 -> 0 <= R2 /\ nan_eqv R2 (X86Base.l_add_ps R1' b).
Proof.
  intros R1 R1' b H1 H1' Hb Hn R2 [H|H]; rewrite H.
  - destruct (l_add_facts R1 b H1 Hb) as [F1 F2]. destruct (l_add_facts R1' b H1' Hb) as [G1 G2].
    split; [exact F1|].
    destruct Hn as [Hn|[Hn Hn']]; [subst; apply nan_eqv_refl | right; split; [apply F2; tauto | apply G2; tauto]].
  - destruct (l_add_facts b R1 Hb H1) as [F1 F2]. destruct (l_add_facts R1' b H1' Hb) as [G1 G2].
    split; [exact F1|].
    destruct Hn as [Hn|[Hn Hn']].
    + subst R1'. destruct (isnan32 R1) eqn:E1.
      * right. split; [apply F2; tauto | apply G2; tauto].
      * destruct (isnan32 b) eqn:E2.
        -- right. split; [apply F2; tauto | apply G2; tauto].
        -- left. apply l_add_comm_nonnan; assumption.
    + right. split; [apply F2; tauto | apply G2; tauto].
Qed.

Lemma l_max_nan_l : forall a lo, 0 <= a -> isnan32 a = true -> X86Base.l_max_ps a lo = lo.
Proof.
  intros a lo Ha H. unfold X86Base.l_max_ps.
  rewrite (cmp_nan_l (X86Base.of32 a) (X86Base.of32 lo) (isnan_true_nan a Ha H)). reflexivity.
Qed.

Lemma x86_final_exact : forall x s b lo hi R1 R2 : Z,
  0 <= x < 4294967296 -> 0 <= s < 4294967296 -> 0 <= b < 4294967296 ->
  0 <= lo < 4294967296 -> 0 <= hi < 4294967296 ->
  X86Base.isnan32 lo = false ->
  X86Base.ok_mul_ps x s R1 -> X86Base.ok_add_ps R1 b R2 ->
  X86Base.l_min_ps (X86Base.l_max_ps R2 lo) hi
  = X86Base.l_min_ps (X86Base.l_max_ps (X86Base.l_add_ps (X86Base.l_mul_ps x s) b) lo) hi.
Proof.
  intros x s b lo hi R1 R2 Hx Hs Hb Hlo Hhi Nlo Hm Ha.
  destruct (mul_exact x s R1 ltac:(lia) ltac:(lia) Hm) as [M1 M2].
  destruct (l_mul_facts x s ltac:(lia) ltac:(lia)) as [G1 _].
  destruct (add_exact R1 (X86Base.l_mul_ps x s) b M1 G1 ltac:(lia) M2 R2 Ha) as [A1 A2].
  destruct (l_add_facts (X86Base.l_mul_ps x s) b G1 ltac:(lia)) as [B1 _].
  destruct A2 as [E|[N1 N2]].
  - rewrite E. reflexivity.
  - rewrite (l_max_nan_l R2 lo A1 N1), (l_max_nan_l _ lo B1 N2). reflexivity.
Qed.

Lemma x86_lane_related_exact : forall x s b lo hi : Z,
  0 <= x < 4294967296 -> 0 <= s < 4294967296 -> 0 <= b < 4294967296 ->
  0 <= lo < 4294967296 -> 0 <= hi < 4294967296 ->
  X86Base.isnan32 lo = false -> X86Base.isnan32 hi = false ->
  same_value (fp32_of_bits (X86Base.l_min_ps (X86Base.l_max_ps (X86Base.l_add_ps (X86Base.l_mul_ps x s) b) lo) hi))
             (fp32_of_bits (ref_lane x s b lo hi)).
Proof.
  intros x s b lo hi Hx Hs Hb Hlo Hhi Nlo Nhi.
  apply (x86_lane_related x s b lo hi (X86Base.l_mul_ps x s) (X86Base.l_add_ps (X86Base.l_mul_ps x s) b)
           Hx Hs Hb Hlo Hhi Nlo Nhi).
  - left. reflexivity.
  - left. reflexivity.
Qed.

Print Assumptions x86_lane_related.
Print Assumptions x86_final_exact.
Print Assumptions x86_lane_related_exact.
