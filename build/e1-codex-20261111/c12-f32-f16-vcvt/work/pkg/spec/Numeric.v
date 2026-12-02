(* Generic arithmetic lemmas used to discharge the FMA/two-rounding bridge.
   Their hypotheses are internal obligations, not input-domain restrictions. *)
From Coq Require Import ZArith Lia Lra Reals.
From Flocq.Core Require Import Core.
From Flocq.IEEE754 Require Import BinarySingleNaN Binary.
From SimpleC.SL Require Import FloatLib.
From VektoRvv Require Import RvvModel.
From NeonLib Require Import NeonLib NeonLibFacts.
From C12 Require Import Literals.
Local Open Scope R_scope.
Local Instance c12_valid_fexp32 : Valid_exp fexp32.
Proof. unfold fexp32;apply (@FLT_exp_valid (-149) 24 ltac:(constructor;lia)). Qed.
Local Instance c12_valid_round_ne : Valid_rnd (round_mode mode_NE).
Proof. apply valid_rnd_round_mode. Qed.

Lemma c12_format_shift_up : forall x k, (0<=k)%Z ->
 generic_format radix2 fexp32 x -> generic_format radix2 fexp32 (x*bpow radix2 k).
Proof.
 intros x k Hk Hx. unfold fexp32 in *.
 apply (@FLT_format_generic radix2 (-149) 24 ltac:(constructor;lia)) in Hx.
 destruct Hx as [[m e] E Hm He].
 apply generic_format_FLT.
 refine (FLT_spec _ _ _ _ (Float radix2 m (e+k)) _ _ _).
 - rewrite E. unfold F2R;cbn. rewrite Rmult_assoc,<-bpow_plus. reflexivity.
 - exact Hm.
 - cbn in *;lia.
 all: constructor;lia.
Qed.
Lemma c12_hi_real : Binary.B2R 24 128 f16_scale_hi = bpow radix2 112.
Proof.
 change (IZR 8388608*bpow radix2 89=bpow radix2 112).
 change (bpow radix2 23*bpow radix2 89=bpow radix2 112).
 rewrite <- bpow_plus. reflexivity.
Qed.
Lemma c12_lo_real : Binary.B2R 24 128 f16_scale_lo = bpow radix2 (-110).
Proof.
 change (IZR 8388608*bpow radix2 (-133)=bpow radix2 (-110)).
 change (bpow radix2 23*bpow radix2 (-133)=bpow radix2 (-110)).
 rewrite <- bpow_plus. reflexivity.
Qed.
Lemma c12_finite_strict_of_nonzero : forall (x:fp32),
 Binary.is_finite 24 128 x=true -> Binary.B2R 24 128 x<>0 ->
 Binary.is_finite_strict 24 128 x=true.
Proof. intros [s|s|s p Hp|s m e Hme];cbn;intros;try reflexivity;congruence. Qed.

Lemma c12_fma_unfused_exact : forall (x y z p:fp32),
 Binary.is_finite 24 128 x=true -> Binary.is_finite 24 128 y=true ->
 Binary.is_finite 24 128 z=true -> Binary.is_finite 24 128 p=true ->
 Binary.B2R 24 128 p = Binary.B2R 24 128 x*Binary.B2R 24 128 y ->
 Rabs (rounded32 mode_NE (Binary.B2R 24 128 p + Binary.B2R 24 128 z)) < bpow radix2 128 ->
 rounded32 mode_NE (Binary.B2R 24 128 p + Binary.B2R 24 128 z)<>0 ->
 Binary.Bfma 24 128 eq_refl eq_refl rv_nan3 mode_NE x y z = fp32_add p z.
Proof.
 intros x y z p Hx Hy Hz Hp E Bound NZ.
 pose proof (Binary.Bfma_correct 24 128 eq_refl eq_refl rv_nan3 mode_NE x y z Hx Hy Hz) as HF.
 pose proof (Binary.Bplus_correct 24 128 eq_refl eq_refl fp32_binary_nan mode_NE p z Hp Hz) as HA.
 cbv zeta in HF. rewrite <- E in HF.
 change (Rabs (round radix2 (FLT_exp (-149) 24) (round_mode mode_NE) (Binary.B2R 24 128 p+Binary.B2R 24 128 z)) < bpow radix2 128) in Bound.
 rewrite Rlt_bool_true in HF,HA by exact Bound.
 destruct HF as [RF [FF SF]]. destruct HA as [RA [FA SA]].
 unfold fp32_add. apply Binary.B2R_inj.
 - apply c12_finite_strict_of_nonzero;[exact FF|]. rewrite RF. exact NZ.
 - apply c12_finite_strict_of_nonzero;[exact FA|]. rewrite RA. exact NZ.
 - rewrite RF,RA. reflexivity.
Qed.
Print Assumptions c12_format_shift_up.
Print Assumptions c12_hi_real.
Print Assumptions c12_lo_real.
Print Assumptions c12_fma_unfused_exact.

Lemma c12_bmult_snan_comm : forall (x y:BinarySingleNaN.binary_float 24 128),
 @BinarySingleNaN.Bmult 24 128 eq_refl eq_refl mode_NE x y =
 @BinarySingleNaN.Bmult 24 128 eq_refl eq_refl mode_NE y x.
Proof.
 intros [sx|sx| |sx mx ex Hx] [sy|sy| |sy my ey Hy];
 apply BinarySingleNaN.B2SF_inj;cbn [BinarySingleNaN.Bmult];
 try rewrite !BinarySingleNaN.B2SF_SF2B;
 try rewrite Bool.xorb_comm;try reflexivity.
 rewrite (Pos.mul_comm mx my),(Z.add_comm ex ey). reflexivity.
Qed.
Lemma c12_bplus_snan_comm : forall (x y:BinarySingleNaN.binary_float 24 128),
 @BinarySingleNaN.Bplus 24 128 eq_refl eq_refl mode_NE x y =
 @BinarySingleNaN.Bplus 24 128 eq_refl eq_refl mode_NE y x.
Proof.
 intros [sx|sx| |sx mx ex Hx] [sy|sy| |sy my ey Hy];
 cbn [BinarySingleNaN.Bplus];try reflexivity;
 try (destruct sx,sy;reflexivity).
 rewrite (Z.min_comm ex ey). unfold BinarySingleNaN.Fplus_naive.
 rewrite Z.add_comm. reflexivity.
Qed.
Lemma c12_fp32_mul_comm : forall x y, fp32_mul x y=fp32_mul y x.
Proof. intros. unfold fp32_mul,Binary.Bmult,fp32_binary_nan. rewrite c12_bmult_snan_comm. reflexivity. Qed.
Lemma c12_fp32_add_comm : forall x y, fp32_add x y=fp32_add y x.
Proof. intros. unfold fp32_add,Binary.Bplus,fp32_binary_nan. rewrite c12_bplus_snan_comm. reflexivity. Qed.
Print Assumptions c12_fp32_mul_comm.
Print Assumptions c12_fp32_add_comm.

Lemma c12_nl_fbin_comm_l : forall (f:fp32->fp32->fp32),
 (forall x y, f x y=f y x) -> forall x y, isnan x=false ->
 nl_fbin f x y=nl_fbin f y x.
Proof.
 intros f C x y Hx. unfold nl_fbin,nl_procnan.
 rewrite Hx,(issnan_nonnan x Hx).
 destruct (issnan y);[reflexivity|]. destruct (isnan y);[reflexivity|].
 rewrite C. reflexivity.
Qed.
Lemma c12_nl_fmul_comm : forall x y, isnan x=false \/ isnan y=false ->
 nl_fmul x y=nl_fmul y x.
Proof.
 intros x y [Hx|Hy];unfold nl_fmul.
 - apply c12_nl_fbin_comm_l;[exact c12_fp32_mul_comm|exact Hx].
 - symmetry. apply c12_nl_fbin_comm_l;[exact c12_fp32_mul_comm|exact Hy].
Qed.
Lemma c12_nl_fadd_comm : forall x y, isnan x=false \/ isnan y=false ->
 nl_fadd x y=nl_fadd y x.
Proof.
 intros x y [Hx|Hy];unfold nl_fadd.
 - apply c12_nl_fbin_comm_l;[exact c12_fp32_add_comm|exact Hx].
 - symmetry. apply c12_nl_fbin_comm_l;[exact c12_fp32_add_comm|exact Hy].
Qed.
Print Assumptions c12_nl_fmul_comm.
Print Assumptions c12_nl_fadd_comm.

Lemma c12_vmul_const_comm : forall X c,
 isnan (NeonLib.bits32 c)=false ->
 n_vmulq_f32 X (n_vdupq_n_f32 c)=n_vmulq_f32 (n_vdupq_n_f32 c) X.
Proof.
 intros X c Hc. unfold n_vmulq_f32,NeonLib.map2.
 apply ngen_ext;intros j Hj. apply c12_nl_fmul_comm. right.
 unfold lane,n_vdupq_n_f32,rep. rewrite Znth_ngen by lia. exact Hc.
Qed.
Lemma c12_vmul_const_rel : forall X c R,
 isnan (NeonLib.bits32 c)=false -> n_vmulq_f32_rel X (n_vdupq_n_f32 c) R ->
 R=n_vmulq_f32 X (n_vdupq_n_f32 c).
Proof.
 intros X c R Hc H. apply n_vmulq_f32_rel_iff in H.
 destruct H as [H|H];[exact H|]. rewrite H. symmetry;apply c12_vmul_const_comm;exact Hc.
Qed.
Lemma c12_vadd_nonnan_comm : forall X Y,
 (forall j,(0<=j<4)%Z -> isnan (lane j Y)=false) ->
 n_vaddq_f32 X Y=n_vaddq_f32 Y X.
Proof.
 intros X Y H. unfold n_vaddq_f32,NeonLib.map2.
 apply ngen_ext;intros j Hj. apply c12_nl_fadd_comm. right;apply H;exact Hj.
Qed.
Lemma c12_vadd_nonnan_rel : forall X Y R,
 (forall j,(0<=j<4)%Z -> isnan (lane j Y)=false) -> n_vaddq_f32_rel X Y R ->
 R=n_vaddq_f32 X Y.
Proof.
 intros X Y R Hn H. apply n_vaddq_f32_rel_iff in H.
 destruct H as [H|H];[exact H|]. rewrite H. symmetry;apply c12_vadd_nonnan_comm;exact Hn.
Qed.
Print Assumptions c12_vmul_const_rel.
Print Assumptions c12_vadd_nonnan_rel.

Lemma c12_multiply_exact32 : forall
 (nan:fp32->fp32->{r:fp32 | Binary.is_nan 24 128 r=true}) (x y:fp32),
 Binary.is_finite 24 128 x=true -> Binary.is_finite 24 128 y=true ->
 generic_format radix2 fexp32 (Binary.B2R 24 128 x*Binary.B2R 24 128 y) ->
 Rabs (Binary.B2R 24 128 x*Binary.B2R 24 128 y)<bpow radix2 128 ->
 Binary.B2R 24 128 (Binary.Bmult 24 128 eq_refl eq_refl nan mode_NE x y)=
  Binary.B2R 24 128 x*Binary.B2R 24 128 y /\
 Binary.is_finite 24 128 (Binary.Bmult 24 128 eq_refl eq_refl nan mode_NE x y)=true.
Proof.
 intros nan x y Hx Hy Hformat Hbound.
 pose proof (Binary.Bmult_correct 24 128 eq_refl eq_refl nan mode_NE x y) as H.
 assert (E:round radix2 fexp32 (round_mode mode_NE) (Binary.B2R 24 128 x*Binary.B2R 24 128 y)=
  Binary.B2R 24 128 x*Binary.B2R 24 128 y).
 { apply round_generic;[apply valid_rnd_round_mode|exact Hformat]. }
 change (round radix2 (SpecFloat.fexp 24 128) (round_mode mode_NE) (Binary.B2R 24 128 x*Binary.B2R 24 128 y)=Binary.B2R 24 128 x*Binary.B2R 24 128 y) in E.
 rewrite E,Rlt_bool_true in H by exact Hbound.
 destruct H as [HR [HF HS]]. rewrite Hx,Hy in HF. split;assumption.
Qed.
Lemma c12_hi_multiply_exact32 : forall
 (nan:fp32->fp32->{r:fp32 | Binary.is_nan 24 128 r=true}) (x:fp32),
 Binary.is_finite 24 128 x=true ->
 Rabs (Binary.B2R 24 128 x*bpow radix2 112)<bpow radix2 128 ->
 Binary.B2R 24 128 (Binary.Bmult 24 128 eq_refl eq_refl nan mode_NE x f16_scale_hi)=
  Binary.B2R 24 128 x*bpow radix2 112 /\
 Binary.is_finite 24 128 (Binary.Bmult 24 128 eq_refl eq_refl nan mode_NE x f16_scale_hi)=true.
Proof.
 intros nan x Hx Hbound. rewrite <- c12_hi_real.
 apply c12_multiply_exact32;[exact Hx|reflexivity| |now rewrite c12_hi_real].
 rewrite c12_hi_real. apply c12_format_shift_up;[lia|]. apply Binary.generic_format_B2R.
Qed.
Print Assumptions c12_multiply_exact32.
Print Assumptions c12_hi_multiply_exact32.

Lemma c12_low_multiply_exact32 : forall
 (nan:fp32->fp32->{r:fp32 | Binary.is_nan 24 128 r=true}) (x y:fp32),
 Binary.is_finite 24 128 x=true -> Binary.is_finite 24 128 y=true ->
 Binary.B2R 24 128 y=Binary.B2R 24 128 x*bpow radix2 112 ->
 Rabs (Binary.B2R 24 128 x*bpow radix2 112)<bpow radix2 128 ->
 Binary.B2R 24 128 (Binary.Bmult 24 128 eq_refl eq_refl nan mode_NE y f16_scale_lo)=
  Binary.B2R 24 128 x*bpow radix2 2 /\
 Binary.is_finite 24 128 (Binary.Bmult 24 128 eq_refl eq_refl nan mode_NE y f16_scale_lo)=true.
Proof.
 intros nan x y Hx Hy Ey Bound.
 assert (E:Binary.B2R 24 128 y*Binary.B2R 24 128 f16_scale_lo=Binary.B2R 24 128 x*bpow radix2 2).
 { rewrite Ey,c12_lo_real,Rmult_assoc,<-bpow_plus. reflexivity. }
 assert (Small:Rabs (Binary.B2R 24 128 x*bpow radix2 2)<bpow radix2 18).
 { rewrite Rabs_mult,(Rabs_pos_eq (bpow radix2 2)) by apply bpow_ge_0.
   apply (Rmult_lt_reg_r (bpow radix2 110));[apply bpow_gt_0|].
   rewrite Rmult_assoc,<-!bpow_plus.
   rewrite Rabs_mult,(Rabs_pos_eq (bpow radix2 112)) in Bound by apply bpow_ge_0.
   exact Bound. }
 rewrite <- E. apply c12_multiply_exact32;[exact Hy|reflexivity| |].
 - rewrite E. apply c12_format_shift_up;[lia|]. apply Binary.generic_format_B2R.
 - rewrite E. eapply Rlt_trans;[exact Small|]. apply bpow_lt;lia.
Qed.
Lemma c12_round_small_positive : forall r,
 2<=r<=bpow radix2 33 ->
 Rabs (rounded32 mode_NE r)<bpow radix2 128 /\ rounded32 mode_NE r<>0.
Proof.
 intros r [L U].
 assert (Low:round radix2 fexp32 (round_mode mode_NE) 2=2).
 { apply round_generic;[apply valid_rnd_round_mode|].
   change (generic_format radix2 fexp32 (bpow radix2 1)).
   apply generic_format_bpow. unfold fexp32,FLT_exp;cbn;lia. }
 assert (High:round radix2 fexp32 (round_mode mode_NE) (bpow radix2 33)=bpow radix2 33).
 { apply round_generic;[apply valid_rnd_round_mode|].
   apply generic_format_bpow. unfold fexp32,FLT_exp;cbn;lia. }
 pose proof (round_le radix2 fexp32 (round_mode mode_NE) 2 r L) as LR.
 pose proof (round_le radix2 fexp32 (round_mode mode_NE) r (bpow radix2 33) U) as UR.
 rewrite Low in LR. rewrite High in UR.
 unfold rounded32. split.
 - rewrite Rabs_pos_eq by lra. eapply Rle_lt_trans;[exact UR|]. apply bpow_lt;lia.
 - lra.
Qed.
Print Assumptions c12_low_multiply_exact32.
Print Assumptions c12_round_small_positive.

Lemma c12_exp_mask_fraction : forall z,
 (Z.land z 2139095040 mod 8388608=0)%Z.
Proof.
 intros z. change (Z.land z 2139095040 mod 2^23=0)%Z.
 rewrite <- Z.land_ones by lia. rewrite <- Z.land_assoc.
 change (Z.land z 0=0)%Z. apply Z.land_0_r.
Qed.
Lemma c12_bias_nonnan : forall z,
 isnan (Z.max (Z.land z 2139095040) 1073741824)=false.
Proof.
 intros z.
 assert (E:fman (Z.max (Z.land z 2139095040) 1073741824)=0%Z).
 { unfold fman. destruct (Z_le_gt_dec (Z.land z 2139095040) 1073741824).
   - rewrite Z.max_r by lia. reflexivity.
   - rewrite Z.max_l by lia. apply c12_exp_mask_fraction. }
 unfold isnan. rewrite E. destruct (Z.eqb (NeonLib.fexp (Z.max (Z.land z 2139095040) 1073741824)) 255);reflexivity.
Qed.
Lemma c12_vbias_nonnan : forall X j,(0<=j<4)%Z ->
 isnan (lane j (n_vmaxq_u32
   (n_vandq_u32 (n_vaddq_u32 X (n_vdupq_n_u32 125829120))
     (n_vdupq_n_u32 2139095040)) (n_vdupq_n_u32 1073741824)))=false.
Proof.
 intros X j Hj. unfold lane,n_vmaxq_u32,n_vandq_u32,n_vaddq_u32,n_vdupq_n_u32,NeonLib.map2,rep.
 repeat progress (unfold lane;repeat rewrite Znth_ngen by lia). apply c12_bias_nonnan.
Qed.
Print Assumptions c12_bias_nonnan.
Print Assumptions c12_vbias_nonnan.

Lemma c12_Rlt_bool_true_inv : forall x y, Rlt_bool x y=true -> x<y.
Proof. intros x y H;pose proof (Rlt_bool_spec x y) as T;rewrite H in T;inversion T;assumption. Qed.

Lemma c12_fma_exact_positive : forall (x y z p:fp32),
 Binary.is_finite 24 128 x=true -> Binary.is_finite 24 128 y=true ->
 Binary.is_finite 24 128 z=true -> Binary.is_finite 24 128 p=true ->
 Binary.Bsign 24 128 z=false ->
 0<=Binary.B2R 24 128 p -> 2<=Binary.B2R 24 128 z ->
 Binary.B2R 24 128 p=Binary.B2R 24 128 x*Binary.B2R 24 128 y ->
 Binary.Bfma 24 128 eq_refl eq_refl rv_nan3 mode_NE x y z=fp32_add p z.
Proof.
 intros x y z p Hx Hy Hz Hp Sz Ppos Zpos E.
 pose proof (Binary.Bfma_correct 24 128 eq_refl eq_refl rv_nan3 mode_NE x y z Hx Hy Hz) as HF.
 pose proof (Binary.Bplus_correct 24 128 eq_refl eq_refl fp32_binary_nan mode_NE p z Hp Hz) as HA.
 cbv zeta in HF. rewrite <- E in HF.
 assert (Low:round radix2 fexp32 (round_mode mode_NE) 2=2).
 { apply round_generic;[apply valid_rnd_round_mode|].
   change (generic_format radix2 fexp32 (bpow radix2 1)).
   apply generic_format_bpow. unfold fexp32,FLT_exp;cbn;lia. }
 pose proof (round_le radix2 fexp32 (round_mode mode_NE) 2 (Binary.B2R 24 128 p+Binary.B2R 24 128 z) ltac:(lra)) as LR.
 rewrite Low in LR.
 destruct (Rlt_bool (Rabs (round radix2 (SpecFloat.fexp 24 128) (round_mode mode_NE)
  (Binary.B2R 24 128 p+Binary.B2R 24 128 z))) (bpow radix2 128)) eqn:B.
 - eapply c12_fma_unfused_exact;try eassumption.
   + apply c12_Rlt_bool_true_inv in B. exact B.
   + unfold rounded32. lra.
 - destruct HA as [HA S].
   unfold fp32_add. apply Binary.B2FF_inj. rewrite HF,HA.
   rewrite S,Sz. rewrite Rlt_bool_false by lra. reflexivity.
Qed.
Print Assumptions c12_fma_exact_positive.
