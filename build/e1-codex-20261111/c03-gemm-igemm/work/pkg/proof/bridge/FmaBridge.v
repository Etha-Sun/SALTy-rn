(* Functional bridge for the unified fused lane operations. No private
   intrinsic contract and no C-body correctness claim is introduced. *)
From Coq Require Import ZArith Reals List Bool Lia SpecFloat.
From Flocq Require Import Core.Core Calc.Operations IEEE754.Binary IEEE754.BinarySingleNaN.
From SimpleC.SL Require Import FloatLib.
From NeonLib Require Import NeonLib.
From VektoRvv Require Import RvvModel RvvNan.
From C03Bridge Require Import FloatOrder FloatOrderChecked ClampBridge DomainAudit RepairBridge.
Local Open Scope Z_scope.

Lemma finite_real_observed : forall (x y : fp32),
  Binary.is_finite 24 128 x=true -> Binary.is_finite 24 128 y=true ->
  Binary.B2R 24 128 x=Binary.B2R 24 128 y -> observed_bits (bits32 x) (bits32 y).
Proof.
  intros x y Fx Fy E.
  destruct (Req_dec (Binary.B2R 24 128 x) 0) as [Zx|Nx].
  - assert (X : x=Binary.B754_zero 24 128 (Binary.Bsign 24 128 x)).
    { apply Binary.B2R_Bsign_inj; try assumption; cbn; auto. }
    assert (Y : y=Binary.B754_zero 24 128 (Binary.Bsign 24 128 y)).
    { apply Binary.B2R_Bsign_inj; try assumption; cbn; auto. now rewrite <- E. }
    rewrite X,Y. unfold observed_bits. right; left.
    destruct (Binary.Bsign 24 128 x), (Binary.Bsign 24 128 y); vm_compute; reflexivity.
  - assert (Sx : Binary.is_finite_strict 24 128 x=true).
    { destruct x; cbn in *; congruence. }
    assert (Sy : Binary.is_finite_strict 24 128 y=true).
    { destruct y; cbn in *; congruence. }
    assert (x=y) by (apply Binary.B2R_inj; assumption).
    subst y. left; reflexivity.
Qed.

Definition align_fma (ma ea mx ex my ey : Z) : float radix2 :=
  let ep:=ex+ey in let mp:=mx*my in let E:=Z.min ep ea in
  Float radix2 (mp*2^(ep-E)+ma*2^(ea-E)) E.
Lemma align_fma_spec : forall ma ea mx ex my ey,
  align_fma ma ea mx ex my ey =
  Operations.Fplus (Operations.Fmult (Float radix2 mx ex) (Float radix2 my ey))
                         (Float radix2 ma ea).
Proof.
  intros. unfold align_fma, Operations.Fplus, Operations.Fmult, Operations.Falign.
  destruct (Zle_bool (ex+ey) ea) eqn:L.
  - apply Zle_bool_imp_le in L. rewrite Z.min_l by assumption.
    replace (ex+ey-(ex+ey)) with 0 by lia. cbn. f_equal; ring.
  - pose proof (Zle_cases (ex+ey) ea) as Hle. rewrite L in Hle. rewrite Z.min_r by lia.
    replace (ea-ea) with 0 by lia. cbn. f_equal; ring.
Qed.
Lemma align_fma_real : forall ma ea mx ex my ey,
  F2R (align_fma ma ea mx ex my ey) =
  (F2R (Float radix2 mx ex)*F2R (Float radix2 my ey)+F2R (Float radix2 ma ea))%R.
Proof. intros. rewrite align_fma_spec, Operations.F2R_plus, Operations.F2R_mult. reflexivity. Qed.

Lemma normalized_fma_observed : forall (a x y : fp32) M E sz,
  Binary.is_finite 24 128 a=true -> Binary.is_finite 24 128 x=true ->
  Binary.is_finite 24 128 y=true ->
  F2R (Float radix2 M E) =
    (Binary.B2R 24 128 x*Binary.B2R 24 128 y+Binary.B2R 24 128 a)%R ->
  observed_bits
    (bits32 (Binary.binary_normalize 24 128 eq_refl eq_refl mode_NE M E sz))
    (bits32 (Binary.Bfma 24 128 eq_refl eq_refl rv_nan3 mode_NE x y a)).
Proof.
  intros a x y M E sz Fa Fx Fy Hreal.
  pose proof (Binary.binary_normalize_correct 24 128 eq_refl eq_refl mode_NE M E sz) as N.
  pose proof (Binary.Bfma_correct 24 128 eq_refl eq_refl rv_nan3 mode_NE x y a Fx Fy Fa) as F.
  cbv zeta in N,F. rewrite Hreal in N.
  destruct (Rlt_bool
    (Rabs (round radix2 (SpecFloat.fexp 24 128) (round_mode mode_NE)
      (Binary.B2R 24 128 x * Binary.B2R 24 128 y + Binary.B2R 24 128 a)))
    (bpow radix2 128)).
  - destruct N as [Nr [Nf _]]. destruct F as [Fr [Ff _]].
    apply finite_real_observed; try assumption. congruence.
  - assert (H : Binary.binary_normalize 24 128 eq_refl eq_refl mode_NE M E sz =
                Binary.Bfma 24 128 eq_refl eq_refl rv_nan3 mode_NE x y a).
    { apply Binary.B2FF_inj. congruence. }
    rewrite H. left; reflexivity.
Qed.

Lemma finite_decode : forall z,
  0 <= z < 4294967296 -> NeonLib.isnan z=false -> NeonLib.isinf z=false ->
  Binary.is_finite 24 128 (of32 z)=true /\
  (let '(m,e):=NeonLib.fin_me z in
    Binary.B2R 24 128 (of32 z)=F2R (Float radix2 m e)).
Proof.
  intros z Hz N I.
  destruct (decomp z Hz) as [s [ex [mx [Hs [He [Hm E]]]]]]. subst z.
  unfold NeonLib.isnan, NeonLib.isinf, NeonLib.fexp, NeonLib.fman in N,I.
  rewrite (f_ex s ex mx Hs He Hm),(f_mx s ex mx Hs He Hm) in N,I.
  assert (Hfinite : ex < 255).
  { destruct (Z.eqb_spec ex 255); [|lia].
    destruct (Z.eqb_spec mx 0); cbn in *; discriminate. }
  unfold NeonLib.fin_me, NeonLib.fexp, NeonLib.fman, NeonLib.fsgn.
  rewrite (f_ex s ex mx Hs He Hm),(f_mx s ex mx Hs He Hm),(f_sg s ex mx Hs He Hm).
  destruct (Z.eqb_spec ex 0) as [E0|E0].
  - destruct (Z.eq_dec mx 0) as [M0|M0].
    + rewrite (of32_zero s ex mx Hs He Hm E0 M0). subst mx.
      split; [reflexivity|]. destruct (s =? 1); cbn; symmetry; apply F2R_0.
    + destruct (of32_sub s ex mx Hs He Hm E0 ltac:(lia)) as [H D]. rewrite D.
      split; [reflexivity|]. cbn [Binary.B2R]. rewrite Z2Pos.id by lia.
      unfold cond_Zopp. destruct (s =? 1); reflexivity.
  - destruct (of32_norm s ex mx Hs He Hm ltac:(lia)) as [H D]. rewrite D.
    split; [reflexivity|]. cbn [Binary.B2R]. rewrite Z2Pos.id by lia.
    unfold cond_Zopp. replace (ex + -149 - 1) with (ex-150) by lia.
    destruct (s =? 1); reflexivity.
Qed.

Theorem fma_finite_bridge : forall a x y,
  0 <= a < 4294967296 -> 0 <= x < 4294967296 -> 0 <= y < 4294967296 ->
  NeonLib.isnan a=false -> NeonLib.isnan x=false -> NeonLib.isnan y=false ->
  NeonLib.isinf a=false -> NeonLib.isinf x=false -> NeonLib.isinf y=false ->
  observed_bits (NeonLib.nl_fma a x y) (rv_ffma x y a).
Proof.
  intros a x y Ha Hx Hy Na Nx Ny Ia Ix Iy.
  pose proof (finite_decode a Ha Na Ia) as [Fa Ra].
  pose proof (finite_decode x Hx Nx Ix) as [Fx Rx].
  pose proof (finite_decode y Hy Ny Iy) as [Fy Ry].
  unfold NeonLib.nl_fma, NeonLib.issnan.
  rewrite Na,Nx,Ny,Ia,Ix,Iy. cbn. rewrite !Bool.andb_false_r. cbn.
  destruct (NeonLib.fin_me x) as [mx ex] eqn:Dx.
  destruct (NeonLib.fin_me y) as [my ey] eqn:Dy.
  destruct (NeonLib.fin_me a) as [ma ea] eqn:Da.
  unfold rv_ffma. apply normalized_fma_observed; try assumption.
  change (F2R (align_fma ma ea mx ex my ey) =
    (Binary.B2R 24 128 (of32 x)*Binary.B2R 24 128 (of32 y)+Binary.B2R 24 128 (of32 a))%R).
  rewrite align_fma_real,Ra,Rx,Ry. reflexivity.
Qed.

Definition fp_isinf (f:fp32) : bool :=
  match f with Binary.B754_infinity _ _ _ => true | _ => false end.
Definition fp_iszero (f:fp32) : bool :=
  match f with Binary.B754_zero _ _ _ => true | _ => false end.
Definition sf_sign (f:spec_float) : bool :=
  match f with S754_zero s | S754_infinity s | S754_finite s _ _ => s | _ => false end.
Lemma fp_inf_sf : forall f, fp_isinf f =
  match Binary.B2SF 24 128 f with S754_infinity _ => true | _ => false end.
Proof. destruct f; reflexivity. Qed.
Lemma fp_zero_sf : forall f, fp_iszero f =
  match Binary.B2SF 24 128 f with S754_zero _ => true | _ => false end.
Proof. destruct f; reflexivity. Qed.
Lemma fp_sign_sf : forall f, Binary.is_nan 24 128 f=false ->
  Binary.Bsign 24 128 f=sf_sign (Binary.B2SF 24 128 f).
Proof. destruct f; cbn; intros; congruence. Qed.
Lemma inf_view : forall z, 0<=z<4294967296 -> NeonLib.isinf z=fp_isinf (of32 z).
Proof.
  intros z Hz. destruct (decomp z Hz) as [s [ex [mx [Hs [He [Hm E]]]]]]. subst z.
  rewrite fp_inf_sf,(decode_fields s ex mx Hs He Hm).
  unfold NeonLib.isinf,NeonLib.fexp,NeonLib.fman.
  rewrite (f_ex s ex mx Hs He Hm),(f_mx s ex mx Hs He Hm).
  unfold fields_sf. destruct (Z.eqb_spec ex 0); destruct (Z.eqb_spec ex 255);
  destruct (Z.eqb_spec mx 0); cbn; try reflexivity; lia.
Qed.
Lemma zero_view : forall z, 0<=z<4294967296 -> NeonLib.iszero z=fp_iszero (of32 z).
Proof.
  intros z Hz. destruct (decomp z Hz) as [s [ex [mx [Hs [He [Hm E]]]]]]. subst z.
  rewrite fp_zero_sf,(decode_fields s ex mx Hs He Hm).
  unfold NeonLib.iszero. rewrite (f_u31 s ex mx Hs He Hm).
  unfold fields_sf. destruct (Z.eqb_spec ex 0); destruct (Z.eqb_spec ex 255);
  destruct (Z.eqb_spec mx 0); destruct (Z.eqb_spec (ex*8388608+mx) 0);
  cbn; try reflexivity; lia.
Qed.
Lemma fp_sign_view : forall z, 0<=z<4294967296 -> NeonLib.isnan z=false ->
  NeonLib.fsgn z=Binary.Bsign 24 128 (of32 z).
Proof.
  intros z Hz Nz.
  assert (N : Binary.is_nan 24 128 (of32 z)=false).
  { rewrite <- (isnan_bit_view z Hz), <- (nan_views z ltac:(lia)). exact Nz. }
  rewrite (fp_sign_sf (of32 z) N).
  destruct (decomp z Hz) as [s [ex [mx [Hs [He [Hm E]]]]]]. subst z.
  rewrite (decode_fields s ex mx Hs He Hm).
  unfold NeonLib.fsgn. rewrite (f_sg s ex mx Hs He Hm).
  unfold NeonLib.isnan, NeonLib.fexp,NeonLib.fman in Nz.
  rewrite (f_ex s ex mx Hs He Hm),(f_mx s ex mx Hs He Hm) in Nz.
  unfold fields_sf. destruct (Z.eqb_spec ex 0); destruct (Z.eqb_spec ex 255);
  destruct (Z.eqb_spec mx 0); cbn in *; try reflexivity; try discriminate; lia.
Qed.

Lemma quiet_snan : forall z, 0<=z<4294967296 -> NeonLib.issnan z=true ->
  NeonLib.isnan (NeonLib.quiet z)=true.
Proof.
  intros z Hz Sz. unfold NeonLib.issnan in Sz. apply andb_true_iff in Sz.
  destruct Sz as [Nz _]. rewrite (nan_views z ltac:(lia)) in Nz.
  destruct (quiet_nan z Hz Nz) as [Hr Nr]. now rewrite nan_views by lia.
Qed.
Lemma neon_fma_nan : forall a x y,
  0<=a<4294967296 -> 0<=x<4294967296 -> 0<=y<4294967296 ->
  (NeonLib.isnan a=true \/ NeonLib.isnan x=true \/ NeonLib.isnan y=true) ->
  NeonLib.isnan (NeonLib.nl_fma a x y)=true.
Proof.
  intros a x y Ha Hx Hy N. unfold NeonLib.nl_fma.
  destruct (NeonLib.issnan a) eqn:Sa; [now apply quiet_snan|].
  destruct (NeonLib.issnan x) eqn:Sx; [now apply quiet_snan|].
  destruct (NeonLib.issnan y) eqn:Sy; [now apply quiet_snan|].
  destruct (NeonLib.isnan a) eqn:Na.
  - cbn. destruct ((NeonLib.isinf x && NeonLib.iszero y) || (NeonLib.iszero x && NeonLib.isinf y)); [reflexivity|exact Na].
  - cbn. destruct (NeonLib.isnan x) eqn:Nx; [exact Nx|].
    destruct (NeonLib.isnan y) eqn:Ny; [exact Ny|]. intuition discriminate.
Qed.
Lemma rvv_fma_nan : forall a x y,
  0<=a<4294967296 -> 0<=x<4294967296 -> 0<=y<4294967296 ->
  (NeonLib.isnan a=true \/ NeonLib.isnan x=true \/ NeonLib.isnan y=true) ->
  isnan32 (rv_ffma x y a)=true.
Proof.
  intros a x y Ha Hx Hy N.
  assert (Na : NeonLib.isnan a=Binary.is_nan 24 128 (of32 a))
    by now rewrite nan_views, isnan_bit_view by lia.
  assert (Nx : NeonLib.isnan x=Binary.is_nan 24 128 (of32 x))
    by now rewrite nan_views, isnan_bit_view by lia.
  assert (Ny : NeonLib.isnan y=Binary.is_nan 24 128 (of32 y))
    by now rewrite nan_views, isnan_bit_view by lia.
  rewrite Na,Nx,Ny in N. unfold rv_ffma. apply nan_bits_isnan32.
  destruct N as [N|[N|N]].
  - destruct (of32 a); try discriminate N; destruct (of32 x), (of32 y); reflexivity.
  - destruct (of32 x); try discriminate N; destruct (of32 a), (of32 y); reflexivity.
  - destruct (of32 y); try discriminate N; destruct (of32 a), (of32 x); reflexivity.
Qed.

Lemma fma_nonfinite_equal : forall a x y,
  0<=a<4294967296 -> 0<=x<4294967296 -> 0<=y<4294967296 ->
  NeonLib.isnan a=false -> NeonLib.isnan x=false -> NeonLib.isnan y=false ->
  (NeonLib.isinf a=true \/ NeonLib.isinf x=true \/ NeonLib.isinf y=true) ->
  NeonLib.nl_fma a x y=rv_ffma x y a.
Proof.
  intros a x y Ha Hx Hy Na Nx Ny I.
  pose proof (bits32_of32 a Ha) as Ba.
  assert (Nfa : Binary.is_nan 24 128 (of32 a)=false)
    by now rewrite <- isnan_bit_view, <- nan_views by lia.
  assert (Nfx : Binary.is_nan 24 128 (of32 x)=false)
    by now rewrite <- isnan_bit_view, <- nan_views by lia.
  assert (Nfy : Binary.is_nan 24 128 (of32 y)=false)
    by now rewrite <- isnan_bit_view, <- nan_views by lia.
  rewrite (inf_view a Ha),(inf_view x Hx),(inf_view y Hy) in I.
  unfold NeonLib.nl_fma,NeonLib.issnan. rewrite Na,Nx,Ny. cbn.
  rewrite (inf_view a Ha),(inf_view x Hx),(inf_view y Hy),
          (zero_view x Hx),(zero_view y Hy),
          (fp_sign_view a Ha Na),(fp_sign_view x Hx Nx),(fp_sign_view y Hy Ny).
  unfold rv_ffma.
  destruct (of32 a), (of32 x), (of32 y);
    cbn [fp_isinf fp_iszero Binary.is_nan Binary.Bsign] in *;
    try discriminate; try (exfalso; intuition discriminate).
  all: repeat match goal with b:bool |- _ => destruct b end;
    cbn [Binary.Bfma Binary.B2BSN BinarySingleNaN.Bfma
         Binary.BSN2B rv_nan3 rv_nan] in *;
    try rewrite <- Ba; vm_compute; reflexivity.
Qed.

Lemma fma_nan_observed : forall a x y,
  0<=a<4294967296 -> 0<=x<4294967296 -> 0<=y<4294967296 ->
  (NeonLib.isnan a=true \/ NeonLib.isnan x=true \/ NeonLib.isnan y=true) ->
  observed_bits (NeonLib.nl_fma a x y) (rv_ffma x y a).
Proof.
  intros a x y Ha Hx Hy N. right; right.
  rewrite (neon_fma_nan a x y Ha Hx Hy N).
  assert (Hr : 0<=rv_ffma x y a).
  { unfold rv_ffma. exact (proj1 (NeonLib.bits32_range
    (Binary.Bfma 24 128 eq_refl eq_refl rv_nan3 mode_NE (of32 x) (of32 y) (of32 a)))). }
  rewrite (nan_views (rv_ffma x y a) Hr),(rvv_fma_nan a x y Ha Hx Hy N). reflexivity.
Qed.
Theorem fma_bridge : forall a x y,
  0<=a<4294967296 -> 0<=x<4294967296 -> 0<=y<4294967296 ->
  observed_bits (NeonLib.nl_fma a x y) (rv_ffma x y a).
Proof.
  intros a x y Ha Hx Hy.
  destruct (NeonLib.isnan a) eqn:Na;
  destruct (NeonLib.isnan x) eqn:Nx;
  destruct (NeonLib.isnan y) eqn:Ny.
  all: try solve [apply fma_nan_observed; try assumption; auto].
  destruct (NeonLib.isinf a) eqn:Ia;
  destruct (NeonLib.isinf x) eqn:Ix;
  destruct (NeonLib.isinf y) eqn:Iy.
  all: try solve [left; apply fma_nonfinite_equal; try assumption; auto].
  now apply fma_finite_bridge.
Qed.

Print Assumptions finite_real_observed.
Print Assumptions align_fma_spec.
Print Assumptions align_fma_real.
Print Assumptions normalized_fma_observed.
Print Assumptions finite_decode.
Print Assumptions fma_finite_bridge.
Print Assumptions inf_view.
Print Assumptions zero_view.
Print Assumptions fp_sign_view.
Print Assumptions quiet_snan.
Print Assumptions neon_fma_nan.
Print Assumptions rvv_fma_nan.
Print Assumptions fma_nonfinite_equal.
Print Assumptions fma_bridge.
