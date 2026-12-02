(* Accumulator observational closure of the unified RVV FMA. *)
From Coq Require Import ZArith Reals List Bool Lia SpecFloat.
From Flocq Require Import Core.Core Calc.Operations IEEE754.Binary IEEE754.BinarySingleNaN.
From SimpleC.SL Require Import FloatLib.
From NeonLib Require Import NeonLib.
From VektoRvv Require Import RvvModel RvvNan.
From C03Bridge Require Import FloatOrderChecked ClampBridge DomainAudit RepairBridge FmaBridge.
Local Open Scope Z_scope.

Lemma float_mult_comm : forall x y : float radix2,
  Operations.Fmult x y=Operations.Fmult y x.
Proof. intros [mx ex] [my ey]. cbn [Operations.Fmult]. f_equal; ring. Qed.
Lemma bsn_fma_szero_comm : forall x y z,
  @BinarySingleNaN.Bfma_szero 24 128 mode_NE x y z=
  @BinarySingleNaN.Bfma_szero 24 128 mode_NE y x z.
Proof. intros. unfold BinarySingleNaN.Bfma_szero. now rewrite Bool.xorb_comm. Qed.
Lemma bsn_fma_comm : forall x y z,
  @BinarySingleNaN.Bfma 24 128 eq_refl eq_refl mode_NE x y z=
  @BinarySingleNaN.Bfma 24 128 eq_refl eq_refl mode_NE y x z.
Proof.
  intros x y z. pose proof (bsn_fma_szero_comm x y z) as Hs.
  destruct x,y; cbn [BinarySingleNaN.Bfma]; try rewrite Hs; try reflexivity;
  destruct z; cbn [BinarySingleNaN.Bsign]; try rewrite Hs;
    try solve [rewrite Bool.xorb_comm; reflexivity].
  all: try solve [lazymatch goal with |- context[Operations.Fmult ?x ?y] =>
    rewrite (float_mult_comm x y) end; reflexivity].
  all: reflexivity.
Qed.
Theorem rvv_fma_comm : forall x y a, rv_ffma x y a=rv_ffma y x a.
Proof.
  intros. unfold rv_ffma,Binary.Bfma,rv_nan3.
  rewrite bsn_fma_comm. reflexivity.
Qed.

Lemma normalize_sz_independent : forall m e s1 s2,
  m<>0 -> BinarySingleNaN.binary_normalize 24 128 eq_refl eq_refl mode_NE m e s1=
          BinarySingleNaN.binary_normalize 24 128 eq_refl eq_refl mode_NE m e s2.
Proof. intros [|p|p] e s1 s2 H; [contradiction|reflexivity|reflexivity]. Qed.

Definition rv_bsn_bits (f:BinarySingleNaN.binary_float 24 128) : Z :=
  bits32 (@Binary.BSN2B 24 128 (rv_nan3 (of32 0) (of32 0) (of32 0)) f).
Lemma zeros_observed : forall sa sb,
  observed_bits (bits32 (Binary.B754_zero 24 128 sa)) (bits32 (Binary.B754_zero 24 128 sb)).
Proof. intros [] []; right;left;vm_compute;reflexivity. Qed.
Lemma normalized_sz_observed : forall m e sa sb,
  observed_bits
    (rv_bsn_bits (BinarySingleNaN.binary_normalize 24 128 eq_refl eq_refl mode_NE m e sa))
    (rv_bsn_bits (BinarySingleNaN.binary_normalize 24 128 eq_refl eq_refl mode_NE m e sb)).
Proof.
  intros [|p|p] e sa sb.
  - apply zeros_observed.
  - rewrite (normalize_sz_independent (Z.pos p) e sa sb ltac:(lia)). left;reflexivity.
  - rewrite (normalize_sz_independent (Z.neg p) e sa sb ltac:(lia)). left;reflexivity.
Qed.
Lemma rvv_zero_acc_observed : forall a b x y,
  0<=a<4294967296 -> 0<=b<4294967296 ->
  NeonLib.iszero a=true -> NeonLib.iszero b=true ->
  observed_bits (rv_ffma x y a) (rv_ffma x y b).
Proof.
  intros a b x y Ha Hb Za Zb.
  rewrite (zero_view a Ha) in Za. rewrite (zero_view b Hb) in Zb.
  change (observed_bits
    (rv_bsn_bits (@BinarySingleNaN.Bfma 24 128 eq_refl eq_refl mode_NE
      (Binary.B2BSN 24 128 (of32 x)) (Binary.B2BSN 24 128 (of32 y)) (Binary.B2BSN 24 128 (of32 a))))
    (rv_bsn_bits (@BinarySingleNaN.Bfma 24 128 eq_refl eq_refl mode_NE
      (Binary.B2BSN 24 128 (of32 x)) (Binary.B2BSN 24 128 (of32 y)) (Binary.B2BSN 24 128 (of32 b))))).
  destruct (of32 a), (of32 b); cbn [fp_iszero] in Za,Zb; try discriminate.
  destruct (of32 x), (of32 y);
    cbn [Binary.B2BSN BinarySingleNaN.Bfma Operations.Fmult];
    try solve [left;reflexivity]; try solve [apply zeros_observed];
    apply normalized_sz_observed.
Qed.
Lemma zero_not_nan : forall z, 0<=z<4294967296 ->
  NeonLib.iszero z=true -> NeonLib.isnan z=false.
Proof.
  intros z Hz Zz. rewrite (zero_view z Hz) in Zz.
  rewrite (nan_views z ltac:(lia)),(isnan_bit_view z Hz).
  destruct (of32 z); cbn in *; congruence.
Qed.
Theorem observed_trans : forall a b c,
  0<=a<4294967296 -> 0<=b<4294967296 -> 0<=c<4294967296 ->
  observed_bits a b -> observed_bits b c -> observed_bits a c.
Proof.
  intros a b c Ha Hb Hc O1 O2.
  destruct O1 as [E|[Z|N]].
  - subst b. exact O2.
  - apply andb_true_iff in Z. destruct Z as [Za Zb].
    destruct O2 as [E|[Z|N]].
    + subst c. right;left. now rewrite Za,Zb.
    + apply andb_true_iff in Z. destruct Z as [Zb' Zc]. right;left. now rewrite Za,Zc.
    + apply andb_true_iff in N. destruct N as [Nb Nc].
      pose proof (zero_not_nan b Hb Zb). congruence.
  - apply andb_true_iff in N. destruct N as [Na Nb].
    destruct O2 as [E|[Z|N]].
    + subst c. right;right. now rewrite Na,Nb.
    + apply andb_true_iff in Z. destruct Z as [Zb Zc].
      pose proof (zero_not_nan b Hb Zb). congruence.
    + apply andb_true_iff in N. destruct N as [Nb' Nc]. right;right. now rewrite Na,Nc.
Qed.
Lemma rvv_nan_neon_view : forall a x y,
  0<=a<4294967296 -> 0<=x<4294967296 -> 0<=y<4294967296 ->
  NeonLib.isnan a=true -> NeonLib.isnan (rv_ffma x y a)=true.
Proof.
  intros a x y Ha Hx Hy Na.
  assert (Hr : 0<=rv_ffma x y a).
  { unfold rv_ffma. exact (proj1 (NeonLib.bits32_range _)). }
  rewrite (nan_views (rv_ffma x y a) Hr). apply rvv_fma_nan; auto.
Qed.
Theorem rvv_acc_observed : forall a b x y,
  0<=a<4294967296 -> 0<=b<4294967296 -> 0<=x<4294967296 -> 0<=y<4294967296 ->
  observed_bits a b -> observed_bits (rv_ffma x y a) (rv_ffma x y b).
Proof.
  intros a b x y Ha Hb Hx Hy [E|[Z|N]].
  - subst b. left;reflexivity.
  - apply andb_true_iff in Z. destruct Z. now apply rvv_zero_acc_observed.
  - apply andb_true_iff in N. destruct N as [Na Nb]. right;right.
    rewrite (rvv_nan_neon_view a x y Ha Hx Hy Na),(rvv_nan_neon_view b x y Hb Hx Hy Nb). reflexivity.
Qed.
Lemma quiet_snan_range : forall z, 0<=z<4294967296 -> NeonLib.issnan z=true ->
  0<=NeonLib.quiet z<4294967296.
Proof.
  intros z Hz S. unfold NeonLib.issnan in S. apply andb_true_iff in S.
  destruct S as [N _]. rewrite (nan_views z ltac:(lia)) in N. exact (proj1 (quiet_nan z Hz N)).
Qed.
Theorem neon_fma_range : forall a x y,
  0<=a<4294967296 -> 0<=x<4294967296 -> 0<=y<4294967296 ->
  0<=NeonLib.nl_fma a x y<4294967296.
Proof.
  intros a x y Ha Hx Hy. unfold NeonLib.nl_fma.
  destruct (NeonLib.issnan a) eqn:Sa; [now apply quiet_snan_range|].
  destruct (NeonLib.issnan x) eqn:Sx; [now apply quiet_snan_range|].
  destruct (NeonLib.issnan y) eqn:Sy; [now apply quiet_snan_range|].
  destruct (NeonLib.isnan a && ((NeonLib.isinf x && NeonLib.iszero y) || (NeonLib.iszero x && NeonLib.isinf y))); [cbv [NeonLib.DEFNAN];lia|].
  destruct (NeonLib.isnan a); [exact Ha|]. destruct (NeonLib.isnan x); [exact Hx|].
  destruct (NeonLib.isnan y); [exact Hy|].
  destruct ((NeonLib.isinf x && NeonLib.iszero y) || (NeonLib.iszero x && NeonLib.isinf y)); [cbv [NeonLib.DEFNAN];lia|].
  destruct (NeonLib.isinf x || NeonLib.isinf y).
  - destruct (NeonLib.isinf a && negb (Bool.eqb (NeonLib.fsgn a) (xorb (NeonLib.fsgn x) (NeonLib.fsgn y)))); [cbv [NeonLib.DEFNAN];lia|].
    destruct (xorb (NeonLib.fsgn x) (NeonLib.fsgn y)); cbv [NeonLib.DEFNAN];lia.
  - destruct (NeonLib.isinf a); [exact Ha|].
    destruct (NeonLib.fin_me x), (NeonLib.fin_me y), (NeonLib.fin_me a).
    apply NeonLib.bits32_range.
Qed.
Theorem neon_acc_step : forall a b x y,
  0<=a<4294967296 -> 0<=b<4294967296 -> 0<=x<4294967296 -> 0<=y<4294967296 ->
  observed_bits a b -> observed_bits (NeonLib.nl_fma a x y) (rv_ffma x y b).
Proof.
  intros a b x y Ha Hb Hx Hy O.
  eapply observed_trans with (b:=rv_ffma x y a).
  - now apply neon_fma_range.
  - unfold rv_ffma. apply NeonLib.bits32_range.
  - unfold rv_ffma. apply NeonLib.bits32_range.
  - now apply fma_bridge.
  - now apply rvv_acc_observed.
Qed.

Print Assumptions float_mult_comm.
Print Assumptions bsn_fma_szero_comm.
Print Assumptions bsn_fma_comm.
Print Assumptions rvv_fma_comm.
Print Assumptions normalize_sz_independent.
Print Assumptions rvv_zero_acc_observed.
Print Assumptions observed_trans.
Print Assumptions rvv_acc_observed.
Print Assumptions neon_fma_range.
Print Assumptions neon_acc_step.
