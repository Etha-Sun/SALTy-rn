From Coq Require Import ZArith Reals Lia Lra List Bool.
From Flocq.Core Require Import Core.
From Flocq.IEEE754 Require Import BinarySingleNaN Binary.
From SimpleC.SL Require Import FloatLib.
From NeonLib Require Import NeonLib NeonLibFacts.
From VektoRvv Require Import RvvModel.
From Qs8Model Require Import KernelModel FpCompute RvvFacts NeonNumbers NeonConstants QuantizationBounds NumericOps RoundBounds CentralRound SaturationRound ScalarViews ToleranceStructure.
Local Open Scope Z_scope.
Lemma qs8_float_of_small_real : forall z,-65536<=z<=65536 ->Binary.B2R 24 128(Z_to_fp32 z)=IZR z.
Proof. intros z Hz;unfold Z_to_fp32;rewrite fp32_of_Z_normalize by lia;apply qs8_integer_conversion_exact;assumption. Qed.
Lemma qs8_float_of_small_finite : forall z,-65536<=z<=65536 ->Binary.is_finite 24 128(Z_to_fp32 z)=true.
Proof. intros z Hz;unfold Z_to_fp32;rewrite fp32_of_Z_normalize by lia;apply qs8_normalize_finite;lia. Qed.
Lemma qs8_neon_convert : forall z,-65536<=z<=65536 ->nl_scvtf(w32 z)=NeonLib.bits32(Z_to_fp32 z).
Proof. intros z Hz;unfold nl_scvtf;rewrite qs8_neon_wrap32 by lia;unfold Z_to_fp32;rewrite fp32_of_Z_normalize by lia;reflexivity. Qed.
Lemma qs8_finite_nonnan_bits : forall f,Binary.is_finite 24 128 f=true ->NeonLib.isnan(NeonLib.bits32 f)=false.
Proof.
 intros f Hf. apply Bool.not_true_is_false. intro H. apply isnan_is_nan_iff in H.
 destruct f;discriminate.
Qed.
Lemma qs8_neon_mul_finite : forall x y,
 Binary.is_finite 24 128 x=true ->Binary.is_finite 24 128 y=true ->Binary.is_finite 24 128(fp32_mul x y)=true ->
 nl_fmul(NeonLib.bits32 x)(NeonLib.bits32 y)=NeonLib.bits32(fp32_mul x y).
Proof.
 intros x y Hx Hy Hxy. rewrite nl_fmul_nonnan;try(apply qs8_finite_nonnan_bits;assumption);
 rewrite !NeonLib.of32_bits32;try reflexivity;apply qs8_finite_nonnan_bits;assumption.
Qed.
Lemma qs8_neon_magic_add : forall x,
 Binary.is_finite 24 128 x=true ->Binary.is_finite 24 128(fp32_add x qm_magic)=true ->
 nl_fadd(NeonLib.bits32 x)1262485504=NeonLib.bits32(fp32_add x qm_magic).
Proof.
 intros x Hx Hxy. change(nl_fadd(NeonLib.bits32 x)(NeonLib.bits32 qm_magic)=NeonLib.bits32(fp32_add x qm_magic)).
 rewrite nl_fadd_nonnan;try(apply qs8_finite_nonnan_bits;assumption);try(apply qs8_finite_nonnan_bits;exact qs8_magic_finite);
 rewrite !NeonLib.of32_bits32;try reflexivity;apply qs8_finite_nonnan_bits;assumption.
Qed.
Definition qs8_tolerance_domain (sc:fp32)(oz:Z) : Prop :=
 Binary.is_finite 24 128 sc=true /\ (bpow radix2(-16)<=Binary.B2R 24 128 sc<256)%R /\-128<=oz<=127.
Theorem qs8_lane_tolerance : forall a b az bz sc oz lo hi,
 -128<=a<=127 ->-128<=b<=127 ->-128<=az<=127 ->-128<=bz<=127 ->-128<=lo<=127 ->-128<=hi<=127 ->
 qs8_tolerance_domain sc oz ->Z.abs(neon_byte a b az bz sc oz lo hi-rvv_byte a b az bz sc oz lo hi)<=1.
Proof.
 intros a b az bz sc oz lo hi Ha Hb Haz Hbz Hlo Hhi [Hsc[Hscr Hoz]].
 set(p:=(a-az)*(b-bz)). assert(Hp:-65025<=p<=65025)by(unfold p;nia).
 assert(Hpf:Binary.is_finite 24 128(Z_to_fp32 p)=true)by(apply qs8_float_of_small_finite;lia).
 assert(Hzf:Binary.is_finite 24 128(Z_to_fp32 oz)=true)by(apply qs8_float_of_small_finite;lia).
 assert(Hzr:Binary.B2R 24 128(Z_to_fp32 oz)=IZR oz)by(apply qs8_float_of_small_real;lia).
 assert(HT:(Rabs(Binary.B2R 24 128(Z_to_fp32 p)*Binary.B2R 24 128 sc)<=bpow radix2 24)%R).
 { rewrite qs8_float_of_small_real by lia. rewrite Rabs_mult.
   change(bpow radix2(-16))with(/65536)%R in Hscr.
   rewrite(Rabs_pos_eq(Binary.B2R 24 128 sc))by lra.
   assert(Hpa:(Rabs(IZR p)<=65025)%R).
   { apply Rabs_le. change(IZR(-65025)<=IZR p<=IZR 65025)%R. split;apply IZR_le;lia. }
   change(bpow radix2 24)with 16777216%R. pose proof(Rabs_pos(IZR p));nra. }
 destruct(qs8_mul_real _ _ 24 Hpf Hsc ltac:(lia) HT)as[Hmul Hmulf].
 pose proof(qs8_round_bounded _ 24 ltac:(lia) HT)as Hmb. rewrite <-Hmul in Hmb. apply qs8_abs_bounds in Hmb.
 assert(HTV:(Rabs(Binary.B2R 24 128(fp32_mul(Z_to_fp32 p)sc)+Binary.B2R 24 128 qm_magic)<=bpow radix2 25)%R).
 { rewrite qs8_magic_real. change(-16777216<=Binary.B2R 24 128(fp32_mul(Z_to_fp32 p)sc)<=16777216)%R in Hmb.
   change(Rabs(Binary.B2R 24 128(fp32_mul(Z_to_fp32 p)sc)+12582912)<=33554432)%R. apply Rabs_le;lra. }
 destruct(qs8_add_real _ _ 25 Hmulf qs8_magic_finite ltac:(lia) HTV)as[Hadd Haddf].
 assert(HTW:(Rabs(Binary.B2R 24 128(Z_to_fp32 p)*Binary.B2R 24 128 sc+Binary.B2R 24 128(Z_to_fp32 oz))<=bpow radix2 25)%R).
 { apply qs8_abs_bounds in HT. rewrite Hzr. change(-16777216<=Binary.B2R 24 128(Z_to_fp32 p)*Binary.B2R 24 128 sc<=16777216)%R in HT.
   assert(Hozreal:(-128<=IZR oz<=127)%R)by(change(IZR(-128)<=IZR oz<=IZR 127)%R;split;apply IZR_le;lia).
   change(Rabs(Binary.B2R 24 128(Z_to_fp32 p)*Binary.B2R 24 128 sc+IZR oz)<=33554432)%R. apply Rabs_le;lra. }
 destruct(qs8_fma_real _ _ _ 25 Hpf Hsc Hzf ltac:(lia) HTW)as[Hfma Hfmaf].
 unfold neon_byte,rvv_byte. fold p.
 rewrite qs8_neon_narrow_view by assumption.
 rewrite qs8_neon_convert by lia.
 rewrite qs8_neon_mul_finite by assumption.
 rewrite qs8_neon_magic_add by assumption.
 rewrite !qs8_fcvt_z by lia.
 unfold rv_ffma.
 change(RvvModel.of32(RvvModel.bits32(Z_to_fp32 p)))with(NeonLib.of32(NeonLib.bits32(Z_to_fp32 p))).
 change(RvvModel.of32(RvvModel.bits32 sc))with(NeonLib.of32(NeonLib.bits32 sc)).
 change(RvvModel.of32(RvvModel.bits32(Z_to_fp32 oz)))with(NeonLib.of32(NeonLib.bits32(Z_to_fp32 oz))).
 rewrite !NeonLib.of32_bits32.
 rewrite qs8_rvv_narrow_view by assumption.
 apply qs8_clipped_numeric;assumption.
Qed.
Print Assumptions qs8_lane_tolerance.
From Qs8Model Require Import MemoryModel BorrowWindow ReadFacts.
From AUXLib Require Import ListLib.
Lemma qs8_lists_tolerance : forall A B az bz sc oz lo hi,
 Forall(fun a=>-128<=a<=127)A ->Forall(fun b=>-128<=b<=127)B ->
 -128<=az<=127 ->-128<=bz<=127 ->-128<=lo<=127 ->-128<=hi<=127 ->qs8_tolerance_domain sc oz ->
 Forall2(fun x y=>Z.abs(x-y)<=1)(qs8_neon_list az bz sc oz lo hi A B)(qs8_rvv_list az bz sc oz lo hi A B).
Proof.
 intros A. induction A as[|a A IH];intros B az bz sc oz lo hi HA HB Haz Hbz Hlo Hhi HD;destruct B as[|b B];unfold qs8_neon_list,qs8_rvv_list;simpl;try solve[constructor].
 inversion HA;inversion HB;subst.
 constructor;[apply qs8_lane_tolerance;assumption|apply IH;assumption].
Qed.
Theorem qs8_readonly_tolerance : forall n M pa pb az bz sc oz lo hi,
 0<=n ->rd_typed M ->rd_window M pa(n+7) ->rd_window M pb(n+7) ->
 -128<=az<=127 ->-128<=bz<=127 ->-128<=lo<=127 ->-128<=hi<=127 ->qs8_tolerance_domain sc oz ->
 Forall2(fun x y=>Z.abs(x-y)<=1)
 (qs8_neon_list az bz sc oz lo hi(qs8_rd_values n M pa)(qs8_rd_values n M pb))
 (qs8_rvv_list az bz sc oz lo hi(qs8_rd_values n M pa)(qs8_rd_values n M pb)).
Proof.
 intros n M pa pb az bz sc oz lo hi Hn Ht Hwa Hwb Haz Hbz Hlo Hhi HD.
 assert(Hwa0:rd_window M pa n)by(intros j Hj;apply Hwa;lia).
 assert(Hwb0:rd_window M pb n)by(intros j Hj;apply Hwb;lia).
 apply qs8_lists_tolerance;try assumption;apply Forall_forall;intros x Hx;
 apply In_nth with(d:=0)in Hx;destruct Hx as[i[Hi E]];subst x;
 match goal with |- -128<=nth i(qs8_rd_values n M ?ptr)0<=127 =>
  pose proof(qs8_read_length n M ptr Hn)as HL;
  rewrite Zlength_correct in HL;
  assert(Hiz:0<=Z.of_nat i<n)by lia;
  pose proof(qs8_read_range n M ptr(Z.of_nat i) ltac:(assumption) Ht Hiz)as HR;
  unfold Znth in HR;rewrite Nat2Z.id in HR;exact HR
 end.
Qed.
Print Assumptions qs8_lists_tolerance.
Print Assumptions qs8_readonly_tolerance.

Definition qs8_tolerance_lists (A B:list Z):Prop := Forall2(fun x y=>Z.abs(x-y)<=1)A B.
