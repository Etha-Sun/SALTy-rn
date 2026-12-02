From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import FloatLib.
From VektoRvv Require Import RvvModel RvvNan.
From NeonLib Require Import NeonLib NeonLibFacts.
From C28 Require Import Model FloatComm.
Import ListNotations.
Local Open Scope Z_scope.
Lemma nan_tests_same : forall z, 0<=z -> isnan z=isnan32 z.
Proof.
 intros z Hz. assert(H:isnan z=true <-> isnan32 z=true).
 { rewrite isnan32_fields by exact Hz. unfold isnan,fexp,fman.
   rewrite andb_true_iff,negb_true_iff,Z.eqb_eq,Z.eqb_neq.
   pose proof(Z.mod_pos_bound z 8388608 ltac:(lia));lia. }
 destruct(isnan z);destruct(isnan32 z);intuition congruence.
Qed.
Lemma nonnan_nan_eqv_eq : forall x y,
 0<=x -> isnan x=false -> nan_eqv x y -> x=y.
Proof.
 intros x y Hx Hn [H|[H H']];auto.
 rewrite <- nan_tests_same in H by assumption;congruence.
Qed.
Lemma rv_mul_qcp : forall x y, isnan(bits32(fp32_mul x y))=false ->
 rv_fmul(bits32 x)(bits32 y)=bits32(fp32_mul x y).
Proof.
 intros x y H. symmetry. exact (nonnan_nan_eqv_eq _ _ (proj1 (RvvModel.bits32_range (fp32_mul x y))) H (fp32_mul_nan_eqv x y)).
Qed.
Lemma rv_add_qcp : forall x y, isnan(bits32(fp32_add x y))=false ->
 rv_fadd(bits32 x)(bits32 y)=bits32(fp32_add x y).
Proof.
 intros x y H. symmetry. exact (nonnan_nan_eqv_eq _ _ (proj1 (RvvModel.bits32_range (fp32_add x y))) H (fp32_add_nan_eqv x y)).
Qed.
Lemma rv_sub_qcp : forall x y, isnan(bits32(fp32_sub x y))=false ->
 rv_fsub(bits32 x)(bits32 y)=bits32(fp32_sub x y).
Proof.
 intros x y H. symmetry. exact (nonnan_nan_eqv_eq _ _ (proj1 (RvvModel.bits32_range (fp32_sub x y))) H (fp32_sub_nan_eqv x y)).
Qed.
Lemma neon_mul_qcp : forall x y,
 isnan(bits32 x)=false -> isnan(bits32 y)=false ->
 isnan(bits32(fp32_mul x y))=false ->
 nl_fmul(bits32 x)(bits32 y)=bits32(fp32_mul x y).
Proof. intros;rewrite nl_fmul_nonnan by (rewrite ?NeonLib.of32_bits32;assumption).
 rewrite !NeonLib.of32_bits32;reflexivity. Qed.
Lemma neon_mul_swap_qcp : forall x y,
 isnan(bits32 x)=false -> isnan(bits32 y)=false ->
 isnan(bits32(fp32_mul x y))=false ->
 nl_fmul(bits32 y)(bits32 x)=bits32(fp32_mul x y).
Proof. intros;rewrite neon_mul_qcp by (try rewrite qs8_fp32_mul_comm;assumption).
 rewrite qs8_fp32_mul_comm;reflexivity. Qed.
Lemma neon_add_qcp : forall x y,
 isnan(bits32 x)=false -> isnan(bits32 y)=false ->
 isnan(bits32(fp32_add x y))=false ->
 nl_fadd(bits32 x)(bits32 y)=bits32(fp32_add x y).
Proof. intros;rewrite nl_fadd_nonnan by (rewrite ?NeonLib.of32_bits32;assumption).
 rewrite !NeonLib.of32_bits32;reflexivity. Qed.
Lemma neon_add_swap_qcp : forall x y,
 isnan(bits32 x)=false -> isnan(bits32 y)=false ->
 isnan(bits32(fp32_add x y))=false ->
 nl_fadd(bits32 y)(bits32 x)=bits32(fp32_add x y).
Proof. intros;rewrite neon_add_qcp by (try rewrite qs8_fp32_add_comm;assumption).
 rewrite qs8_fp32_add_comm;reflexivity. Qed.
Lemma neon_sub_qcp : forall x y,
 isnan(bits32 x)=false -> isnan(bits32 y)=false ->
 isnan(bits32(fp32_sub x y))=false ->
 nl_fsub(bits32 x)(bits32 y)=bits32(fp32_sub x y).
Proof. intros;unfold nl_fsub;rewrite nl_fbin_nonnan by (rewrite ?NeonLib.of32_bits32;assumption).
 rewrite !NeonLib.of32_bits32;reflexivity. Qed.
Lemma cm_lane_qcp : forall m ar ai br bi,
 Forall (fun x=>isnan(bits32 x)=false)
 [ar;ai;br;bi;fp32_mul ar br;fp32_mul ai bi;fp32_mul ar bi;fp32_mul ai br;
 fp32_sub(fp32_mul ar br)(fp32_mul ai bi);fp32_add(fp32_mul ar bi)(fp32_mul ai br)] ->
 cm_lane m ar ai br bi =
 if Z.eq_dec m 0 then fp32_sub(fp32_mul ar br)(fp32_mul ai bi)
 else fp32_add(fp32_mul ar bi)(fp32_mul ai br).
Proof.
 intros. repeat rewrite Forall_cons_iff in H. cbn in H. destruct H as [Ha [Hi [Hb [Hu [Hp [Hq [Hr [Hs [Ht [Hv _]]]]]]]]]].
 unfold cm_lane. destruct(Z.eq_dec m 0).
 - rewrite !rv_mul_qcp by assumption. rewrite rv_sub_qcp by assumption. apply NeonLib.of32_bits32.
 - rewrite !rv_mul_qcp by assumption. rewrite rv_add_qcp by assumption. apply NeonLib.of32_bits32.
Qed.
Print Assumptions cm_lane_qcp.
Lemma mul_rel_lane : forall A B R j x y,
 0<=j<4 -> lane j A=bits32 x -> lane j B=bits32 y ->
 isnan(bits32 x)=false -> isnan(bits32 y)=false ->
 isnan(bits32(fp32_mul x y))=false -> n_vmulq_f32_rel A B R ->
 lane j R=bits32(fp32_mul x y).
Proof.
 intros A B R j x y Hj HA HB Hx Hy Hp HR.
 apply n_vmulq_f32_rel_iff in HR. destruct HR as [HR|HR];subst R;
 unfold lane at 1;unfold n_vmulq_f32,map2;rewrite Znth_ngen by lia;
 rewrite HA,HB;[apply neon_mul_qcp|apply neon_mul_swap_qcp];assumption.
Qed.
Lemma mls_rel_lane : forall A X Y R j acc x y,
 0<=j<4 -> lane j A=bits32 acc -> lane j X=bits32 x -> lane j Y=bits32 y ->
 isnan(bits32 acc)=false -> isnan(bits32 x)=false -> isnan(bits32 y)=false ->
 isnan(bits32(fp32_mul x y))=false ->
 isnan(bits32(fp32_sub acc (fp32_mul x y)))=false ->
 n_vmlsq_f32_rel A X Y R -> lane j R=bits32(fp32_sub acc(fp32_mul x y)).
Proof.
 intros A X Y R j acc x y Hj HA HX HY Hacc Hx Hy Hp Hs HR.
 unfold n_vmlsq_f32_rel,relb_mls in HR.
 rewrite andb_true_iff,forall_lanes_iff in HR.
 destruct HR as [_ HR];specialize(HR j Hj). cbn beta zeta in HR.
 rewrite HA,HX,HY in HR.
 rewrite neon_mul_qcp,neon_mul_swap_qcp in HR by assumption.
 rewrite neon_sub_qcp in HR by assumption.
 rewrite orb_true_iff,!Z.eqb_eq in HR;tauto.
Qed.
Lemma mla_rel_lane : forall A X Y R j acc x y,
 0<=j<4 -> lane j A=bits32 acc -> lane j X=bits32 x -> lane j Y=bits32 y ->
 isnan(bits32 acc)=false -> isnan(bits32 x)=false -> isnan(bits32 y)=false ->
 isnan(bits32(fp32_mul x y))=false ->
 isnan(bits32(fp32_add acc (fp32_mul x y)))=false ->
 n_vmlaq_f32_rel A X Y R -> lane j R=bits32(fp32_add acc(fp32_mul x y)).
Proof.
 intros A X Y R j acc x y Hj HA HX HY Hacc Hx Hy Hp Hs HR.
 unfold n_vmlaq_f32_rel,relb_mla in HR.
 rewrite andb_true_iff,forall_lanes_iff in HR.
 destruct HR as [_ HR];specialize(HR j Hj). cbn beta zeta in HR.
 rewrite HA,HX,HY in HR.
 rewrite neon_mul_qcp,neon_mul_swap_qcp in HR by assumption.
 rewrite neon_add_qcp,neon_add_swap_qcp in HR by assumption.
 rewrite !orb_true_iff,!Z.eqb_eq in HR;tauto.
Qed.
Print Assumptions mul_rel_lane.
Print Assumptions mls_rel_lane.
Print Assumptions mla_rel_lane.
