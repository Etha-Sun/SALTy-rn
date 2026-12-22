From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import FloatLib.
From VektoRvv Require Import RvvModel RvvNan.
From NeonLib Require Import NeonLib NeonLibFacts.
From C28 Require Import Model FloatComm.
Import ListNotations.
Local Open Scope Z_scope.
(* ------------------------------------------------------------------ NaN-aware arithmetic bridge *)
Definition rng (z:Z) : Prop := 0 <= z < 4294967296.
Lemma bits32_of32_rng : forall z, rng z -> bits32 (of32 z) = z.
Proof. intros z H. exact (RvvNan.bits32_of32 z H). Qed.
Lemma rng_bits32 : forall x, rng (bits32 x).
Proof. intros x. exact (RvvModel.bits32_range x). Qed.
Lemma isnan_equiv : forall z, rng z -> isnan32 z = isnan z.
Proof. intros z Hz. unfold isnan32. apply isnan_arith. exact Hz. Qed.
Lemma nan_eqv_isnan : forall a b, nan_eqv a b -> isnan32 a = true -> isnan32 b = true.
Proof. intros a b [H|[H1 H2]] Ha;[subst;assumption|assumption]. Qed.
Lemma nan_eqv_isnan_iff : forall a b, nan_eqv a b -> isnan32 a = isnan32 b.
Proof.
 intros a b H. destruct (isnan32 a) eqn:Ea.
 - symmetry. apply (nan_eqv_isnan a b H Ea).
 - destruct (isnan32 b) eqn:Eb;[|reflexivity]. rewrite (nan_eqv_isnan b a (nan_eqv_sym _ _ H) Eb) in Ea. discriminate.
Qed.
(* One generic proof of "the NEON operation equals the fp32 operation up to nan_eqv". *)
Lemma nl_fbin_nan_eqv : forall f x y, rng x -> rng y ->
 (Binary.is_nan 24 128 (of32 x) = true -> Binary.is_nan 24 128 (f (of32 x) (of32 y)) = true) ->
 (Binary.is_nan 24 128 (of32 y) = true -> Binary.is_nan 24 128 (f (of32 x) (of32 y)) = true) ->
 nan_eqv (nl_fbin f x y) (bits32 (f (of32 x) (of32 y))).
Proof.
 intros f x y Hx Hy Hl Hr. unfold nl_fbin, nl_procnan. pose proof Hx as Hx0. pose proof Hy as Hy0. unfold rng in Hx0,Hy0.
 assert (Nx : isnan x = true -> isnan32 (bits32 (f (of32 x) (of32 y))) = true).
 { intros H. apply nan_bits_isnan32. apply Hl. apply nan_of32; [apply Hx|assumption]. }
 assert (Ny : isnan y = true -> isnan32 (bits32 (f (of32 x) (of32 y))) = true).
 { intros H. apply nan_bits_isnan32. apply Hr. apply nan_of32; [apply Hy|assumption]. }
 destruct (issnan x) eqn:Sx.
 - unfold issnan in Sx. apply andb_true_iff in Sx. destruct Sx as [Nx' _].
   right. split; [rewrite isnan_equiv; [apply isnan_quiet; [exact Hx|assumption] | ] | apply Nx; auto].
   unfold quiet. destruct (fman x <? 4194304) eqn:E; [|exact Hx].
   apply Z.ltb_lt in E. unfold fman in E.
   pose proof (Z.div_mod x 8388608 ltac:(lia)).
   apply isnan_fields in Nx'. destruct Nx' as [He Hm].
   pose proof (Z.mod_pos_bound x 8388608 ltac:(lia)).
   pose proof (Z.mod_pos_bound (x/8388608) 256 ltac:(lia)).
   split; [lia|].
   assert (x/8388608 < 512) by lia. lia.
 - destruct (issnan y) eqn:Sy.
   + unfold issnan in Sy. apply andb_true_iff in Sy. destruct Sy as [Ny' _].
     right. split; [|apply Ny;auto].
     apply (proj2 (isnan32_fields (quiet y) ltac:(unfold quiet; destruct (fman y <? 4194304); [unfold rng in Hy|]; lia))).
     pose proof (isnan_quiet y Hy Ny') as Q. apply isnan_fields in Q. destruct Q as [He Hm].
     split; [exact He|]. pose proof (Z.mod_pos_bound (quiet y) 8388608 ltac:(lia)); lia.
   + destruct (isnan x) eqn:Ex.
     * right; split; [rewrite isnan_equiv by assumption; assumption | apply Nx; auto].
     * destruct (isnan y) eqn:Ey.
       -- right; split; [rewrite isnan_equiv by assumption; assumption | apply Ny; auto].
       -- destruct (isnan (bits32 (f (of32 x) (of32 y)))) eqn:Er.
          ++ right; split; [reflexivity|rewrite isnan_equiv by apply rng_bits32; assumption].
          ++ left; reflexivity.
Qed.
Lemma nl_fbin_range : forall f x y, rng x -> rng y -> rng (nl_fbin f x y).
Proof.
 intros f x y Hx Hy. unfold nl_fbin, nl_procnan.
 destruct (issnan x); [apply quiet_range;assumption|].
 destruct (issnan y); [apply quiet_range;assumption|].
 destruct (isnan x); [assumption|]. destruct (isnan y); [assumption|].
 destruct (isnan (bits32 (f (of32 x) (of32 y)))); [unfold DEFNAN,rng;lia|apply rng_bits32].
Qed.
(* NaN facts for the fp32 operations *)
Lemma fp32_mul_nan_l : forall x y, Binary.is_nan 24 128 x = true -> Binary.is_nan 24 128 (fp32_mul x y) = true.
Proof. intros x y H. destruct x; simpl in H; try discriminate. destruct y; reflexivity. Qed.
Lemma fp32_mul_nan_r : forall x y, Binary.is_nan 24 128 y = true -> Binary.is_nan 24 128 (fp32_mul x y) = true.
Proof. intros. rewrite qs8_fp32_mul_comm. apply fp32_mul_nan_l;assumption. Qed.
Lemma fp32_add_nan_l : forall x y, Binary.is_nan 24 128 x = true -> Binary.is_nan 24 128 (fp32_add x y) = true.
Proof. intros x y H. destruct x; simpl in H; try discriminate. destruct y; reflexivity. Qed.
Lemma fp32_add_nan_r : forall x y, Binary.is_nan 24 128 y = true -> Binary.is_nan 24 128 (fp32_add x y) = true.
Proof. intros. rewrite qs8_fp32_add_comm. apply fp32_add_nan_l;assumption. Qed.
Lemma fp32_sub_nan_l : forall x y, Binary.is_nan 24 128 x = true -> Binary.is_nan 24 128 (fp32_sub x y) = true.
Proof. intros x y H. destruct x; simpl in H; try discriminate. destruct y; reflexivity. Qed.
Lemma fp32_sub_nan_r : forall x y, Binary.is_nan 24 128 y = true -> Binary.is_nan 24 128 (fp32_sub x y) = true.
Proof. intros x y H. destruct y; simpl in H; try discriminate. destruct x; reflexivity. Qed.
Lemma nl_mul_rv : forall x y, rng x -> rng y -> nan_eqv (nl_fmul x y) (rv_fmul x y).
Proof.
 intros x y Hx Hy. eapply nan_eqv_trans.
 - apply nl_fbin_nan_eqv; [exact Hx|exact Hy|apply fp32_mul_nan_l|apply fp32_mul_nan_r].
 - pose proof (fp32_mul_nan_eqv (of32 x) (of32 y)) as H.
   rewrite !bits32_of32_rng in H by assumption. exact H.
Qed.
Lemma nl_add_rv : forall x y, rng x -> rng y -> nan_eqv (nl_fadd x y) (rv_fadd x y).
Proof.
 intros x y Hx Hy. eapply nan_eqv_trans.
 - apply nl_fbin_nan_eqv; [exact Hx|exact Hy|apply fp32_add_nan_l|apply fp32_add_nan_r].
 - pose proof (fp32_add_nan_eqv (of32 x) (of32 y)) as H.
   rewrite !bits32_of32_rng in H by assumption. exact H.
Qed.
Lemma nl_sub_rv : forall x y, rng x -> rng y -> nan_eqv (nl_fsub x y) (rv_fsub x y).
Proof.
 intros x y Hx Hy. unfold nl_fsub. eapply nan_eqv_trans.
 - apply nl_fbin_nan_eqv; [exact Hx|exact Hy|apply fp32_sub_nan_l|apply fp32_sub_nan_r].
 - pose proof (fp32_sub_nan_eqv (of32 x) (of32 y)) as H.
   rewrite !bits32_of32_rng in H by assumption. exact H.
Qed.
(* Congruence and commutativity (up to nan_eqv) of the RVV operations, one generic proof. *)
Lemma rv_cong_gen : forall (rv:Z->Z->Z) (f:fp32->fp32->fp32),
 (forall a b, nan_eqv (bits32 (f a b)) (rv (bits32 a) (bits32 b))) ->
 (forall a b, Binary.is_nan 24 128 a = true -> Binary.is_nan 24 128 (f a b) = true) ->
 (forall a b, Binary.is_nan 24 128 b = true -> Binary.is_nan 24 128 (f a b) = true) ->
 forall x x' y y', rng x -> rng x' -> rng y -> rng y' ->
 nan_eqv x x' -> nan_eqv y y' -> nan_eqv (rv x y) (rv x' y').
Proof.
 intros rv f Hf Hl Hr x x' y y' Hx Hx' Hy Hy' Ex Ey.
 assert (Hnl : forall u v, rng u -> rng v -> isnan32 u = true -> isnan32 (rv u v) = true).
 { intros u v Hu Hv H. pose proof (Hf (of32 u) (of32 v)) as E.
   rewrite !bits32_of32_rng in E by assumption.
   apply (nan_eqv_isnan _ _ E). apply nan_bits_isnan32. apply Hl. apply isnan32_is_nan;[unfold rng in Hu;lia|exact H]. }
 assert (Hnr : forall u v, rng u -> rng v -> isnan32 v = true -> isnan32 (rv u v) = true).
 { intros u v Hu Hv H. pose proof (Hf (of32 u) (of32 v)) as E.
   rewrite !bits32_of32_rng in E by assumption.
   apply (nan_eqv_isnan _ _ E). apply nan_bits_isnan32. apply Hr. apply isnan32_is_nan;[unfold rng in Hv;lia|exact H]. }
 destruct Ex as [Ex|[Ex1 Ex2]].
 - subst x'. destruct Ey as [Ey|[Ey1 Ey2]].
   + subst y'. apply nan_eqv_refl.
   + right. split; apply Hnr; assumption.
 - right. split; [apply Hnl;assumption|apply Hnl;assumption].
Qed.
Lemma rv_comm_gen : forall (rv:Z->Z->Z) (f:fp32->fp32->fp32),
 (forall a b, nan_eqv (bits32 (f a b)) (rv (bits32 a) (bits32 b))) ->
 (forall a b, f a b = f b a) ->
 forall x y, rng x -> rng y -> nan_eqv (rv x y) (rv y x).
Proof.
 intros rv f Hf Hc x y Hx Hy.
 pose proof (Hf (of32 x) (of32 y)) as E1. pose proof (Hf (of32 y) (of32 x)) as E2.
 rewrite !bits32_of32_rng in E1,E2 by assumption.
 rewrite (Hc (of32 y) (of32 x)) in E2.
 eapply nan_eqv_trans; [apply nan_eqv_sym;exact E1|exact E2].
Qed.
Lemma rv_mul_cong : forall x x' y y', rng x -> rng x' -> rng y -> rng y' ->
 nan_eqv x x' -> nan_eqv y y' -> nan_eqv (rv_fmul x y) (rv_fmul x' y').
Proof. exact (rv_cong_gen rv_fmul fp32_mul fp32_mul_nan_eqv fp32_mul_nan_l fp32_mul_nan_r). Qed.
Lemma rv_add_cong : forall x x' y y', rng x -> rng x' -> rng y -> rng y' ->
 nan_eqv x x' -> nan_eqv y y' -> nan_eqv (rv_fadd x y) (rv_fadd x' y').
Proof. exact (rv_cong_gen rv_fadd fp32_add fp32_add_nan_eqv fp32_add_nan_l fp32_add_nan_r). Qed.
Lemma rv_sub_cong : forall x x' y y', rng x -> rng x' -> rng y -> rng y' ->
 nan_eqv x x' -> nan_eqv y y' -> nan_eqv (rv_fsub x y) (rv_fsub x' y').
Proof. exact (rv_cong_gen rv_fsub fp32_sub fp32_sub_nan_eqv fp32_sub_nan_l fp32_sub_nan_r). Qed.
Lemma rv_mul_comm : forall x y, rng x -> rng y -> nan_eqv (rv_fmul x y) (rv_fmul y x).
Proof. exact (rv_comm_gen rv_fmul fp32_mul fp32_mul_nan_eqv qs8_fp32_mul_comm). Qed.
Lemma rv_add_comm : forall x y, rng x -> rng y -> nan_eqv (rv_fadd x y) (rv_fadd y x).
Proof. exact (rv_comm_gen rv_fadd fp32_add fp32_add_nan_eqv qs8_fp32_add_comm). Qed.
Lemma rng_rv_fmul : forall x y, rng (rv_fmul x y). Proof. intros;apply rng_bits32. Qed.
Lemma rng_rv_fadd : forall x y, rng (rv_fadd x y). Proof. intros;apply rng_bits32. Qed.
Lemma rng_rv_fsub : forall x y, rng (rv_fsub x y). Proof. intros;apply rng_bits32. Qed.
Lemma nl_mul_rv_sw : forall x y, rng x -> rng y -> nan_eqv (nl_fmul y x) (rv_fmul x y).
Proof.
 intros x y Hx Hy. eapply nan_eqv_trans; [apply nl_mul_rv;assumption|].
 apply rv_mul_comm;assumption.
Qed.
(* ------------------------------------------------------------------ NEON relations, lane by lane *)
Lemma lane_vmulq : forall A B j, 0<=j<4 -> lane j (n_vmulq_f32 A B)=nl_fmul (lane j A) (lane j B).
Proof. intros A B j Hj. unfold lane at 1;unfold n_vmulq_f32,map2;rewrite Znth_ngen by lia;reflexivity. Qed.
Lemma mul_rel_lane : forall A B R j x y,
 0<=j<4 -> rng x -> rng y -> lane j A=x -> lane j B=y -> n_vmulq_f32_rel A B R ->
 rng (lane j R) /\ nan_eqv (lane j R) (rv_fmul x y).
Proof.
 intros A B R j x y Hj Hx Hy HA HB HR.
 apply n_vmulq_f32_rel_iff in HR. destruct HR as [HR|HR];subst R;rewrite lane_vmulq by assumption.
 - rewrite HA,HB. split;[apply nl_fbin_range;assumption|apply nl_mul_rv;assumption].
 - rewrite HA,HB. split;[apply nl_fbin_range;assumption|apply nl_mul_rv_sw;assumption].
Qed.
Lemma mls_rel_lane : forall A X Y R j a a' x y,
 0<=j<4 -> rng a -> rng a' -> rng x -> rng y ->
 lane j A=a -> lane j X=x -> lane j Y=y -> nan_eqv a a' -> n_vmlsq_f32_rel A X Y R ->
 nan_eqv (lane j R) (rv_fsub a' (rv_fmul x y)).
Proof.
 intros A X Y R j a a' x y Hj Ha Ha' Hx Hy HA HX HY Ea HR.
 unfold n_vmlsq_f32_rel,relb_mls in HR.
 rewrite andb_true_iff,forall_lanes_iff in HR.
 destruct HR as [_ HR];specialize(HR j Hj). cbn beta zeta in HR.
 rewrite HA,HX,HY in HR.
 rewrite orb_true_iff,!Z.eqb_eq in HR.
 assert (Ep : nan_eqv (nl_fmul x y) (rv_fmul x y)) by (apply nl_mul_rv;assumption).
 assert (Eq : nan_eqv (nl_fmul y x) (rv_fmul x y)) by (apply nl_mul_rv_sw;assumption).
 assert (Rp : rng (nl_fmul x y)) by (apply nl_fbin_range;assumption).
 assert (Rq : rng (nl_fmul y x)) by (apply nl_fbin_range;assumption).
 destruct HR as [HR|HR];rewrite HR;
 (eapply nan_eqv_trans;[apply nl_sub_rv;assumption|]);
 apply rv_sub_cong;try assumption;try apply rng_rv_fmul;try apply nan_eqv_refl;assumption.
Qed.
Lemma mla_rel_lane : forall A X Y R j a a' x y,
 0<=j<4 -> rng a -> rng a' -> rng x -> rng y ->
 lane j A=a -> lane j X=x -> lane j Y=y -> nan_eqv a a' -> n_vmlaq_f32_rel A X Y R ->
 nan_eqv (lane j R) (rv_fadd a' (rv_fmul x y)).
Proof.
 intros A X Y R j a a' x y Hj Ha Ha' Hx Hy HA HX HY Ea HR.
 unfold n_vmlaq_f32_rel,relb_mla in HR.
 rewrite andb_true_iff,forall_lanes_iff in HR.
 destruct HR as [_ HR];specialize(HR j Hj). cbn beta zeta in HR.
 rewrite HA,HX,HY in HR.
 rewrite !orb_true_iff,!Z.eqb_eq in HR.
 assert (Ep : nan_eqv (nl_fmul x y) (rv_fmul x y)) by (apply nl_mul_rv;assumption).
 assert (Eq : nan_eqv (nl_fmul y x) (rv_fmul x y)) by (apply nl_mul_rv_sw;assumption).
 assert (Rp : rng (nl_fmul x y)) by (apply nl_fbin_range;assumption).
 assert (Rq : rng (nl_fmul y x)) by (apply nl_fbin_range;assumption).
 assert (Rm : rng (rv_fmul x y)) by apply rng_rv_fmul.
 (* acc first *)
 assert (F1 : nan_eqv (nl_fadd a (nl_fmul x y)) (rv_fadd a' (rv_fmul x y))).
 { eapply nan_eqv_trans;[apply nl_add_rv;assumption|apply rv_add_cong;try assumption;apply nan_eqv_refl]. }
 assert (F2 : nan_eqv (nl_fadd a (nl_fmul y x)) (rv_fadd a' (rv_fmul x y))).
 { eapply nan_eqv_trans;[apply nl_add_rv;assumption|apply rv_add_cong;try assumption;apply nan_eqv_refl]. }
 (* product first *)
 assert (F3 : nan_eqv (nl_fadd (nl_fmul x y) a) (rv_fadd a' (rv_fmul x y))).
 { eapply nan_eqv_trans;[apply nl_add_rv;assumption|].
   eapply nan_eqv_trans;[apply rv_add_comm;assumption|].
   apply rv_add_cong;try assumption;apply nan_eqv_refl. }
 assert (F4 : nan_eqv (nl_fadd (nl_fmul y x) a) (rv_fadd a' (rv_fmul x y))).
 { eapply nan_eqv_trans;[apply nl_add_rv;assumption|].
   eapply nan_eqv_trans;[apply rv_add_comm;assumption|].
   apply rv_add_cong;try assumption;apply nan_eqv_refl. }
 destruct HR as [[[HR|HR]|HR]|HR];rewrite HR;assumption.
Qed.
Lemma mls_rel_rng : forall A X Y R j a x y,
 0<=j<4 -> rng a -> rng x -> rng y -> lane j A=a -> lane j X=x -> lane j Y=y ->
 n_vmlsq_f32_rel A X Y R -> rng (lane j R).
Proof.
 intros A X Y R j a x y Hj Ha Hx Hy HA HX HY HR.
 unfold n_vmlsq_f32_rel,relb_mls in HR.
 rewrite andb_true_iff,forall_lanes_iff in HR.
 destruct HR as [_ HR];specialize(HR j Hj). cbn beta zeta in HR.
 rewrite HA,HX,HY in HR. rewrite orb_true_iff,!Z.eqb_eq in HR.
 destruct HR as [HR|HR];rewrite HR;apply nl_fbin_range;try assumption;apply nl_fbin_range;assumption.
Qed.
Lemma mla_rel_rng : forall A X Y R j a x y,
 0<=j<4 -> rng a -> rng x -> rng y -> lane j A=a -> lane j X=x -> lane j Y=y ->
 n_vmlaq_f32_rel A X Y R -> rng (lane j R).
Proof.
 intros A X Y R j a x y Hj Ha Hx Hy HA HX HY HR.
 unfold n_vmlaq_f32_rel,relb_mla in HR.
 rewrite andb_true_iff,forall_lanes_iff in HR.
 destruct HR as [_ HR];specialize(HR j Hj). cbn beta zeta in HR.
 rewrite HA,HX,HY in HR. rewrite !orb_true_iff,!Z.eqb_eq in HR.
 assert (Rp : rng (nl_fmul x y)) by (apply nl_fbin_range;assumption).
 assert (Rq : rng (nl_fmul y x)) by (apply nl_fbin_range;assumption).
 destruct HR as [[[HR|HR]|HR]|HR];rewrite HR;apply nl_fbin_range;assumption.
Qed.
Lemma cm_real_vals : forall ar ai br bi,
 bits32 (cm_lane 0 ar ai br bi) = rv_fsub (rv_fmul (bits32 ar) (bits32 br)) (rv_fmul (bits32 ai) (bits32 bi)).
Proof.
 intros. unfold cm_lane. destruct (Z.eq_dec 0 0);[|congruence].
 apply bits32_of32_rng. apply rng_bits32.
Qed.
Lemma cm_imag_vals : forall ar ai br bi,
 bits32 (cm_lane 1 ar ai br bi) = rv_fadd (rv_fmul (bits32 ar) (bits32 bi)) (rv_fmul (bits32 ai) (bits32 br)).
Proof.
 intros. unfold cm_lane. destruct (Z.eq_dec 1 0);[congruence|].
 apply bits32_of32_rng. apply rng_bits32.
Qed.
Print Assumptions nl_mul_rv.
Print Assumptions nl_add_rv.
Print Assumptions nl_sub_rv.
Print Assumptions rv_mul_cong.
Print Assumptions rv_add_cong.
Print Assumptions rv_sub_cong.
Print Assumptions mul_rel_lane.
Print Assumptions mls_rel_lane.
Print Assumptions mla_rel_lane.
Print Assumptions mls_rel_rng.
Print Assumptions mla_rel_rng.
