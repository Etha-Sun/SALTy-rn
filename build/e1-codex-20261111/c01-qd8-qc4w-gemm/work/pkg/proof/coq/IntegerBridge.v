From Coq Require Import ZArith List Lia.
Require Import VektoRvv.RvvModel NeonLib.NeonLib.
From Qd8Phase Require Import IntegerFold.
Module R := VektoRvv.RvvModel.
Module N := NeonLib.NeonLib.
Open Scope Z_scope.

Lemma s8_same : forall x, 0 <= x < 256 -> R.s8 x = N.s8 x.
Proof. intros x H. unfold R.s8,N.s8. rewrite Z.mod_small by lia. reflexivity. Qed.
Lemma s16_same : forall x, 0 <= x < 65536 -> R.s16 x = N.s16 x.
Proof. intros x H. unfold R.s16,N.s16. rewrite Z.mod_small by lia. reflexivity. Qed.
Lemma s32_same : forall x, 0 <= x < 4294967296 -> R.s32 x = N.s32 x.
Proof. intros x H. unfold R.s32,N.s32. rewrite Z.mod_small by lia. reflexivity. Qed.

Lemma neon_sign_extend_byte : forall x, 0 <= x < 256 ->
 N.s16 (N.nl_movl_s8 x) = R.s8 x.
Proof.
 intros x H. unfold N.nl_movl_s8,N.w16.
 rewrite <- s8_same by exact H.
 rewrite <- s16_same by (apply Z.mod_pos_bound;lia).
 change (R.s16 (R.u16 (R.s8 x)) = R.s8 x).
 apply R.s16_u16_small. pose proof (R.s8_range x). lia.
Qed.

Lemma neon_mac_is_rvv_widening : forall acc b a,
 0 <= acc < 4294967296 -> 0 <= b < 256 -> 0 <= a < 256 ->
 N.nl_mlal_s16 acc (N.nl_movl_s8 b) (N.nl_movl_s8 a) =
 R.rv_wadd32_16 acc (R.rv_wmul8_16 b a).
Proof.
 intros acc b a Hacc Hb Ha.
 unfold N.nl_mlal_s16. rewrite !neon_sign_extend_byte by assumption.
 rewrite <- s32_same by exact Hacc.
 rewrite R.rv_wadd32_16_signed, R.rv_wmul8_16_exact.
 reflexivity.
Qed.

Lemma rvv_widening_is_mac32 : forall acc b a,
 R.rv_wadd32_16 acc (R.rv_wmul8_16 b a) = mac32 acc (R.s8 b) (R.s8 a).
Proof.
 intros. unfold R.rv_wadd32_16. rewrite R.rv_wmul8_16_exact.
 reflexivity.
Qed.

Lemma both_unpack_low : forall x,
 N.nl_shl8 x 4 = R.rv_sll8 x 4.
Proof.
 intro x. rewrite R.rv_sll8_mul.
 reflexivity.
Qed.
Lemma both_unpack_high : forall x,
 Z.land x 240 = R.rv_and8 x (-16).
Proof. reflexivity. Qed.

Lemma both_asr4 : forall acc, 0 <= acc < 4294967296 ->
 N.nl_shr_s32 acc 4 = R.rv_sra32 acc 4.
Proof.
 intros acc H. unfold N.nl_shr_s32,R.rv_sra32.
 rewrite <- s32_same by exact H. reflexivity.
Qed.
Lemma both_scvtf : forall acc, 0 <= acc < 4294967296 ->
 N.nl_scvtf acc = R.rv_fcvt_f_x acc.
Proof.
 intros acc H. unfold N.nl_scvtf,R.rv_fcvt_f_x.
 rewrite <- s32_same by exact H. reflexivity.
Qed.
Lemma both_integer_to_float : forall acc, 0 <= acc < 4294967296 ->
 N.nl_scvtf (N.nl_shr_s32 acc 4) = R.rv_fcvt_f_x (R.rv_sra32 acc 4).
Proof.
 intros acc H. rewrite both_asr4 by exact H.
 apply both_scvtf. unfold R.rv_sra32,R.u32. apply Z.mod_pos_bound;lia.
Qed.

Lemma small_vsetvl_exact : forall cap vf avl,
 0 < avl <= cap -> R.vsl_ok cap vf -> R.vsl_app vf avl = avl.
Proof.
 intros cap vf avl Ha H. unfold R.vsl_ok in H.
 specialize (H avl ltac:(lia)). unfold R.vsetvl_rel in H.
 unfold R.vsl_app. lia.
Qed.

Definition byte_terms (xs:list (Z*Z)) := Forall (fun ba =>
 0 <= fst ba < 256 /\ 0 <= snd ba < 256) xs.
Fixpoint neon_fold (acc:Z) (xs:list (Z*Z)) : Z := match xs with
 | nil => acc
 | (b,a)::rest => neon_fold
    (N.nl_mlal_s16 acc (N.nl_movl_s8 b) (N.nl_movl_s8 a)) rest
 end.
Fixpoint rvv_fold (acc:Z) (xs:list (Z*Z)) : Z := match xs with
 | nil => acc
 | (b,a)::rest => rvv_fold (R.rv_wadd32_16 acc (R.rv_wmul8_16 b a)) rest
 end.
Definition signed_terms (xs:list (Z*Z)) := map (fun ba =>
 (R.s8 (fst ba),R.s8 (snd ba))) xs.
Lemma widening_range : forall acc b a,
 0 <= R.rv_wadd32_16 acc (R.rv_wmul8_16 b a) < 4294967296.
Proof. intros. unfold R.rv_wadd32_16,R.u32. apply Z.mod_pos_bound;lia. Qed.
Theorem integer_folds_agree : forall xs acc,
 byte_terms xs -> 0 <= acc < 4294967296 -> neon_fold acc xs = rvv_fold acc xs.
Proof.
 induction xs as [|[b a] xs IH]; intros acc Hb Ha; [reflexivity|].
 inversion Hb as [|ba rest Hba Hrest]; subst. simpl in Hba.
 cbn [neon_fold rvv_fold].
 rewrite neon_mac_is_rvv_widening by tauto.
 apply IH; [exact Hrest|apply widening_range].
Qed.
Theorem rvv_fold_is_dot32 : forall xs acc,
 rvv_fold acc xs = dot32 acc (signed_terms xs).
Proof.
 induction xs as [|[b a] xs IH]; intro acc; [reflexivity|].
 cbn [rvv_fold signed_terms map fst snd dot32].
 rewrite rvv_widening_is_mac32. apply IH.
Qed.
Print Assumptions neon_mac_is_rvv_widening.
Print Assumptions rvv_widening_is_mac32.
Print Assumptions both_integer_to_float.
Print Assumptions small_vsetvl_exact.
Print Assumptions integer_folds_agree.
Print Assumptions rvv_fold_is_dot32.
