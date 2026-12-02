(* Numerical facts over the pinned unified models, not a C-kernel theorem. *)
From Coq Require Import ZArith Lia List.
From NeonLib Require Import NeonLib.
From VektoRvv Require Import RvvModel.
Import ListNotations.
Open Scope Z_scope.

Lemma signed16_agrees : forall a, 0 <= a < 65536 ->
  NeonLib.s16 a = RvvModel.s16 a.
Proof.
  intros a Ha. unfold NeonLib.s16, RvvModel.s16.
  rewrite Z.mod_small by exact Ha. reflexivity.
Qed.

Lemma rnu15_agrees : forall p,
  RvvModel.rv_round p 15 0 = (p + 16384) / 32768.
Proof.
  intros p. unfold RvvModel.rv_round.
  change (p / 32768 + RvvModel.b2z (32768 <=? 2 * (p mod 32768)) =
          (p + 16384) / 32768).
  pose proof (Z.mod_pos_bound p 32768 ltac:(lia)) as Hr.
  pose proof (Z.div_mod p 32768 ltac:(lia)) as Hp.
  unfold RvvModel.b2z. destruct (Z.leb_spec0 32768 (2 * (p mod 32768))).
  - apply Z.div_unique with (r := p mod 32768 - 16384); [left; lia | nia].
  - apply Z.div_unique with (r := p mod 32768 + 16384); [left; lia | nia].
Qed.

Theorem sqrdmulh_vsmul_rnu_agree : forall a b,
  0 <= a < 65536 -> 0 <= b < 65536 ->
  NeonLib.w16 (NeonLib.sat (-32768) 32767
    ((NeonLib.s16 a * NeonLib.s16 b + 16384) / 32768)) =
  RvvModel.rv_smul16 a b 0.
Proof.
  intros a b Ha Hb. unfold RvvModel.rv_smul16.
  rewrite rnu15_agrees.
  rewrite <- (signed16_agrees a Ha), <- (signed16_agrees b Hb).
  unfold NeonLib.w16, RvvModel.u16, NeonLib.sat, RvvModel.clampZ.
  rewrite Z.min_comm. reflexivity.
Qed.

Example neon_positive_boundary :
  NeonLib.n_vqmovn_s16
    (NeonLib.n_vqrdmulhq_s16 (repeat 65408 8) (repeat 32768 8)) =
  repeat 127 8.
Proof. vm_compute. reflexivity. Qed.

Example rvv_positive_boundary :
  RvvModel.rv_clip16_8 (RvvModel.rv_smul16 128 32768 0) 0 0 = 128.
Proof. vm_compute. reflexivity. Qed.

Example neon_negative_boundary :
  NeonLib.n_vqmovn_s16
    (NeonLib.n_vqrdmulhq_s16 (repeat 128 8) (repeat 32768 8)) =
  repeat 128 8.
Proof. vm_compute. reflexivity. Qed.

Example rvv_negative_boundary :
  RvvModel.rv_clip16_8 (RvvModel.rv_smul16 65408 32768 0) 0 0 = 127.
Proof. vm_compute. reflexivity. Qed.

Print Assumptions sqrdmulh_vsmul_rnu_agree.
Print Assumptions neon_positive_boundary.
Print Assumptions rvv_positive_boundary.
Print Assumptions neon_negative_boundary.
Print Assumptions rvv_negative_boundary.
