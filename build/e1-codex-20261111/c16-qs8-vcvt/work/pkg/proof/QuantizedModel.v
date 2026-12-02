(* Independent arithmetic evidence using the released intrinsic models.
   This file does not assert either C kernel's function-body correctness. *)
From Coq Require Import ZArith List Lia.
From NeonLib Require Import NeonLib NeonLibFacts.
From VektoRvv Require Import RvvModel.
Import ListNotations.
Local Open Scope Z_scope.

Definition neon_values (X : list Z) (izp m ozp : Z) : list Z :=
  n_vqmovn_s16
    (n_vqaddq_s16
      (n_vqrdmulhq_s16
        (n_vshlq_n_s16 (n_vsubw_s8 (n_vdupq_n_s16 izp) X) 7)
        (n_vdupq_n_s16 (-m)))
      (n_vdupq_n_s16 ozp)).

Definition bopt_values (vl : Z) (X : list Z) (izp m ozp : Z) : list Z :=
  rv_vsadd8_list vl
    (rv_vnclip_16_8_general_list vl
      (rv_vsmul16_vx_list vl
        (rv_vwsub8_16_list vl X izp)
        (u16 (s16 m * 128)) 0) 0 2) ozp.

Lemma multiplier_256_counterexample :
  NeonLib.lane 0 (neon_values [1] 0 256 0) = 1 /\
  bopt_values 1 [1] 0 256 0 = [255].
Proof. vm_compute. auto. Qed.
Lemma multiplier_512_counterexample :
  NeonLib.lane 0 (neon_values [1] 0 512 0) = 2 /\
  bopt_values 1 [1] 0 512 0 = [0].
Proof. vm_compute. auto. Qed.
Lemma early_saturation_counterexample :
  NeonLib.lane 0 (neon_values [127] (-128) 255 (-100)) = 127 /\
  bopt_values 1 [127] (-128) 255 (-100) = [27].
Proof. vm_compute. auto. Qed.

(* Same rounding identity used by the historical qcv_qrdmulh_equiv,
   now stated directly against the released RVV model. *)
Lemma rnu15_formula : forall p,
  rv_round p 15 0 = (p + 16384) / 32768.
Proof.
  intro p. unfold rv_round, b2z.
  change (p / 32768 + (if 32768 <=? 2 * (p mod 32768) then 1 else 0)
          = (p + 16384) / 32768).
  pose proof (Z.div_mod p 32768 ltac:(lia)) as Hdiv.
  pose proof (Z.mod_pos_bound p 32768 ltac:(lia)) as Hrem.
  destruct (Z.leb_spec 32768 (2 * (p mod 32768))).
  - apply Z.div_unique with (r := p mod 32768 - 16384); [left; lia | lia].
  - apply Z.div_unique with (r := p mod 32768 + 16384); [left; lia | lia].
Qed.

Lemma smul_matches_neon_rounding : forall a b,
  rv_smul16 a b 0 =
  u16 (clampZ (-32768) 32767 ((RvvModel.s16 a * RvvModel.s16 b + 16384) / 32768)).
Proof. intros. unfold rv_smul16. rewrite rnu15_formula. reflexivity. Qed.

Lemma released_qrdmulh_bridge : forall a b,
  0 <= a < 65536 -> 0 <= b < 65536 ->
  rv_smul16 a b 0 = NeonLib.lane 0 (n_vqrdmulhq_s16 [a] [b]).
Proof.
  intros a b Ha Hb.
  change (rv_smul16 a b 0 =
    NeonLib.w16 (NeonLib.sat (-32768) 32767
      ((NeonLib.s16 a * NeonLib.s16 b + 16384) / 32768))).
  unfold rv_smul16. rewrite rnu15_formula.
  unfold RvvModel.s16. rewrite !Z.mod_small by lia.
  unfold u16, NeonLib.w16, clampZ, NeonLib.sat, NeonLib.s16.
  rewrite Z.min_comm.
  reflexivity.
Qed.

Print Assumptions multiplier_256_counterexample.
Print Assumptions multiplier_512_counterexample.
Print Assumptions early_saturation_counterexample.
Print Assumptions rnu15_formula.
Print Assumptions smul_matches_neon_rounding.
Print Assumptions released_qrdmulh_bridge.
