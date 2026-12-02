(* Compositions of pinned intrinsic functions; no local intrinsic definitions.
   These are arithmetic/model facts, not whole-C-kernel theorems. *)
From Coq Require Import ZArith List Lia.
From NeonLib Require Import NeonLib.
From VektoRvv Require Import RvvModel.
Import ListNotations.
Open Scope Z_scope.
Module N := NeonLib.NeonLib.
Module R := VektoRvv.RvvModel.

Definition neon_block (A B : list Z) (az bz ma mb sh oz lo hi : Z) :=
  let xa := N.n_vreinterpretq_s16_u16 (N.n_vsubl_u8 A (N.n_vdup_n_u8 az)) in
  let xb := N.n_vreinterpretq_s16_u16 (N.n_vsubl_u8 B (N.n_vdup_n_u8 bz)) in
  let low := N.n_vmlaq_s32
      (N.n_vmulq_s32 (N.n_vmovl_s16 (N.n_vget_low_s16 xa)) (N.n_vdupq_n_s32 ma))
      (N.n_vmovl_s16 (N.n_vget_low_s16 xb)) (N.n_vdupq_n_s32 mb) in
  let high := N.n_vmlaq_s32
      (N.n_vmulq_s32 (N.n_vmovl_s16 (N.n_vget_high_s16 xa)) (N.n_vdupq_n_s32 ma))
      (N.n_vmovl_s16 (N.n_vget_high_s16 xb)) (N.n_vdupq_n_s32 mb) in
  let halves := N.n_vcombine_s16
      (N.n_vqmovn_s32 (N.n_vrshlq_s32 low (N.n_vdupq_n_s32 (-sh))))
      (N.n_vqmovn_s32 (N.n_vrshlq_s32 high (N.n_vdupq_n_s32 (-sh)))) in
  let bytes := N.n_vqmovun_s16 (N.n_vqaddq_s16 halves (N.n_vdupq_n_s16 oz)) in
  N.n_vmin_u8 (N.n_vmax_u8 bytes (N.n_vdup_n_u8 lo)) (N.n_vdup_n_u8 hi).

(* Only the shift>=0 source branch. No claim about C definedness on arbitrary parameters. *)
Definition bopt_nonneg (vl : Z) (A B : list Z) (az bz ma mb sh oz lo hi : Z) :=
  let bias := R.s32 (R.u32 (-az*ma-bz*mb)) in
  let rounding := if 0 <? sh then 2^(sh-1) else 0 in
  let fb := R.rv_vmv_v_x_u32_list vl (bias+rounding+oz*2^sh) in
  let acc := if ma =? mb then
      R.rv_vmadd32_list vl
        (R.rv_vreinterpret (R.rv_vzext16_list vl (R.rv_vwaddu8_16_list vl A B))) fb ma
    else R.rv_vmacc32_list vl
      (R.rv_vmadd32_list vl (R.rv_vreinterpret (R.rv_vzext8_list vl A)) fb ma)
      (R.rv_vreinterpret (R.rv_vzext8_list vl B)) mb in
  let narrow := R.rv_vreinterpret (R.rv_vnsra_32_16_list vl acc sh) in
  R.rv_vmin_u8_list vl
    (R.rv_vmax_u8_list vl (R.rv_vnclipu_16_8_general_list vl narrow 0 2) lo) hi.

Lemma negative_neon : neon_block (repeat 0 8) (repeat 0 8) 1 0 1048576 1048576 20 0 0 255 = repeat 0 8.
Proof. vm_compute. reflexivity. Qed.
Lemma negative_bopt : bopt_nonneg 2 [0;0] [0;0] 1 0 1048576 1048576 20 0 0 255 = [255;255].
Proof. vm_compute. reflexivity. Qed.
Lemma fallback_neon : neon_block (repeat 0 8) (repeat 0 8) 1 0 1048576 524288 20 0 0 255 = repeat 0 8.
Proof. vm_compute. reflexivity. Qed.
Lemma fallback_bopt : bopt_nonneg 2 [0;0] [0;0] 1 0 1048576 524288 20 0 0 255 = [255;255].
Proof. vm_compute. reflexivity. Qed.
Lemma positive_neon : neon_block (repeat 3 8) (repeat 255 8) 0 0 2088960 2088960 13 0 0 255 = repeat 255 8.
Proof. vm_compute. reflexivity. Qed.
Lemma positive_bopt : bopt_nonneg 2 [3;3] [255;255] 0 0 2088960 2088960 13 0 0 255 = [254;254].
Proof. vm_compute. reflexivity. Qed.

(* Algebra needed by V-003, separately from bit-pattern and C loop bridges. *)
Lemma saturating_finish (x oz : Z) : 0 <= oz <= 255 ->
  R.clampZ 0 255 (R.clampZ (-32768) 32767 (R.clampZ (-32768) 32767 x + oz)) =
  R.clampZ 0 255 (x+oz).
Proof. intros. unfold R.clampZ. lia. Qed.

Print Assumptions negative_neon.
Print Assumptions negative_bopt.
Print Assumptions fallback_neon.
Print Assumptions fallback_bopt.
Print Assumptions positive_neon.
Print Assumptions positive_bopt.
Print Assumptions saturating_finish.
