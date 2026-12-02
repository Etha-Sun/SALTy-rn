From Coq Require Import ZArith List.
From NeonLib Require Import NeonLib.
Open Scope Z_scope.
Definition qs8_neon_block8 (azp bzp am bm sh ozp omin omax : Z) (A B : list Z) : list Z :=
  let xa := n_vsubl_s8 (n_vld1_s8 A) (n_vdup_n_s8 azp) in
  let xb := n_vsubl_s8 (n_vld1_s8 B) (n_vdup_n_s8 bzp) in
  let lo := n_vmlaq_s32
    (n_vmulq_s32 (n_vmovl_s16 (n_vget_low_s16 xa)) (n_vdupq_n_s32 am))
    (n_vmovl_s16 (n_vget_low_s16 xb)) (n_vdupq_n_s32 bm) in
  let hi := n_vmlaq_s32
    (n_vmulq_s32 (n_vmovl_s16 (n_vget_high_s16 xa)) (n_vdupq_n_s32 am))
    (n_vmovl_s16 (n_vget_high_s16 xb)) (n_vdupq_n_s32 bm) in
  let h := n_vqaddq_s16
    (n_vcombine_s16 (n_vqmovn_s32 (n_vrshlq_s32 lo (n_vdupq_n_s32 (-sh))))
                    (n_vqmovn_s32 (n_vrshlq_s32 hi (n_vdupq_n_s32 (-sh)))))
    (n_vdupq_n_s16 ozp) in
  n_vmin_s8 (n_vmax_s8 (n_vqmovn_s16 h) (n_vget_low_s8 (n_vdupq_n_s8 omin)))
           (n_vget_low_s8 (n_vdupq_n_s8 omax)).

Definition qs8_neon_raw8 (azp bzp am bm sh ozp omin omax : Z) (A B : list Z) : list Z :=
  let xa := n_vsubl_s8 (n_vld1_s8 A) (n_vdup_n_s8 azp) in
  let xb := n_vsubl_s8 (n_vld1_s8 B) (n_vdup_n_s8 bzp) in
  let lo := n_vmlaq_s32
    (n_vmulq_s32 (n_vmovl_s16 (n_vget_low_s16 xa)) (n_vdupq_n_s32 am))
    (n_vmovl_s16 (n_vget_low_s16 xb)) (n_vdupq_n_s32 bm) in
  let hi := n_vmlaq_s32
    (n_vmulq_s32 (n_vmovl_s16 (n_vget_high_s16 xa)) (n_vdupq_n_s32 am))
    (n_vmovl_s16 (n_vget_high_s16 xb)) (n_vdupq_n_s32 bm) in
  let h := n_vqaddq_s16
    (n_vcombine_s16 (n_vqmovn_s32 (n_vrshlq_s32 lo (n_vdupq_n_s32 (-sh))))
                    (n_vqmovn_s32 (n_vrshlq_s32 hi (n_vdupq_n_s32 (-sh)))))
    (n_vdupq_n_s16 ozp) in
  n_vqmovn_s16 h.

Definition qs8_neon_block16 (azp bzp am bm sh ozp omin omax : Z) (A B : list Z) : list Z :=
 n_vminq_s8 (n_vmaxq_s8
  (n_vcombine_s8 (qs8_neon_raw8 azp bzp am bm sh ozp omin omax (win_get 0 8 A) (win_get 0 8 B))
   (qs8_neon_raw8 azp bzp am bm sh ozp omin omax (win_get 8 8 A) (win_get 8 8 B)))
  (n_vdupq_n_s8 omin)) (n_vdupq_n_s8 omax).
