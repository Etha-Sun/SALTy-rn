From Coq Require Import ZArith List Lia.
From NeonLib Require Import NeonLib.
From VektoRvv Require Import RvvModel.
Import ListNotations.
Open Scope Z_scope.
(* Exact compositions of library functions, not independent intrinsic definitions. *)
Definition neon_block (a b az bz scale oz lo hi : Z) : list Z :=
 let xa := n_vsubl_s8 (repeat (NeonLib.w8 a) 8) (n_vdup_n_s8 az) in
 let xb := n_vsubl_s8 (repeat (NeonLib.w8 b) 8) (n_vdup_n_s8 bz) in
 let low := n_vmull_s16 (n_vget_low_s16 xa) (n_vget_low_s16 xb) in
 let high := n_vmull_s16 (n_vget_high_s16 xa) (n_vget_high_s16 xb) in
 let sc := n_vdupq_n_f32 (NeonLib.of32 scale) in
 let bias := n_vdupq_n_f32 (NeonLib.of32 1262485504) in
 let sub := n_vdupq_n_s32 (1262485504-oz) in
 let l := n_vqsubq_s32 (n_vreinterpretq_s32_f32 (n_vaddq_f32 (n_vmulq_f32 (n_vcvtq_f32_s32 low) sc) bias)) sub in
 let h := n_vqsubq_s32 (n_vreinterpretq_s32_f32 (n_vaddq_f32 (n_vmulq_f32 (n_vcvtq_f32_s32 high) sc) bias)) sub in
 n_vmin_s8 (n_vmax_s8 (n_vqmovn_s16 (n_vqmovn_high_s32 (n_vqmovn_s32 l) h)) (n_vdup_n_s8 lo)) (n_vdup_n_s8 hi).
Definition rvv_block (vl a b az bz scale oz lo hi : Z) : list Z :=
 let xa := rv_vwsub8_16_list vl (repeat (RvvModel.u8 a) (Z.to_nat vl)) az in
 let xb := rv_vwsub8_16_list vl (repeat (RvvModel.u8 b) (Z.to_nat vl)) bz in
 let acc := rv_vwmul16_32_list vl xa xb in
 let fp := rv_vfcvt_f_x_list vl acc in
 let zp := repeat (rv_fcvt_f_x (RvvModel.u32 oz)) (Z.to_nat vl) in
 let fma := rv_vfmadd_vf_list vl fp zp scale in
 let cvt := rv_vfncvt_x_f_16_list vl fma in
 let out := rv_vnclip_16_8_general_list vl cvt 0 2 in
 rv_vmin_s8_list vl (rv_vmax_s8_list vl out lo) hi.
Example neon_tie : neon_block 1 1 0 0 1056964608 1 (-128) 127 = repeat 1 8.
Proof. vm_compute. reflexivity. Qed.
Example rvv_tie : rvv_block 1 1 1 0 0 1056964608 1 (-128) 127 = [2].
Proof. vm_compute. reflexivity. Qed.
Theorem strict_lane_counterexample :
 hd 0 (neon_block 1 1 0 0 1056964608 1 (-128) 127) <>
 hd 0 (rvv_block 1 1 1 0 0 1056964608 1 (-128) 127).
Proof. rewrite neon_tie, rvv_tie. simpl. lia. Qed.
Print Assumptions neon_tie.
Print Assumptions rvv_tie.
Print Assumptions strict_lane_counterexample.
