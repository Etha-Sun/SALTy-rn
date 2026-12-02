From Coq Require Import ZArith List Lia String.
From SimpleC.SL Require Import Mem SeparationLogic.
From NeonLib Require Import NeonLib NeonLibFacts.
From Qs8Model Require Import KernelModel MemoryModel BorrowWindow NeonConstants NeonVectorFacts NeonPipeline NeonRead ReadFacts.
From Qs8Model Require Import CommonAuto.
From Qs8Neon Require Import Auto.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Ltac qs8_resolve_relations := repeat first [
 match goal with H:n_vmulq_f32_rel _ _ _ |- _ => apply qs8_resolve_mul in H;subst end |
 match goal with H:n_vaddq_f32_rel _ _ _ |- _ => apply qs8_resolve_add in H;subst end].
Ltac qs8_neon_vec :=
 match goal with |- context[n_vst1_s8(n_vmin_s8(n_vmax_s8 ?Q(n_vdup_n_s8 ?lo))(n_vdup_n_s8 ?hi))] =>
 let V:=constr:(n_vst1_s8(n_vmin_s8(n_vmax_s8 Q(n_vdup_n_s8 lo))(n_vdup_n_s8 hi))) in
 match Q with context[n_vmull_s16
  (n_vget_low_s16(n_vsubl_s8(n_vld1_s8(win_get ?k 8(qs8_rd_values ?pad ?MM ?pa)))(n_vdup_n_s8 ?az)))
  (n_vget_low_s16(n_vsubl_s8(n_vld1_s8(win_get ?k 8(qs8_rd_values ?pad ?MM ?pb)))(n_vdup_n_s8 ?bz)))] =>
 match Q with context[n_vdupq_n_s32(1262485504-?oz)] =>
 match Q with context[n_vmulq_f32 ?X(n_vdupq_n_f32 ?sc)] =>
 let E:=fresh in assert(E:V=qs8_neon_segment MM pa pb az bz sc oz lo hi k 8) by
 (change(n_vst1_s8(qs8_neon_words(win_get k 8(qs8_rd_values pad MM pa))(win_get k 8(qs8_rd_values pad MM pb))az bz sc oz lo hi)=
 qs8_neon_segment MM pa pb az bz sc oz lo hi k 8);apply qs8_neon_read_output;auto;lia);
 rewrite E;clear E
 end end end end.
Ltac qs8_neon_word_fold := repeat
 match goal with |- context[n_vmin_s8(n_vmax_s8 ?Q(n_vdup_n_s8 ?lo))(n_vdup_n_s8 ?hi)] =>
 let W:=constr:(n_vmin_s8(n_vmax_s8 Q(n_vdup_n_s8 lo))(n_vdup_n_s8 hi)) in
 match Q with context[n_vmull_s16
  (n_vget_low_s16(n_vsubl_s8(n_vld1_s8 ?A)(n_vdup_n_s8 ?az)))
  (n_vget_low_s16(n_vsubl_s8(n_vld1_s8 ?B)(n_vdup_n_s8 ?bz)))] =>
 match Q with context[n_vdupq_n_s32(1262485504-?oz)] =>
 match Q with context[n_vmulq_f32 ?X(n_vdupq_n_f32 ?sc)] =>
 change W with(qs8_neon_words A B az bz sc oz lo hi)
 end end end end.
