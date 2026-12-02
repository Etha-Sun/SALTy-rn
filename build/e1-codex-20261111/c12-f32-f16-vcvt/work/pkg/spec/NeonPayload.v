(* The exact four-lane output composition in test_neon_entail_wit_4. *)
From Coq Require Import ZArith List.
From NeonLib Require Import NeonLib.
Local Open Scope Z_scope.
Definition c12_actual_neon_pack (X V:list Z):list Z :=
(n_vst1_u16 ((n_vorr_u16 ((n_vbsl_u16 ((n_vmovn_u32 ((n_vcgtq_u32 ((n_vreinterpretq_u32_f32 ((n_vabsq_f32 (X))))) ((n_vdupq_n_u32 (2139095040))))))) ((n_vget_low_u16 ((n_vdupq_n_u16 (32256))))) ((n_vadd_u16 ((n_vand_u16 ((n_vmovn_u32 ((n_vreinterpretq_u32_f32 (V))))) ((n_vget_low_u16 ((n_vdupq_n_u16 (4095))))))) ((n_vand_u16 ((n_vshrn_n_u32 ((n_vreinterpretq_u32_f32 (V))) (13))) ((n_vget_low_u16 ((n_vdupq_n_u16 (31744))))))))))) ((n_vand_u16 ((n_vshrn_n_u32 ((n_vreinterpretq_u32_f32 (X))) (16))) ((n_vget_low_u16 ((n_vdupq_n_u16 (32768)))))))))).
