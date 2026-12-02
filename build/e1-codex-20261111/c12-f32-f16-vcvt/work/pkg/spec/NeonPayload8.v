(* The exact eight-lane output composition in test_neon_entail_wit_2. *)
From Coq Require Import ZArith List.
From NeonLib Require Import NeonLib.
Local Open Scope Z_scope.
Definition c12_actual_neon_pack8 (X0 X1 V0 V1:list Z):list Z :=
(n_vst1q_u16 ((n_vorrq_u16 ((n_vbslq_u16 ((n_vcombine_u16 ((n_vmovn_u32 ((n_vcgtq_u32 ((n_vreinterpretq_u32_f32 ((n_vabsq_f32 (X0))))) ((n_vdupq_n_u32 (2139095040))))))) ((n_vmovn_u32 ((n_vcgtq_u32 ((n_vreinterpretq_u32_f32 ((n_vabsq_f32 (X1))))) ((n_vdupq_n_u32 (2139095040))))))))) ((n_vdupq_n_u16 (32256))) ((n_vaddq_u16 ((n_vandq_u16 ((n_vcombine_u16 ((n_vmovn_u32 ((n_vreinterpretq_u32_f32 (V0))))) ((n_vmovn_u32 ((n_vreinterpretq_u32_f32 (V1))))))) ((n_vdupq_n_u16 (4095))))) ((n_vandq_u16 ((n_vcombine_u16 ((n_vshrn_n_u32 ((n_vreinterpretq_u32_f32 (V0))) (13))) ((n_vshrn_n_u32 ((n_vreinterpretq_u32_f32 (V1))) (13))))) ((n_vdupq_n_u16 (31744))))))))) ((n_vandq_u16 ((n_vcombine_u16 ((n_vshrn_n_u32 ((n_vreinterpretq_u32_f32 (X0))) (16))) ((n_vshrn_n_u32 ((n_vreinterpretq_u32_f32 (X1))) (16))))) ((n_vdupq_n_u16 (32768)))))))).
