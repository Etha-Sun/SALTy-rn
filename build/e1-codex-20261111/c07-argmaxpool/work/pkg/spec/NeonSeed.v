From Coq Require Import ZArith List Lia.
From ArgmaxPool Require Export NeonScan NeonAddresses.
From ArgmaxPool Require Import BitPool.
Local Open Scope Z_scope.
Lemma a_seed_first : forall E pix ch active X,
 0<env_rows E->0<=active<=4->row_match E pix(a_row E 0 0)ch active X ->
 a_regs E pix 0 ch 1 active X(a_rep 0).
Proof.
 intros E pix ch active X HK HA HX.
 rewrite(a_row_zero E 0 ltac:(lia))in HX.
 unfold a_regs. rewrite Z.add_0_l,Z.min_r by lia.
 intros j Hj. rewrite pool_value_one. rewrite a_rep_lane by lia.
 change ((N.lane j X,0)=(row_bits E pix 0(ch+j),0)).
 rewrite HX by assumption;reflexivity.
Qed.
Lemma a_seed_continue : forall E pix base ch active V I X,
 0<base<env_rows E->0<=active<=4->regs_match E pix ch base active V I ->
 row_match E pix(a_row E base 0)ch active X ->
 a_regs E pix base ch 1 active
 (N.n_vbslq_f32(N.n_vcgtq_f32 X V)X V)
 (N.n_vbslq_u32(N.n_vcgtq_f32 X V)(a_rep base)I).
Proof.
 intros E pix base ch active V I X HB HA HV HX.
 rewrite(a_row_zero E base ltac:(lia))in HX.
 unfold a_regs. rewrite Z.min_r by lia.
 intros j Hj.
 rewrite(neon_observed_update E pix ch base base active V I X base ltac:(lia) HA HV HX j Hj).
 rewrite pool_value_step by lia. unfold row_candidate. symmetry;apply bit_step_index_mod.
Qed.
