From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From VektoRvv Require Import RvvModel.
From ArgmaxPool Require Export PoolEnv PoolFacts.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Lemma env_output_overwrite : forall E pix done vl,
 pool_valid E ->0<=pix<env_pixels E ->0<=done ->0<=vl ->done+vl<=env_channels E ->
 FloatArray.mixed_full (env_obase E) (Zlength(env_O E)) (prefix_output E pix done) |--
 FloatArray.undef_full (output_at E pix+4*done) vl **
 float_window_frame (env_obase E) (Zlength(env_O E)) (prefix_output E pix done) (output_ix E pix+done) vl.
Proof.
 intros E pix done vl HV HP HD HL HB.
 destruct(pool_valid_output E pix HV HP)as[HA[HI[HE Hrest]]].
 rewrite HA. replace(env_obase E+4*output_ix E pix+4*done)with(env_obase E+(output_ix E pix+done)*4)by lia.
 apply float_window_overwrite;lia.
Qed.
Lemma env_index_overwrite : forall E pix done vl,
 pool_valid E ->0<=pix<env_pixels E ->0<=done ->0<=vl ->done+vl<=env_channels E ->
 UIntArray.mixed_full (env_ibase E) (Zlength(env_I E)) (prefix_index E pix done) |--
 UIntArray.undef_full (index_at E pix+4*done) vl **
 uint_window_frame (env_ibase E) (Zlength(env_I E)) (prefix_index E pix done) (index_ix E pix+done) vl.
Proof.
 intros E pix done vl HV HP HD HL HB.
 destruct(pool_valid_output E pix HV HP)as[HX[HY[HZ[HA[HI HE]]]]].
 rewrite HA. replace(env_ibase E+4*index_ix E pix+4*done)with(env_ibase E+(index_ix E pix+done)*4)by lia.
 apply uint_window_overwrite;lia.
Qed.
Lemma env_output_store : forall E pix done vl V,
 pool_valid E ->0<=pix<env_pixels E ->0<=done ->0<=vl ->done+vl<=env_channels E ->
 FloatArray.full (output_at E pix+4*done) vl (rv_vse_f32_list vl V) **
 float_window_frame (env_obase E) (Zlength(env_O E)) (prefix_output E pix done) (output_ix E pix+done) vl |--
 FloatArray.mixed_full (env_obase E) (Zlength(env_O E)) (written_output E pix done vl V).
Proof.
 intros E pix done vl V HV HP HD HL HB.
 destruct(pool_valid_output E pix HV HP)as[HA[HI[HE Hrest]]].
 destruct(prefix_lengths E pix done HV HP ltac:(lia))as[HO HX].
 rewrite HA. replace(env_obase E+4*output_ix E pix+4*done)with(env_obase E+(output_ix E pix+done)*4)by lia.
 unfold written_output. apply float_window_store;lia.
Qed.
Lemma env_index_store : forall E pix done vl V,
 pool_valid E ->0<=pix<env_pixels E ->0<=done ->0<=vl ->done+vl<=env_channels E ->
 UIntArray.full (index_at E pix+4*done) vl (rv_vse_u32_list vl V) **
 uint_window_frame (env_ibase E) (Zlength(env_I E)) (prefix_index E pix done) (index_ix E pix+done) vl |--
 UIntArray.mixed_full (env_ibase E) (Zlength(env_I E)) (written_index E pix done vl V).
Proof.
 intros E pix done vl V HV HP HD HL HB.
 destruct(pool_valid_output E pix HV HP)as[HX[HY[HZ[HA[HI HE]]]]].
 destruct(prefix_lengths E pix done HV HP ltac:(lia))as[HOlen HIlen].
 rewrite HA. replace(env_ibase E+4*index_ix E pix+4*done)with(env_ibase E+(index_ix E pix+done)*4)by lia.
 unfold written_index. apply uint_window_store;lia.
Qed.
