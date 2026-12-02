From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From ArgmaxPool Require Export NeonPrefix NeonStores ByteWindow.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Lemma a_output_overwrite : forall E pix base done n,
 pool_valid E ->0<=pix<env_pixels E ->0<=done ->0<=n ->done+n<=env_channels E ->
 FloatArray.mixed_full(env_obase E)(Zlength(env_O E))(a_output E pix base done)|--
 FloatArray.undef_full(output_at E pix+4*done)n **
 float_window_frame(env_obase E)(Zlength(env_O E))(a_output E pix base done)(output_ix E pix+done)n.
Proof.
 intros E pix base done n HV HP HD HN HB.
 destruct(pool_valid_output E pix HV HP)as[HA[HI[HE Hrest]]].
 rewrite HA. replace(env_obase E+4*output_ix E pix+4*done)with(env_obase E+(output_ix E pix+done)*4)by lia.
 apply float_window_overwrite;lia.
Qed.
Lemma a_index_overwrite : forall E pix base done n,
 pool_valid E ->0<=pix<env_pixels E ->0<=done ->0<=n ->done+n<=env_channels E ->
 UIntArray.mixed_full(env_ibase E)(Zlength(env_I E))(a_index E pix base done)|--
 UIntArray.undef_full(index_at E pix+4*done)n **
 uint_window_frame(env_ibase E)(Zlength(env_I E))(a_index E pix base done)(index_ix E pix+done)n.
Proof.
 intros E pix base done n HV HP HD HN HB.
 destruct(pool_valid_output E pix HV HP)as[H1[H2[H3[HA[HI HE]]]]].
 rewrite HA. replace(env_ibase E+4*index_ix E pix+4*done)with(env_ibase E+(index_ix E pix+done)*4)by lia.
 apply uint_window_overwrite;lia.
Qed.
Lemma a_output_store : forall E pix base done n X,
 pool_valid E ->0<=pix<env_pixels E ->0<=done ->0<=n ->done+n<=env_channels E ->
 X=result_values E pix(a_rows E base)done n ->
 FloatArray.full(output_at E pix+4*done)n X **
 float_window_frame(env_obase E)(Zlength(env_O E))(a_output E pix base done)(output_ix E pix+done)n|--
 FloatArray.mixed_full(env_obase E)(Zlength(env_O E))(a_output E pix base(done+n)).
Proof.
 intros E pix base done n X HV HP HD HN HB HX.
 rewrite <-(a_output_extend E pix base done n X HV HP HD HN HB HX).
 destruct(pool_valid_output E pix HV HP)as[HA[HI[HE Hrest]]].
 rewrite HA. replace(env_obase E+4*output_ix E pix+4*done)with(env_obase E+(output_ix E pix+done)*4)by lia.
 pose proof(a_pass_lengths E pix base done HV HP ltac:(lia))as HL. apply float_window_store;intuition lia.
Qed.
Lemma a_index_store : forall E pix base done n X,
 pool_valid E ->0<=pix<env_pixels E ->0<=done ->0<=n ->done+n<=env_channels E ->
 X=result_indices E pix(a_rows E base)done n ->
 UIntArray.full(index_at E pix+4*done)n X **
 uint_window_frame(env_ibase E)(Zlength(env_I E))(a_index E pix base done)(index_ix E pix+done)n|--
 UIntArray.mixed_full(env_ibase E)(Zlength(env_I E))(a_index E pix base(done+n)).
Proof.
 intros E pix base done n X HV HP HD HN HB HX.
 rewrite <-(a_index_extend E pix base done n X HV HP HD HN HB HX).
 destruct(pool_valid_output E pix HV HP)as[H1[H2[H3[HA[HI HE]]]]].
 rewrite HA. replace(env_ibase E+4*index_ix E pix+4*done)with(env_ibase E+(index_ix E pix+done)*4)by lia.
 pose proof(a_pass_lengths E pix base done HV HP ltac:(lia))as HL. apply uint_window_store;intuition lia.
Qed.
