From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From ArgmaxPool Require Export PoolEnv PoolFacts.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Lemma u64_id : forall x,0<=x<18446744073709551616 ->u64 x=x.
Proof. intros;unfold u64;apply Z.mod_small;assumption. Qed.
Lemma pool_native_values : forall E,pool_valid E ->native_values E.
Proof. intros E H;unfold pool_valid in H;tauto. Qed.
Lemma row_native_address : forall E pix row ch,
 pool_valid E ->0<=pix<env_pixels E ->0<=row<env_rows E ->0<=ch<=env_channels E+3 ->
 unsigned_last_nbits (unsigned_last_nbits (row_ptr E pix row) 64+u64(offset_at E pix+ch*4))64=
 row_at E pix row+4*ch.
Proof.
 intros E pix row ch HV HP HR HC.
 destruct(pool_valid_row E pix row HV HP HR)as[HA[HI[HE HS]]].
 assert(HF:bounded_buffer (env_fbase E) (Zlength(env_F E)) 4)by(unfold pool_valid in HV;tauto).
 unfold bounded_buffer in HF.
 change(u64(u64(row_ptr E pix row)+u64(offset_at E pix+ch*4))=row_at E pix row+4*ch).
 unfold u64 at 1 2 3. rewrite Z.add_mod_idemp_l,Z.add_mod_idemp_r by lia.
 replace(row_ptr E pix row+(offset_at E pix+ch*4))with((row_ptr E pix row+offset_at E pix)+4*ch)by lia.
 rewrite <-Z.add_mod_idemp_l by lia.
 change(u64(row_at E pix row+4*ch)=row_at E pix row+4*ch).
 apply u64_id;rewrite HA;lia.
Qed.
Lemma table_native_step : forall E pix,
 u64(table_at E pix+env_input_inc E)=table_at E (pix+1).
Proof. intros;unfold table_at,u64;rewrite Z.add_mod_idemp_l by lia;f_equal;ring. Qed.
Lemma offset_native_step : forall E pix,
 u64(offset_at E pix+env_stride E)=offset_at E (pix+1).
Proof. intros;unfold offset_at,u64;rewrite Z.add_mod_idemp_l by lia;f_equal;ring. Qed.
Lemma output_native_step : forall E pix,
 u64(output_at E pix+env_output_inc E)=output_at E (pix+1).
Proof. intros;unfold output_at,u64;rewrite Z.add_mod_idemp_l by lia;f_equal;ring. Qed.
Lemma index_native_step : forall E pix,
 u64(index_at E pix+env_index_inc E)=index_at E (pix+1).
Proof. intros;unfold index_at,u64;rewrite Z.add_mod_idemp_l by lia;f_equal;ring. Qed.
