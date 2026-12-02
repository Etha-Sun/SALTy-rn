From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From ArgmaxPool Require Export NeonRows CursorFacts.
Import Snaive_C_Rules64. Local Open Scope Z_scope. Local Open Scope sac.
Lemma row_native_offset : forall E pix row,
 pool_valid E ->0<=pix<env_pixels E ->0<=row<env_rows E ->
 unsigned_last_nbits(unsigned_last_nbits(row_ptr E pix row)64+offset_at E pix)64=row_at E pix row.
Proof.
 intros E pix row HV HP HR.
 pose proof(row_native_address E pix row 0 HV HP HR ltac:(unfold pool_valid in HV;intuition lia))as H.
 rewrite !Z.mul_0_l,!Z.mul_0_r,!Z.add_0_r in H.
 assert(HE:u64(offset_at E pix)=offset_at E pix).
 { apply u64_id. unfold offset_at,u64;apply Z.mod_pos_bound;lia. }
 rewrite HE in H;exact H.
Qed.
Lemma output_cursor_positive : forall E pix done,pool_valid E ->0<=pix<env_pixels E ->0<=done ->0<output_at E pix+4*done.
Proof.
 intros E pix done HV HP HD.
 destruct(pool_valid_output E pix HV HP)as[HA[HI HE]].
 assert(HB:bounded_buffer(env_obase E)(Zlength(env_O E))4)by(unfold pool_valid in HV;tauto).
 unfold bounded_buffer in HB;lia.
Qed.
Lemma a_prev_ptr_zero : forall base p,p<>0 ->a_prev_ptr base p=0->base=0.
Proof. intros base p HP;unfold a_prev_ptr;destruct(Z.eqb_spec base 0);intuition. Qed.
Lemma a_prev_ptr_nonzero : forall base p,a_prev_ptr base p<>0 ->base<>0.
Proof. intros base p H ->. unfold a_prev_ptr in H;rewrite Z.eqb_refl in H;contradiction. Qed.
