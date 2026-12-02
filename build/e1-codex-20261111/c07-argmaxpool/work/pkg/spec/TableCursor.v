From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From ArgmaxPool Require Export CursorFacts.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Lemma table_cursor_range : forall E pix row,pool_valid E ->0<=pix<env_pixels E ->0<=row<=env_rows E ->
 0<=env_pbase E+8*(table_ix E pix+row)<18446744073709551616.
Proof.
 intros E pix row HV HP HR.
 destruct(pool_valid_table E pix HV HP)as[HA[HI HE]].
 assert(HB:bounded_buffer(env_pbase E)(Zlength(env_P E))8)by(unfold pool_valid in HV;tauto).
 unfold bounded_buffer in HB;lia.
Qed.
Lemma table_cursor_cast : forall E pix row,pool_valid E ->0<=pix<env_pixels E ->0<=row<=env_rows E ->
 unsigned_last_nbits(env_pbase E+8*(table_ix E pix+row))64=env_pbase E+8*(table_ix E pix+row).
Proof. intros;apply unsigned_last_nbits_eq;change(0<=env_pbase E+8*(table_ix E pix+row)<18446744073709551616);eapply table_cursor_range;eassumption. Qed.
