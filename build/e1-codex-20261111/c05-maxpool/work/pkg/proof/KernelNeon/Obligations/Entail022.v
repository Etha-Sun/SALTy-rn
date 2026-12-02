From KernelNeon Require Import kernel_goal Tactics.
From MaxPool Require Import KernelFacts.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Lemma proof_of_test_neon_entail_wit_22 : test_neon_entail_wit_22.
Proof.
 unfold test_neon_entail_wit_22;left;k_intro.
 pose proof PreH5 as HK;unfold mp_word64 in HK.
 rewrite mp_table_read_complete in PreH22 by(try lia;left;reflexivity).
 rewrite Z.sub_diag;unfold mp_pass_partial;cbn[Z.eqb];rewrite mp_write_zero.
 unfold mp_row_pointer in *;subst first_i0 first_i1 first_i2 first_i3 first_i4 first_i5 first_i6 first_i7 first_i8.
 unfold mp_row_cursor,mp_row_base,mp_output_cursor,mp_u64.
 rewrite !unsigned_unsigned_add_l by lia.
 rewrite ?Z.mul_0_r,?Z.add_0_r.
 entailer_with ltac:(first[assumption|lia]).
Qed.
Print Assumptions proof_of_test_neon_entail_wit_22.
