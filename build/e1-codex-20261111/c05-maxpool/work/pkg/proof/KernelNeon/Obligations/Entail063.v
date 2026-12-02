From KernelNeon Require Import kernel_goal Tactics.
From MaxPool Require Import KernelFacts.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Lemma proof_of_test_neon_entail_wit_63 : test_neon_entail_wit_63.
Proof.
 unfold test_neon_entail_wit_63;left;k_intro;rename g_2 into g;Exists g.
 assert(HK:0<=kernel_elements_pre)by(match goal with H:mp_word64 kernel_elements_pre |- _=>unfold mp_word64 in H;lia end).
 assert(Hactive:9*(g+1)<kernel_elements_pre)by(match goal with H:k=mp_k_after kernel_elements_pre g |- _=>unfold mp_k_after in H;lia end).
 match goal with Hi:i=mp_table_read_cursor input kernel_elements_pre(g+1)9 |- _=>
 rewrite mp_table_read_complete in Hi by(try lia;right;exact Hactive)end.
 rewrite Z.sub_diag;unfold mp_pass_partial.
 assert(Eg:(g+1=?0)=false)by(apply Z.eqb_neq;lia);rewrite Eg.
 replace(g+1-1)with g by ring;rewrite mp_write_zero.
 unfold mp_row_pointer in *;subst i0 i1 i2 i3 i4 i5 i6 i7 i8.
 unfold mp_row_cursor,mp_row_base,mp_output_cursor,mp_u64.
 rewrite !unsigned_unsigned_add_l by lia.
 rewrite ?Z.mul_0_r,?Z.add_0_r.
 entailer_with ltac:(first[assumption|lia]).
Qed.
Print Assumptions proof_of_test_neon_entail_wit_63.
