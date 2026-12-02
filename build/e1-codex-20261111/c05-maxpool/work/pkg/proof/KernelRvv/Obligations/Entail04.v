From KernelRvv Require Import kernel_goal Tactics.
From MaxPool Require Import WordFacts KernelFacts.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Lemma proof_of_test_rvv_entail_wit_4 : test_rvv_entail_wit_4.
Proof.
 unfold test_rvv_entail_wit_4;left;k_intro.
 rewrite Z.sub_diag.
 rewrite mp_output_at_zero,mp_table_at_zero,mp_offset_at_zero by assumption.
 unfold mp_final_partial,mp_pixel_before,mp_output_cursor.
 cbn[mp_finish_pixels];rewrite mp_write_zero;entailer!.
Qed.
Print Assumptions proof_of_test_rvv_entail_wit_4.
