From KernelRvv Require Import kernel_goal Tactics VectorFacts.
From MaxPool Require Import WindowFacts.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Lemma proof_of_test_rvv_entail_wit_16 : test_rvv_entail_wit_16.
Proof.
 unfold test_rvv_entail_wit_16;right;k_intro.
 change sizeof(CHAR)with(1:Z)in *.
 match goal with Hi:input=mp_table_at _ _ _,Ho:input_offset=mp_offset_at _ _ _ |- _=>rewrite <-Hi,<-Ho end.
 match goal with Hc:channel_chunk_offset=channels_pre-c |- _=>rewrite <-Hc end.
 rewrite Z.mul_1_r in *;match goal with Ha:?addr=mp_rvv_row_cursor PT input input_offset (k+3) channel_chunk_offset |- _=>rewrite Ha end;
 rewrite Z.sub_diag,Z.quot_0_l by lia.
 assert(Hwindow:mp_window F(mp_rvv_row_cursor PT input input_offset (k+3) channel_chunk_offset)vl).
 { match goal with HG:mp_geometry_any F ?Um PT W output_pixels_pre kernel_elements_pre channels_pre input_pre input_offset_pre input_pixel_stride_pre input_increment_pre output_pre output_increment_pre |- _=>
 pose proof(proj1(proj2 HG(output_pixels_pre-output_pixels)ltac:(lia)))as HP end.
 match goal with Hi:input=mp_table_at _ _ _,Ho:input_offset=mp_offset_at _ _ _ |- _=>rewrite <-Hi,<-Ho in HP end.
 unfold mp_rvv_row_cursor;eapply mp_window_suffix;[eapply mp_any_active;[exact HP|unfold mp_pointer_count;lia]|lia|lia|lia]. }
 sepcon_assoc_change;sep_apply(proj2(mp_read_view F(mp_rvv_row_cursor PT input input_offset (k+3) channel_chunk_offset)vl ltac:(lia)Hwindow)).
 unfold mp_input_mem;entailer_with ltac:(first[assumption|unfold mp_pointer_count;lia]).
 replace(k+4)with((k+3)+1)by ring.
 eapply c05_rvv_acc_step;[lia|eassumption|].
 intros j Hj;apply c05_rvv_read_row;exact Hj.
Qed.
Print Assumptions proof_of_test_rvv_entail_wit_16.
