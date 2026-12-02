From KernelRvv Require Import kernel_goal Tactics VectorFacts.
From MaxPool Require Import KernelWrite WindowFacts.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Lemma proof_of_test_rvv_entail_wit_21 : test_rvv_entail_wit_21.
Proof.
 unfold test_rvv_entail_wit_21;right;k_intro.
 assert(Ek:k=mp_pointer_count kernel_elements_pre)by(unfold mp_pointer_count in *;lia).
 match goal with Hc:channel_chunk_offset=channels_pre-c |- _=>rewrite <-Hc end.
 match goal with Hlo:bits32 vmin=bits32 lo,Hhi:bits32 vmax=bits32 hi |- _=>rewrite Hlo,Hhi end.
 match goal with HG:mp_geometry_any F ?Um PT W output_pixels_pre kernel_elements_pre channels_pre input_pre input_offset_pre input_pixel_stride_pre input_increment_pre output_pre output_increment_pre |- _=>
 pose proof(proj2(proj2 HG(output_pixels_pre-output_pixels)ltac:(lia)))as HO end.
 match goal with Hout:output=mp_output_at _ _ _ |- _=>rewrite <-Hout in HO end.
 assert(Hwindow:mp_write_window W out_ptr vl).
 { match goal with H:out_ptr=mp_output_cursor _ _ |- _=>rewrite H end.
 unfold mp_output_cursor;eapply mp_write_window_suffix;[exact HO|lia|lia|lia]. }
 match goal with |- context[mp_out W ?Omap]=>
 pose proof(mp_out_borrow_undef(Z.to_nat vl)W Omap out_ptr ltac:(rewrite Z2Nat.id by lia;exact Hwindow))as Hborrow end.
 rewrite Z2Nat.id in Hborrow by lia;sepcon_assoc_change;sep_apply Hborrow.
 unfold mp_write_rest;entailer_with ltac:(first[assumption|unfold mp_pointer_count;lia]).
 apply c05_rvv_clamp;rewrite <-Ek;
 match goal with Hb:k_ptr_base=input |- _=>rewrite Hb end;assumption.
Qed.
Print Assumptions proof_of_test_rvv_entail_wit_21.
