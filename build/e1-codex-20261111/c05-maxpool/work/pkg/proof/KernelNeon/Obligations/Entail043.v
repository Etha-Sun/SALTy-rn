From KernelNeon Require Import kernel_goal Tactics TableFacts VectorFacts.
From MaxPool Require Import KernelWrite WindowFacts.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Lemma proof_of_test_neon_entail_wit_43 : test_neon_entail_wit_43.
Proof.
 unfold test_neon_entail_wit_43;right;k_intro;
 change sizeof(FLOAT)with(4:Z)in *.
 match goal with HG:mp_geometry_any F ?Um PT W output_pixels_pre kernel_elements_pre channels_pre input_pre input_offset_pre input_pixel_stride_pre input_increment_pre output_pre output_increment_pre |- _=>
 pose proof(proj2 HG(output_pixels_pre-output_pixels)ltac:(lia))as[HP HO]end.
 match goal with Hi:input=mp_table_at _ _ _,Ho:input_offset=mp_offset_at _ _ _,Hout:output=mp_output_at _ _ _ |- _=>
 rewrite <-Hi,<-Ho in HP;rewrite <-Hout in HO end.
 match goal with H:first_i8=mp_row_cursor _ _ _ _ _ _ _ |- _=>rewrite H in * end.
 assert(HK:0<=kernel_elements_pre)by(match goal with H:mp_word64 kernel_elements_pre |- _=>unfold mp_word64 in H;lia end).
 assert(HW:forall row,0<=row<9 ->mp_window F(mp_row_cursor PT input input_offset kernel_elements_pre 0 row(channels_pre-first_c))first_c).
 { intros row Hrow;eapply c05_any_row_window;[exact HP|exact HK|lia|exact Hrow|left;reflexivity|lia|lia|lia]. }
 set(Vs:=fun row:Z=>@Znth(list Z)row[R0;R1;R2;R3;R4;R5;R6;R7;R]nil).
 assert(HR:forall row,0<=row<9 ->n_vld1q_f32_mix_rel 0(mp_input_cells4 F(mp_row_cursor PT input input_offset kernel_elements_pre 0 row(channels_pre-first_c)))(Vs row)).
 { intros row Hrow;assert(row=0\/row=1\/row=2\/row=3\/row=4\/row=5\/row=6\/row=7\/row=8)by lia;
 destruct H as[H|[H|[H|[H|[H|[H|[H|[H|H]]]]]]]];subst row;cbn[Vs Znth];assumption. }
 pose proof(c05_neon_first_active F PT input input_offset kernel_elements_pre(channels_pre-first_c)first_c lo hi Vs ltac:(lia)HW HR)as Hresult.
 match goal with |- context[mp_input_rest4 F ?Um(mp_row_cursor PT input input_offset kernel_elements_pre 0 8(channels_pre-first_c))]=>
 assert(Hmix:mp_mixed_window F Um(mp_row_cursor PT input input_offset kernel_elements_pre 0 8(channels_pre-first_c))4)by
 (eapply c05_any_row_mixed;[exact HP|exact HK|lia|lia|left;reflexivity|lia|lia|lia]);
 pose proof(proj2(mp_input_array4 F Um _ Hmix))as Hrestore end.
 unfold mp_input_buffer in Hrestore;sepcon_assoc_change;sep_apply Hrestore.
 assert(HoutTail:mp_write_window W first_o first_c).
 { match goal with H:first_o=mp_output_cursor _ _ |- _=>rewrite H end.
 unfold mp_output_cursor;eapply mp_write_window_suffix;[exact HO|lia|lia|lia]. }
 match goal with |- context[mp_out W ?Omap]=>
 pose proof(mp_out_borrow_undef(Z.to_nat first_c)W Omap first_o ltac:(rewrite Z2Nat.id by lia;exact HoutTail))as Hborrow end.
 rewrite Z2Nat.id in Hborrow by lia;sep_apply Hborrow.
 unfold Vs,c05_neon_first,c05_neon_more,c05_neon_tree in Hresult;cbn[Znth]in Hresult.
 unfold mp_input_mem,mp_write_rest.
 entailer_with ltac:(first[exact Hresult|assumption|lia]).
Qed.
Print Assumptions proof_of_test_neon_entail_wit_43.
