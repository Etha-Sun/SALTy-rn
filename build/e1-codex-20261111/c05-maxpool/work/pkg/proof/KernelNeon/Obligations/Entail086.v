From KernelNeon Require Import kernel_goal Tactics TableFacts VectorFacts.
From MaxPool Require Import KernelWrite WindowFacts.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Lemma proof_of_test_neon_entail_wit_86 : test_neon_entail_wit_86.
Proof.
 unfold test_neon_entail_wit_86;right;k_intro;rename g_2 into g;Exists g.
 change sizeof(FLOAT)with(4:Z)in *.
 match goal with HG:mp_geometry_any F ?Um PT W output_pixels_pre kernel_elements_pre channels_pre input_pre input_offset_pre input_pixel_stride_pre input_increment_pre output_pre output_increment_pre |- _=>
 pose proof(proj2 HG(output_pixels_pre-output_pixels)ltac:(lia))as[HP HO]end.
 match goal with Hi:input=mp_table_at _ _ _,Ho:input_offset=mp_offset_at _ _ _,Hout:output=mp_output_at _ _ _ |- _=>
 rewrite <-Hi,<-Ho in HP;rewrite <-Hout in HO;
 match goal with HR:n_vld1q_f32_mix_rel 0(mp_output_cells4 _ _)R |- _=>pose proof HR as Hread;rewrite <-Hi,<-Ho,<-Hout in Hread;
 match goal with Hcur:o=mp_output_cursor _ _ |- _=>rewrite <-Hcur in Hread end end;
 rewrite <-Hi,<-Ho,<-Hout end.
 match goal with H:i8=mp_row_cursor _ _ _ _ _ _ _ |- _=>rewrite H in * end.
 assert(HK:0<=kernel_elements_pre)by(match goal with H:mp_word64 kernel_elements_pre |- _=>unfold mp_word64 in H;lia end).
 assert(Hactive:9*(g+1)<kernel_elements_pre)by
 (match goal with Hk:k=mp_k_after kernel_elements_pre g |- _=>unfold mp_k_after in Hk;lia end).
 assert(HW:forall row,0<=row<9 ->mp_window F(mp_row_cursor PT input input_offset kernel_elements_pre (g+1) row(channels_pre-c))c).
 { intros row Hrow;eapply c05_any_row_window;[exact HP|exact HK|lia|exact Hrow|right;exact Hactive|lia|lia|lia]. }
 set(Vs:=fun row:Z=>@Znth(list Z)row[R0;R1;R2;R3;R4;R5;R6;R7;R8]nil).
 assert(HR:forall row,0<=row<9 ->n_vld1q_f32_mix_rel 0(mp_input_cells4 F(mp_row_cursor PT input input_offset kernel_elements_pre (g+1) row(channels_pre-c)))(Vs row)).
 { intros row Hrow;assert(row=0\/row=1\/row=2\/row=3\/row=4\/row=5\/row=6\/row=7\/row=8)by lia;
 destruct H as[H|[H|[H|[H|[H|[H|[H|[H|H]]]]]]]];subst row;cbn[Vs Znth];assumption. }
 assert(HPprev:forall j,0<=j<c ->Znth j R 0=bits32(mp_after_groups F PT input input_offset kernel_elements_pre g(channels_pre-c+j)lo hi)).
 { eapply c05_output_mixed_active;[lia|exact Hread|].
 intros j Hj;match goal with H:o=mp_output_cursor _ _ |- _=>rewrite H end.
 unfold mp_output_cursor;replace(output+4*(channels_pre-c)+4*j)with(output+4*(channels_pre-c+j))by ring.
 rewrite c05_pass_old_cell by lia;replace(g+1-1)with g by ring;reflexivity. }
 pose proof(c05_neon_more_active F PT input input_offset kernel_elements_pre g(channels_pre-c)c lo hi Vs R ltac:(lia)ltac:(lia)HW HR HPprev)as Hresult.
 assert(Hout:mp_write_window W o 4).
 { match goal with H:o=mp_output_cursor _ _ |- _=>rewrite H end.
 unfold mp_output_cursor;eapply mp_write_window_suffix;[exact HO|lia|lia|lia]. }
 match goal with |- context[mp_write_rest W ?Omap o 4]=>
 pose proof(proj2(mp_out_mixed_window 4 W Omap o Hout))as Hrestore end.
 unfold mp_write_rest,mp_output_cells4;change(Z.to_nat 4)with 4%nat.
 change(Z.of_nat 4)with(4:Z)in Hrestore.
 match goal with Hcur:o=mp_output_cursor _ _ |- _=>rewrite <-Hcur end.
 sepcon_assoc_change;sep_apply Hrestore.
 assert(HoutTail:mp_write_window W o c).
 { match goal with H:o=mp_output_cursor _ _ |- _=>rewrite H end.
 unfold mp_output_cursor;eapply mp_write_window_suffix;[exact HO|lia|lia|lia]. }
 match goal with |- context[mp_out W ?Omap]=>
 pose proof(mp_out_borrow_undef(Z.to_nat c)W Omap o ltac:(rewrite Z2Nat.id by lia;exact HoutTail))as Hborrow end.
 rewrite Z2Nat.id in Hborrow by lia;sep_apply Hborrow.
 unfold Vs,c05_neon_first,c05_neon_more,c05_neon_tree in Hresult;cbn[Znth]in Hresult.
 unfold mp_input_mem,mp_write_rest.
 entailer_with ltac:(first[exact Hresult|assumption|lia]).
Qed.
Print Assumptions proof_of_test_neon_entail_wit_86.
