From KernelNeon Require Import kernel_goal Tactics VectorFacts.
From MaxPool Require Import KernelWrite WindowFacts.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Lemma proof_of_test_neon_entail_wit_74 : test_neon_entail_wit_74.
Proof.
 unfold test_neon_entail_wit_74;right;k_intro;rename g_2 into g;Exists g.
 change sizeof(FLOAT)with(4:Z)in *.
 match goal with HG:mp_geometry_any F ?Um PT W output_pixels_pre kernel_elements_pre channels_pre input_pre input_offset_pre input_pixel_stride_pre input_increment_pre output_pre output_increment_pre |- _=>
 pose proof(proj2(proj2 HG(output_pixels_pre-output_pixels)ltac:(lia)))as HO end.
 match goal with Hi:input=mp_table_at _ _ _,Ho:input_offset=mp_offset_at _ _ _,Hout:output=mp_output_at _ _ _ |- _=>
 rewrite <-Hout in HO;
 match goal with HR:n_vld1q_f32_mix_rel 0(mp_output_cells4 _ _)R |- _=>pose proof HR as Hread;rewrite <-Hi,<-Ho,<-Hout in Hread;
 match goal with Hcur:o=mp_output_cursor _ _ |- _=>rewrite <-Hcur in Hread end end;
 rewrite <-Hi,<-Ho,<-Hout;
 match goal with Hcur:o=mp_output_cursor _ _ |- _=>rewrite <-Hcur end end.
 assert(Hwindow:mp_write_window W o 4).
 { match goal with H:o=mp_output_cursor _ _ |- _=>rewrite H end.
 unfold mp_output_cursor;eapply mp_write_window_suffix;[exact HO|lia|lia|lia]. }
 assert(HPprev:forall j,0<=j<4 ->Znth j R 0=bits32(mp_after_groups F PT input input_offset kernel_elements_pre g(channels_pre-c+j)lo hi)).
 { eapply c05_output_mixed_active;[lia|exact Hread|].
 intros j Hj;match goal with H:o=mp_output_cursor _ _ |- _=>rewrite H end.
 unfold mp_output_cursor;replace(output+4*(channels_pre-c)+4*j)with(output+4*(channels_pre-c+j))by ring.
 rewrite c05_pass_old_cell by lia;replace(g+1-1)with g by ring;reflexivity. }
 match goal with |- context[mp_write_rest W ?Omap o 4]=>
 pose proof(proj2(mp_out_mixed_window 4 W Omap o Hwindow))as Hrestore;
 pose proof(mp_out_borrow_undef 4 W Omap o Hwindow)as Hborrow end.
 unfold mp_write_rest,mp_output_cells4.
 change(Z.to_nat 4)with 4%nat;change(Z.of_nat 4)with(4:Z)in Hrestore,Hborrow.
 sepcon_assoc_change;sep_apply Hrestore;sep_apply Hborrow.
 rewrite <-(c05_neon_more_full F PT input input_offset kernel_elements_pre g(channels_pre-c)lo hi R ltac:(lia)HPprev).
 unfold c05_neon_more,c05_neon_tree,mp_input_mem.
 entailer_with ltac:(first[assumption|unfold mp_row_cursor,mp_output_cursor in *;lia]).
 all:change(Z.to_nat 4)with 4%nat;change(Z.of_nat 4)with(4:Z);exact(derivable1_refl _).
Qed.
Print Assumptions proof_of_test_neon_entail_wit_74.
